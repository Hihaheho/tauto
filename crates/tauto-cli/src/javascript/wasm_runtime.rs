// Private Wasm ABI. Addresses never leave the instance. Every escaped view
// retains the loans of all borrowed arguments, following Nib's single lifetime.
//
// This is the one module of the bridge that writes unsafe code; the generated
// code around it denies it, except the lifetime erasure of `type(borrow)`
// values (`mod erase`). What makes its safe API sound: a `Frame<'b>` exists only
// inside `Frame::with` or `Frame::with_scoped`, for a lifetime `'b` the caller
// cannot name outside, so a `&'b T` is a reference that `read`, `write` or
// `slice` handed out (into an allocation this frame holds a loan on), one
// derived from such a reference, or a `'static` one. `view` takes only such a
// reference and keeps the frame's loans with it. In `with_scoped` `'b` is also
// within the anchored lifetime of a callback's arguments, whose views the frame
// retires before the callback returns.
use serde_json::{Value, json};
use std::{
    any::Any,
    cell::{Cell as AbiCount, RefCell as AbiCell, UnsafeCell},
    collections::BTreeMap,
    marker::PhantomData,
    rc::Rc as HandleRc,
};
use super::{access_value, dispatch};
struct Entry {
    // Drop the referent (including opaque view destructors) before its parents.
    id: u32,
    value: Box<dyn Any>,
    address: Box<dyn Any>,
    is_view: bool,
    parents: Vec<HandleRc<Loan>>,
    loans: AbiCount<i32>,
    mutable: bool,
}
struct Pointer<T: ?Sized>(*mut T);
struct Allocation<T> {
    value: UnsafeCell<Option<T>>,
}
pub(crate) struct Loan {
    entry: HandleRc<Entry>,
    mutable: bool,
}
impl Drop for Loan {
    fn drop(&mut self) {
        self.entry.loans.set(if self.mutable {
            0
        } else {
            self.entry.loans.get() - 1
        });
    }
}
/// The loans and views of one call, at a lifetime `'b` that only
/// [`Frame::with`] and [`Frame::with_scoped`] choose. `'b` is invariant.
pub(crate) struct Frame<'b> {
    loans: AbiCell<Vec<HandleRc<Loan>>>,
    scoped: bool,
    views: AbiCell<Vec<u32>>,
    brand: PhantomData<fn(&'b ()) -> &'b ()>,
}
/// A lifetime that the arguments of a callback outlive.
#[derive(Clone, Copy)]
pub(crate) struct Anchor<'x>(PhantomData<&'x ()>);
impl<'x> Anchor<'x> {
    pub(crate) fn any() -> Anchor<'static> {
        Anchor(PhantomData)
    }
    pub(crate) fn and(self, _other: Anchor<'x>) -> Anchor<'x> {
        self
    }
}
/// The anchor of a value: every lifetime in its type outlives `'x`.
pub(crate) fn anchor<'x, T: ?Sized + 'x>(_value: &T) -> Anchor<'x> {
    Anchor(PhantomData)
}
impl Drop for Frame<'_> {
    fn drop(&mut self) {
        if self.scoped {
            for id in self.views.get_mut().drain(..).rev() {
                retire(id);
            }
        }
    }
}
impl Frame<'_> {
    fn new(scoped: bool) -> Self {
        Frame {
            loans: AbiCell::new(Vec::new()),
            scoped,
            views: AbiCell::new(Vec::new()),
            brand: PhantomData,
        }
    }
    /// Runs `f` with a frame at a lifetime of its own.
    pub(crate) fn with<R>(f: impl for<'b> FnOnce(Frame<'b>) -> R) -> R {
        f(Frame::new(false))
    }
    /// Runs `f` with a frame whose lifetime is within `'x`, the anchored
    /// lifetime of a callback's arguments; the frame's views are retired when
    /// `f` returns.
    pub(crate) fn with_scoped<'x, R>(
        _anchor: Anchor<'x>,
        f: impl for<'b> FnOnce(Frame<'b>, PhantomData<&'b &'x ()>) -> R,
    ) -> R {
        f(Frame::new(true), PhantomData)
    }
}
impl<'b> Frame<'b> {
    fn acquire(&self, v: &Value, mutable: bool) -> HandleRc<Entry> {
        let entry = handle(v);
        assert!(
            !mutable || entry.mutable,
            "cannot mutate a shared wasm view"
        );
        let count = entry.loans.get();
        assert!(
            if mutable { count == 0 } else { count >= 0 },
            "conflicting wasm borrow"
        );
        entry.loans.set(if mutable {
            -1
        } else {
            count.checked_add(1).expect("too many wasm borrows")
        });
        self.loans.borrow_mut().push(HandleRc::new(Loan {
            entry: entry.clone(),
            mutable,
        }));
        entry
    }
    pub(crate) fn read<T: 'static>(&self, v: &Value) -> &'b T {
        let h = self.acquire(v, false);
        // SAFETY: this frame owns the shared loan until all returned references
        // are dead. Owned allocations cannot move while loaned; view allocations
        // retain their ancestors. Only this module can manufacture Pointer<T>.
        unsafe { &*pointer::<T>(&h) }
    }
    #[allow(clippy::mut_from_ref)]
    pub(crate) fn write<T: 'static>(&self, v: &Value) -> &'b mut T {
        let h = self.acquire(v, true);
        // SAFETY: acquire granted the only mutable loan; see read above.
        unsafe { &mut *pointer::<T>(&h) }
    }
    pub(crate) fn slice<T: 'static>(&self, v: &Value) -> &'b [T] {
        let h = self.acquire(v, false);
        unsafe {
            if let Some(p) = h.address.downcast_ref::<Pointer<[T]>>() {
                &*p.0
            } else {
                (&*pointer::<Vec<T>>(&h)).as_slice()
            }
        }
    }
    #[allow(clippy::mut_from_ref)]
    pub(crate) fn slice_mut<T: 'static>(&self, v: &Value) -> &'b mut [T] {
        let h = self.acquire(v, true);
        unsafe {
            if let Some(p) = h.address.downcast_ref::<Pointer<[T]>>() {
                &mut *p.0
            } else {
                (&mut *pointer::<Vec<T>>(&h)).as_mut_slice()
            }
        }
    }
}
// SAFETY: callers acquire a compatible loan before dereferencing this pointer.
unsafe fn pointer<T: 'static>(h: &Entry) -> *mut T {
    h.address
        .downcast_ref::<Pointer<T>>()
        .expect("wrong wasm handle type")
        .0
}

thread_local! {
    static INPUT: AbiCell<Vec<u8>> = const { AbiCell::new(Vec::new()) };
    static OUTPUT: AbiCell<Vec<u8>> = const { AbiCell::new(Vec::new()) };
    static HANDLES: AbiCell<BTreeMap<u32, HandleRc<Entry>>> = const { AbiCell::new(BTreeMap::new()) };
    static CALL_RESULTS: AbiCell<BTreeMap<u32,Value>> = const {AbiCell::new(BTreeMap::new())};
    static CALLBACK_RESULTS: AbiCell<BTreeMap<u32,Value>> = const {AbiCell::new(BTreeMap::new())};
    static NEXT: AbiCount<u32> = const { AbiCount::new(1) };
}
fn insert_entry(
    value: Box<dyn Any>,
    address: Box<dyn Any>,
    parents: Vec<HandleRc<Loan>>,
    mutable: bool,
    is_view: bool,
) -> u32 {
    let id = NEXT.with(|n| {
        let id = n.get();
        n.set(id.checked_add(1).expect("wasm handle space exhausted"));
        id
    });
    HANDLES.with(|h| {
        h.borrow_mut().insert(
            id,
            HandleRc::new(Entry {
                id,
                value,
                address,
                is_view,
                parents,
                loans: AbiCount::new(0),
                mutable,
            }),
        );
    });
    id
}
pub(crate) fn insert<T: 'static>(value: Box<T>, parents: Vec<HandleRc<Loan>>, mutable: bool) -> u32 {
    // The allocation is stable before its pointer is taken. Moving an Rc never
    // moves or retags its referent. All subsequent access goes through this
    // UnsafeCell, guarded by the entry's loans.
    let allocation = HandleRc::new(Allocation {
        value: UnsafeCell::new(Some(*value)),
    });
    let ptr = Pointer(unsafe { &mut *allocation.value.get() }.as_mut().unwrap() as *mut T);
    insert_entry(Box::new(allocation), Box::new(ptr), parents, mutable, false)
}
fn descends(entry: &Entry, id: u32) -> bool {
    entry.id == id || entry.parents.iter().any(|p| descends(&p.entry, id))
}
fn retire(id: u32) {
    // Callback references point into a live Rust stack. Remove every derived
    // view before that stack resumes, including opaque views with destructors.
    let removed = HANDLES.with(|h| {
        let mut h = h.borrow_mut();
        let ids = h
            .iter()
            .filter_map(|(key, e)| descends(e, id).then_some(*key))
            .collect::<Vec<_>>();
        ids.into_iter()
            .filter_map(|key| h.remove(&key))
            .collect::<Vec<_>>()
    });
    drop(removed);
}
pub(crate) fn store<T: 'static>(value: T, name: &str) -> Value {
    json!({"kind":"Opaque","handle":insert(Box::new(value),vec![],true),"name":name,"resource":true})
}
/// A handle number from the host; one past `u32` is refused, not cut to another handle.
fn handle_id(v: &Value) -> u32 {
    v["handle"]
        .as_u64()
        .and_then(|n| u32::try_from(n).ok())
        .expect("invalid wasm handle")
}
fn handle(v: &Value) -> HandleRc<Entry> {
    HANDLES.with(|h| {
        h.borrow()
            .get(&handle_id(v))
            .expect("released wasm handle")
            .clone()
    })
}
pub(crate) fn take<T: 'static>(v: &Value, frame: &Frame<'_>) -> T {
    let h = handle(v);
    assert_eq!(h.loans.get(), 0, "cannot move a borrowed wasm value");
    assert!(!h.is_view, "cannot move out of a wasm view");
    frame.loans.borrow_mut().extend(h.parents.iter().cloned());
    // SAFETY: no loans exist and no reference to the allocation can escape
    // without a loan. Removing the owned box leaves every stale handle empty.
    let allocation = h
        .value
        .downcast_ref::<HandleRc<Allocation<T>>>()
        .expect("wrong wasm handle type");
    let value = unsafe { &mut *allocation.value.get() }
        .take()
        .expect("consumed wasm handle");
    release(handle_id(v));
    value
}
pub(crate) fn shared<T: Clone + 'static>(v: &Value, frame: &Frame<'_>) -> T {
    frame.read::<T>(v).clone()
}
impl<'b> Frame<'b> {
    /// A shared view of `r` for the host, keeping this frame's loans.
    pub(crate) fn view<T: ?Sized + 'static>(&self, r: &'b T, codec: u32, opaque: bool) -> Value {
        // SAFETY: `r` lives for `'b`, so it points into an allocation this
        // frame holds a loan on, or is `'static` (see the top of this module).
        unsafe { self.view_raw(r as *const T as *mut T, false, codec, opaque) }
    }
    /// A mutable view of `r` for the host, keeping this frame's loans.
    pub(crate) fn view_mut<T: ?Sized + 'static>(&self, r: &'b mut T, codec: u32, opaque: bool) -> Value {
        // SAFETY: as `view`; `r` is unique for `'b`.
        unsafe { self.view_raw(r as *mut T, true, codec, opaque) }
    }
    /// The loans of this frame, for a value that keeps them (`mod erase`).
    pub(crate) fn loans(&self) -> Vec<HandleRc<Loan>> {
        self.loans.borrow().clone()
    }
    /// # Safety
    /// `ptr` points into an allocation this frame holds a loan on, or to
    /// `'static` data, with a lifetime of at least `'b` erased; mutable only
    /// when the frame's loan on it is unique.
    pub(crate) unsafe fn view_raw<T: ?Sized + 'static>(
        &self,
        ptr: *mut T,
        mutable: bool,
        codec: u32,
        opaque: bool,
    ) -> Value {
        let id = insert_entry(
            Box::new(()),
            Box::new(Pointer(ptr)),
            self.loans.borrow().clone(),
            mutable,
            true,
        );
        if self.scoped {
            self.views.borrow_mut().push(id);
        }
        json!({"kind":"View","handle":id,"mutable":mutable,"codec":codec,"opaque":opaque,"resource":true})
    }
}
pub(crate) fn ctor(owner: &str, tag: &str, names: Value, fields: Value, is_struct: bool) -> Value {
    json!({"owner":owner,"tag":tag,"names":names,"fields":fields,"struct":is_struct})
}
fn input() -> Value {
    INPUT.with(|v| serde_json::from_slice(&v.borrow()).expect("invalid wasm input"))
}
fn output(v: Value) {
    OUTPUT.with(|b| *b.borrow_mut() = serde_json::to_vec(&v).expect("invalid wasm output"));
}
#[cfg(target_family = "wasm")]
#[link(wasm_import_module = "tauto")]
unsafe extern "C" {
    fn callback(id: u32, request: u32);
    fn callback_drop(id: u32);
}
#[cfg(not(target_family = "wasm"))]
unsafe fn callback(_: u32, _: u32) {
    unreachable!("host callback in arena test")
}
#[cfg(not(target_family = "wasm"))]
unsafe fn callback_drop(_: u32) {
    unreachable!("host callback in arena test")
}
pub(crate) struct Callback(pub(crate) u32);
impl Callback {
    pub(crate) fn call(&self, args: Value) -> Value {
        host_call(self.0, args)
    }
}
impl Drop for Callback {
    fn drop(&mut self) {
        unsafe { callback_drop(self.0) }
    }
}
fn host_call(id: u32, args: Value) -> Value {
    let request = NEXT.with(|n| {
        let id = n.get();
        n.set(id.checked_add(1).expect("wasm request space exhausted"));
        id
    });
    output(args);
    unsafe { callback(id, request) };
    CALLBACK_RESULTS.with(|r| {
        r.borrow_mut()
            .remove(&request)
            .expect("missing callback response")
    })
}
#[unsafe(no_mangle)]
pub extern "C" fn callback_result(request: u32) {
    let value = input();
    CALLBACK_RESULTS.with(|r| {
        r.borrow_mut().insert(request, value);
    });
}
#[unsafe(no_mangle)]
pub extern "C" fn result_take(ticket: u32) {
    let value = CALL_RESULTS.with(|r| r.borrow_mut().remove(&ticket).expect("missing wasm result"));
    output(value);
}

#[unsafe(no_mangle)]
pub extern "C" fn input_clear() {
    INPUT.with(|b| b.borrow_mut().clear());
}
#[unsafe(no_mangle)]
pub extern "C" fn input_byte(b: u32) {
    INPUT.with(|v| v.borrow_mut().push(u8::try_from(b).expect("invalid byte")));
}
#[unsafe(no_mangle)]
pub extern "C" fn output_len() -> u32 {
    OUTPUT.with(|v| v.borrow().len().try_into().expect("wasm output too large"))
}
#[unsafe(no_mangle)]
pub extern "C" fn output_byte(i: u32) -> u32 {
    OUTPUT.with(|v| u32::from(v.borrow()[i as usize]))
}
#[unsafe(no_mangle)]
pub extern "C" fn release(id: u32) {
    let removed = HANDLES.with(|h| h.borrow_mut().remove(&id));
    drop(removed);
}
#[unsafe(no_mangle)]
pub extern "C" fn root_ready(id: u32) -> u32 {
    HANDLES.with(|h| u32::from(h.borrow().get(&id).is_some_and(|v| v.loans.get() == 0)))
}
#[unsafe(no_mangle)]
pub extern "C" fn dispose() {
    let entries = HANDLES.with(|h| std::mem::take(&mut *h.borrow_mut()));
    drop(entries);
    INPUT.with(|b| b.borrow_mut().clear());
    OUTPUT.with(|b| b.borrow_mut().clear());
}
#[unsafe(no_mangle)]
pub extern "C" fn invoke(index: u32, ticket: u32) {
    let args = input();
    let value = dispatch(index, &args);
    CALL_RESULTS.with(|r| {
        r.borrow_mut().insert(ticket, value);
    });
}
#[unsafe(no_mangle)]
pub extern "C" fn access(codec: u32, action: u32, ticket: u32) {
    let args = input();
    let value = access_value(codec, action, &args);
    CALL_RESULTS.with(|r| {
        r.borrow_mut().insert(ticket, value);
    });
}
