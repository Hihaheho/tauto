//! The run-time library of Rust code generated from Tauto.
//! Declaration references share their representation with the compiler.

// Unsafe code is denied everywhere but in `region`, whose exported API is
// sound for any safe caller.
#![deny(unsafe_code)]

use std::any::Any;
use std::cell::Cell;
use std::fmt;
use std::sync::{Mutex, MutexGuard, TryLockError};

/// The shared pointer of generated code: `Rc`, or `Arc` when the program
/// starts tasks (the `sync` feature), so what a task holds may cross threads.
#[cfg(not(feature = "sync"))]
pub use std::rc::Rc;
#[cfg(feature = "sync")]
pub use std::sync::Arc as Rc;

pub use tauto_identity as identity;

pub mod a;
pub mod budget;
pub mod budget_contract;
pub mod child;
pub mod clock;
pub mod cps;
pub mod ct;
pub mod entry;
pub mod ev;
pub mod exec;
pub mod float;
mod float_math;
pub mod host;
pub mod int;
mod large_stack;
pub mod link;
pub mod main_thread;
pub use link::{Owned, Shared, Unlink};
pub mod messages;
pub mod nat;
pub use nat::Nat;
pub mod http;
pub mod o;
pub mod permissions;
pub mod probe;
#[cfg(feature = "reactor")]
pub mod reactor;
#[allow(unsafe_code)]
pub mod region;
pub mod show;
pub mod shutdown;
pub mod signal;
pub mod stdlib;
pub mod tcp;
#[cfg(feature = "tls")]
pub mod tls;
pub mod tls_host;

/// `Text`: immutable. A literal is a `&'static str` and costs no allocation;
/// anything built at run time is shared (`Rc<str>`).
#[derive(Clone)]
pub enum Text {
    Static(&'static str),
    Shared(Rc<str>),
}

impl Text {
    pub const fn lit(s: &'static str) -> Text {
        Text::Static(s)
    }
}

impl std::ops::Deref for Text {
    type Target = str;
    fn deref(&self) -> &str {
        match self {
            Text::Static(s) => s,
            Text::Shared(s) => s,
        }
    }
}

impl AsRef<str> for Text {
    fn as_ref(&self) -> &str {
        self
    }
}

impl From<String> for Text {
    fn from(s: String) -> Text {
        Text::Shared(Rc::from(s))
    }
}

impl From<&str> for Text {
    fn from(s: &str) -> Text {
        Text::Shared(Rc::from(s))
    }
}

impl PartialEq for Text {
    fn eq(&self, other: &Text) -> bool {
        **self == **other
    }
}

impl Eq for Text {}

impl PartialOrd for Text {
    fn partial_cmp(&self, other: &Text) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Text {
    fn cmp(&self, other: &Text) -> std::cmp::Ordering {
        (**self).cmp(&**other)
    }
}

impl std::hash::Hash for Text {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        (**self).hash(state)
    }
}

impl fmt::Debug for Text {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&**self, f)
    }
}

impl fmt::Display for Text {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&**self, f)
    }
}

#[derive(Debug, Clone, Copy)]
pub enum Never {}

/// A name for an operation, and what is shown when nothing handles it.
pub type OpId = u32;
/// The arguments or the answer of an operation, boxed: the type is known to
/// the generated code that sends and receives it.
pub type Payload = Box<dyn Any>;

/// The operation `show`, which the host handles.
pub const OP_SHOW: Op = Op::new(0, "show");

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Op {
    pub id: OpId,
    pub name: &'static str,
}

impl Op {
    pub const fn new(id: OpId, name: &'static str) -> Op {
        Op { id, name }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Loc {
    pub file: &'static str,
    pub line: u32,
    pub col: u32,
}

impl fmt::Display for Loc {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}:{}", self.file, self.line, self.col)
    }
}

/// A run-time error of the tauto program (the evaluator's `RunError`),
/// raised as a panic payload and reported by [`run_main`].
#[derive(Debug, Clone)]
pub struct TautoError {
    pub message: String,
    pub at: Option<Loc>,
}

pub fn error(message: impl Into<String>, at: Loc) -> ! {
    std::panic::panic_any(TautoError {
        message: message.into(),
        at: Some(at),
    })
}

pub fn error_here(message: impl Into<String>) -> ! {
    std::panic::panic_any(TautoError {
        message: message.into(),
        at: None,
    })
}

/// The same as `eval`'s default step limit.
pub const DEFAULT_STEP_LIMIT: u64 = 10_000_000;

thread_local! {
    /// The steps this thread has taken outside any `budget`, with those it
    /// was granted and has not taken yet ([`LEFT`]) counted in.
    static STEPS: Cell<u64> = const { Cell::new(0) };
    /// The steps this thread may still take before it asks for more
    /// ([`host_tick_refill`]).
    static LEFT: Cell<u64> = const { Cell::new(0) };
}

/// The most steps a thread is granted at once: a request to end the run is
/// looked for once in so many steps.
const STEP_GRANT: u64 = 1 << 16;

/// `--allow-div` ([`permissions::Permissions::div`]): the host's limit is off.
static DIV_UNBOUNDED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

pub(crate) fn set_div_unbounded(on: bool) {
    DIV_UNBOUNDED.store(on, std::sync::atomic::Ordering::Relaxed);
}

/// The limit an embedder gave with [`set_step_limit`]; 0 is none given.
static STEP_LIMIT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// Sets the host's step limit, over `TAUTO_STEP_LIMIT`: a host that is not a
/// process (a page, a UI on wasm32 with no environment) gives it here, before
/// [`run_embedded`]. 0 brings back `TAUTO_STEP_LIMIT`, else
/// [`DEFAULT_STEP_LIMIT`]. This process setting cannot change during a run.
pub fn set_step_limit(limit: u64) {
    with_config_lock("set_step_limit", || {
        STEP_LIMIT.store(limit, std::sync::atomic::Ordering::Relaxed);
    });
}

pub(crate) fn with_config_lock<T>(operation: &str, f: impl FnOnce() -> T) -> T {
    let _guard = match RUNNING.try_lock() {
        Ok(guard) => guard,
        Err(TryLockError::Poisoned(error)) => error.into_inner(),
        Err(TryLockError::WouldBlock) => {
            panic!("tauto: {operation} cannot change runtime configuration while it is in use")
        }
    };
    f()
}

fn reset_steps() -> (u64, u64) {
    let local = swap_steps(0);
    let budget = budget::STEPS.swap(0, std::sync::atomic::Ordering::Relaxed);
    (local, budget)
}

fn restore_steps(previous: (u64, u64)) {
    swap_steps(previous.0);
    budget::STEPS.store(previous.1, std::sync::atomic::Ordering::Relaxed);
}

fn div_unbounded() -> bool {
    DIV_UNBOUNDED.load(std::sync::atomic::Ordering::Relaxed)
}

fn restore_div_unbounded(value: bool) {
    DIV_UNBOUNDED.store(value, std::sync::atomic::Ordering::Relaxed);
}

static RUNNING: Mutex<()> = Mutex::new(());

struct RunGuard {
    _lock: MutexGuard<'static, ()>,
}

fn enter_run() -> Result<RunGuard, ()> {
    match RUNNING.try_lock() {
        Ok(lock) => Ok(RunGuard { _lock: lock }),
        Err(TryLockError::Poisoned(error)) => Ok(RunGuard {
            _lock: error.into_inner(),
        }),
        Err(TryLockError::WouldBlock) => Err(()),
    }
}

/// The host's step limit: the one [`set_step_limit`] gave, else
/// `TAUTO_STEP_LIMIT`, else [`DEFAULT_STEP_LIMIT`].
fn step_limit() -> u64 {
    match STEP_LIMIT.load(std::sync::atomic::Ordering::Relaxed) {
        0 => env_step_limit(),
        set => set,
    }
}

fn env_step_limit() -> u64 {
    static LIMIT: std::sync::OnceLock<u64> = std::sync::OnceLock::new();
    *LIMIT.get_or_init(|| {
        std::env::var("TAUTO_STEP_LIMIT")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(DEFAULT_STEP_LIMIT)
    })
}

/// The value in a shared cell that a `match` took apart: moved out when this
/// is the only owner, cloned otherwise.
pub fn unrc<P: link::Unrc>(rc: P) -> P::Target {
    rc.unrc()
}

/// The value in a shared field that a write goes through, unshared first.
pub fn unshare<P: link::Unshare>(rc: &mut P) -> &mut P::Target {
    rc.unshare()
}

/// A shared cell put back into a shared field.
pub fn relink<P: link::Relink<To>, To>(p: P) -> To {
    p.relink()
}

pub fn unbox<P: link::Unbox>(b: P) -> P::Target {
    b.unbox()
}

/// The `clone` of a linear value, which the checker never lets two owners
/// share: reaching it is a bug in the generator.
pub fn linear_clone<T>(what: &'static str) -> T {
    panic!("tauto: a linear value was copied: {what}")
}

pub fn no_arm(at: Loc) -> ! {
    error(messages::NO_ARM, at)
}

pub fn nat_is<T: std::borrow::Borrow<Nat>>(t: &T, lit: u64) -> bool {
    *t.borrow() == Nat::from_u64(lit)
}

pub fn text_is<T: AsRef<str>>(t: &T, lit: &str) -> bool {
    t.as_ref() == lit
}

/// Puts `n` as this thread's count of steps outside any `budget` and gives
/// the count it replaces: a reactor keeps one count for each task it runs.
pub fn swap_steps(n: u64) -> u64 {
    let taken = STEPS.with(|s| s.replace(n));
    taken.wrapping_sub(LEFT.with(|l| l.replace(0)))
}

/// Counts one step of a loop or a call that may not stop, outside any
/// `budget`. With `--allow-div` it stops nothing.
///
/// A step takes one from the steps the thread was granted; only when none is
/// left does it look at the limit and at a request to end the run.
///
/// With the feature `no-step-limit` there is no limit to count against and a
/// step is nothing: a binary built with `div` allowed loops as fast as the
/// same loop written by hand. A request to end the run is then looked for
/// where the program reads a signal ([`signal::signal_is_raised`]).
#[inline(always)]
pub fn host_tick(at: Loc) {
    if cfg!(feature = "no-step-limit") {
        return;
    }
    LEFT.with(|left| match left.get() {
        0 => host_tick_refill(at),
        n => left.set(n - 1),
    })
}

/// The step that finds no step left: it is granted the next ones, up to the
/// host's limit, or stops the run at the limit.
#[cold]
#[inline(never)]
fn host_tick_refill(at: Loc) {
    shutdown::poll();
    let grant = if DIV_UNBOUNDED.load(std::sync::atomic::Ordering::Relaxed) {
        STEP_GRANT
    } else {
        let taken = STEPS.with(|s| s.get());
        if taken >= step_limit() {
            error(messages::step_limit_ran_out(step_limit()), at);
        }
        STEP_GRANT.min(step_limit() - taken)
    };
    STEPS.with(|s| s.set(s.get().wrapping_add(grant)));
    // This step is the first of the grant.
    LEFT.with(|left| left.set(grant - 1));
}

/// A linear value dropped: in a debug build, it is a bug in tauto's use
/// check or in the generator.
#[derive(Debug)]
pub struct Bomb {
    armed: bool,
    what: &'static str,
}

impl Bomb {
    pub fn new(what: &'static str) -> Bomb {
        Bomb { armed: true, what }
    }

    pub fn defuse(mut self) {
        self.armed = false;
    }
}

impl Drop for Bomb {
    fn drop(&mut self) {
        if cfg!(debug_assertions) && self.armed && !std::thread::panicking() {
            panic!("tauto: a linear value was dropped: {}", self.what);
        }
    }
}

static DEFAULT_STACK_MB: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(1024);

/// Sets the stack [`stack_bytes`] falls back to when `TAUTO_STACK_MB` is not
/// set: the generated `main` calls it with the tote's `rust.stack-mb`, before
/// the first thread is made.
pub fn set_default_stack_mb(mb: usize) {
    DEFAULT_STACK_MB.store(mb, std::sync::atomic::Ordering::Relaxed);
}

static ON_MAIN_THREAD: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Makes [`run_main`] run the program on the calling thread (the process's
/// main thread, from a generated `main`) instead of on a thread of its own:
/// `rust.main-thread` in `Tauto.eure`. Host APIs that only work on the main
/// thread (macOS's AppKit) are then called directly. The program still gets
/// a stack of [`stack_bytes`]: the main thread switches to one that size
/// before it runs the program, rather than recursing on the one the OS gave
/// it (8 MiB on Linux and macOS by default).
pub fn set_run_on_main_thread() {
    ON_MAIN_THREAD.store(true, std::sync::atomic::Ordering::Relaxed);
}

/// The stack of the program's threads, its `main`'s (unless [`set_run_on_main_thread`]), each task's and each
/// reactor worker's (`TAUTO_STACK_MB`, else the tote's `rust.stack-mb`, else
/// 1024): a recursion that ends on `main` ends in a task too.
pub fn stack_bytes() -> usize {
    static BYTES: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *BYTES.get_or_init(|| {
        let mb = std::env::var("TAUTO_STACK_MB")
            .ok()
            .and_then(|v| v.parse::<usize>().ok())
            .unwrap_or_else(|| DEFAULT_STACK_MB.load(std::sync::atomic::Ordering::Relaxed));
        mb << 20
    })
}

/// Runs the program's `main`: reports a [`TautoError`] as
/// `{file}:{line}:{col}: {message}` on the standard error and exits with 1;
/// any other panic (a Rust extern's) is `interrupted: …`.
///
/// The program runs on a thread with a large stack ([`stack_bytes`], 1024 MiB
/// by default; the memory is only used as it is touched): recursion over a long
/// list is how tauto walks it, and so is dropping one. A target without
/// threads (wasm32) runs it on the calling thread, whose stack the linker
/// sized. A program built with [`set_run_on_main_thread`] runs on the
/// calling thread too, on a stack of [`stack_bytes`] it switches to.
pub fn run_main(main: impl FnOnce() + Send) -> std::process::ExitCode {
    run_main_with(std::env::args().skip(1).collect(), main)
}

/// [`run_main`] for a program built with its permissions: `baked` holds
/// the `--allow-*` flags it was built with, one a line, and the whole command
/// line is the program's. Whoever starts the binary cannot widen what it may
/// do.
pub fn run_main_baked(baked: &str, main: impl FnOnce() + Send) -> std::process::ExitCode {
    let mut args: Vec<String> = baked
        .lines()
        .filter(|l| !l.is_empty())
        .map(String::from)
        .collect();
    args.push("--".into());
    args.extend(std::env::args().skip(1));
    run_main_with(args, main)
}

/// [`run_main`] for a program that is not the process's own: `args` are what
/// the program's command line would be, after the executable's name.
pub fn run_main_with(args: Vec<String>, main: impl FnOnce() + Send) -> std::process::ExitCode {
    let Ok(_run) = enter_run() else {
        eprintln!("tauto: the runtime is already in use");
        return std::process::ExitCode::from(2);
    };
    // The leading `--allow-*` flags are the run's permissions; the program's
    // arguments are the rest (`permissions::Permissions::from_args`).
    match permissions::Permissions::from_args(&args) {
        Ok((granted, rest)) => {
            permissions::set_for_run(granted);
            stdlib::set_args_for_run(rest);
        }
        Err(e) => {
            eprintln!("{e}");
            return std::process::ExitCode::from(2);
        }
    }
    let stack = (!ON_MAIN_THREAD.load(std::sync::atomic::Ordering::Relaxed)).then(stack_bytes);
    let code = match catch(main, stack) {
        Ok(()) => std::process::ExitCode::SUCCESS,
        Err(text) => {
            eprintln!("{text}");
            std::process::ExitCode::from(1)
        }
    };
    // Diagnostics read by the test suite (`tools/tauto-test-suite`, Rust
    // backend): when `TAUTO_REPORT` names a file, the steps counted against
    // the budget and the dropped probes are written there after the program
    // ends. They go to their own file, not to stderr, so that the program's
    // stderr stays exactly what the program wrote. They only read state and
    // change neither what runs nor the exit code. They are read at run time
    // rather than behind a feature, because the test suite runs generated
    // programs built the same way as for users.
    if let Some(path) = std::env::var_os("TAUTO_REPORT") {
        let steps = budget::STEPS.load(std::sync::atomic::Ordering::Relaxed);
        let report = format!(
            "tauto-budget-steps: {steps}\ntauto-probe-drops: {}\n",
            probe::dropped().join(",")
        );
        if let Err(e) = std::fs::write(&path, report) {
            eprintln!(
                "tauto: cannot write the report to {}: {e}",
                std::path::Path::new(&path).display()
            );
        }
    }
    code
}

/// Runs the program's `main` inside a host that is not a process: a page, a
/// UI, a test. The embedder gives the permissions and the arguments (the
/// default `Permissions` denies every kind) and has installed its
/// [`host::Host`] with [`host::set`] if the target has no system, and may
/// set the step limit with [`set_step_limit`]. `Err` is the
/// report [`run_main`] would print: a [`TautoError`] with its place, a panic
/// of a Rust extern, or `exit` with a code other than 0. Only one Tauto
/// program may run in a process at a time; concurrent and nested calls return
/// an error. The closure must finish or cancel every task it starts before it
/// returns. Permissions, arguments, division permission, and step counters
/// are restored on return or unwind. This function leaves the Rust panic hook
/// unchanged. With panic=abort, a panic aborts the process and cannot be
/// returned as an error.
pub fn run_embedded(
    granted: permissions::Permissions,
    args: Vec<String>,
    main: impl FnOnce() + Send,
) -> Result<(), String> {
    let _run = enter_run().map_err(|()| "the runtime is already in use".to_string())?;
    let state = EmbeddedState::save();
    permissions::set_for_run(granted);
    stdlib::set_args_for_run(args);
    let result = catch_unwind_report(main);
    drop(state);
    result
}

struct EmbeddedState {
    permissions: Option<permissions::Permissions>,
    args: Option<Vec<String>>,
    div_unbounded: bool,
    steps: (u64, u64),
}

impl EmbeddedState {
    fn save() -> Self {
        Self {
            permissions: permissions::snapshot(),
            args: stdlib::snapshot_args(),
            div_unbounded: div_unbounded(),
            steps: reset_steps(),
        }
    }
}

impl Drop for EmbeddedState {
    fn drop(&mut self) {
        permissions::restore(self.permissions.take());
        stdlib::restore_args(self.args.take());
        restore_div_unbounded(self.div_unbounded);
        restore_steps(self.steps);
    }
}

fn catch_unwind_report(main: impl FnOnce() + Send) -> Result<(), String> {
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(main)) {
        Ok(()) => Ok(()),
        Err(payload) => catch_unwind_payload(payload),
    }
}

/// Runs `main`, on a thread of `stack` bytes where there are threads, and
/// turns what ends it into a report.
fn catch(main: impl FnOnce() + Send, stack: Option<usize>) -> Result<(), String> {
    let previous = std::panic::take_hook();
    std::panic::set_hook(Box::new(|info| {
        let payload = info.payload();
        if cfg!(panic = "abort") {
            // Nothing unwinds to the report below (wasm32 aborts): the
            // report is made here, before the module traps.
            if payload.downcast_ref::<host::Exit>().is_none() {
                host::report(&format!("{}\n", report(payload)));
            }
        } else if payload.downcast_ref::<TautoError>().is_none()
            && payload.downcast_ref::<host::Exit>().is_none()
        {
            // A `TautoError` is reported below, and an `Exit` is no error; the
            // default report would repeat the one and misname the other.
            eprintln!("{info}");
        }
    }));
    main_thread::mark();
    let run = move || std::panic::catch_unwind(std::panic::AssertUnwindSafe(main));
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| match stack {
        Some(bytes) if THREADS => std::thread::scope(|s| {
            // The calling thread waits for the program, running what the
            // program hands it (`main_thread::run`) meanwhile.
            let (done, jobs) = main_thread::open();
            let program = std::thread::Builder::new()
                .stack_size(bytes)
                .spawn_scoped(s, move || {
                    let result = run();
                    let _ = done.send(main_thread::Message::Done);
                    result
                })
                .expect("a thread for the program");
            main_thread::serve(jobs);
            program.join().unwrap_or_else(Err)
        }),
        // `rust.main-thread`: the program stays on the main thread, but on a
        // stack of `stack_bytes` the thread switches to, so that it recurses
        // as deep as on a thread of its own.
        None if THREADS => large_stack::run(stack_bytes(), run),
        _ => run(),
    }));
    std::panic::set_hook(previous);
    match result {
        Ok(result) => result.or_else(catch_unwind_payload),
        Err(payload) => catch_unwind_payload(payload),
    }
}

fn catch_unwind_payload(payload: Box<dyn Any + Send>) -> Result<(), String> {
    if let Some(host::Exit(code)) = payload.downcast_ref::<host::Exit>() {
        return if *code == 0 {
            Ok(())
        } else {
            Err(format!("exit {code}"))
        };
    }
    Err(report(&*payload))
}

pub(crate) fn report(payload: &(dyn Any + Send)) -> String {
    if let Some(e) = payload.downcast_ref::<TautoError>() {
        match e.at {
            Some(at) => format!("{at}: {}", e.message),
            None => e.message.clone(),
        }
    } else if let Some(s) = payload.downcast_ref::<&str>() {
        format!("interrupted: {s}")
    } else if let Some(s) = payload.downcast_ref::<String>() {
        format!("interrupted: {s}")
    } else {
        "interrupted: a panic".to_string()
    }
}

/// Whether the target can start threads: wasm32 without the `atomics`
/// target feature cannot.
pub const THREADS: bool = !cfg!(all(target_family = "wasm", not(target_feature = "atomics")));
