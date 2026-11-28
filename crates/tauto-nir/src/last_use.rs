//! The last use of a name moves it (`docs/design/rust-backend.md`「Uses」): a read
//! that clones a local nothing reads afterwards is a move. Without this, a
//! shared value is cloned at every use, and a list walked by a loop or by
//! recursion is copied at each step.
//!
//! The analysis is a backward liveness over the expressions of a function, in
//! the order Rust evaluates them. What it cannot follow (a closure, a
//! `handle`, a `budget`) is opaque: everything it mentions stays live, and
//! nothing inside it changes. The body of a `handle` whose arms resume at
//! most by returning a value (no continuation is kept or taken) is followed
//! for the locals it binds itself: the program's top level runs in such a
//! `handle`, and a list built there by `xs := Cons(x, xs)` is otherwise
//! copied at each step.
//!
//! A local that a live value borrows from is live too: in
//! `let r := find(&rs, &name)`, `name` is not moved while `r` is used later,
//! though `name` itself is read no more. The language lets a duplicable value
//! be read while it is lent (`docs/design/ownership.md`「Freezing」); a move
//! there would end the owner Rust lends from.

use std::collections::HashSet;

use crate::*;

type Live = HashSet<u32>;

thread_local! {
    /// The locals bound outside the `handle` bodies being followed: they stay
    /// as they are, since an arm or the code the body runs in may read them.
    static PINNED: std::cell::RefCell<Live> = std::cell::RefCell::new(Live::new());
}

fn pinned(id: u32) -> bool {
    PINNED.with(|p| p.borrow().contains(&id))
}

thread_local! {
    /// For each local whose value may hold a borrow, the locals of the
    /// function it may borrow from (through other such locals too).
    static LENDERS: std::cell::RefCell<std::collections::HashMap<u32, Live>> =
        std::cell::RefCell::new(std::collections::HashMap::new());
}

/// Whether `id` is read later, or a value read later may borrow from it.
fn needed(id: u32, live: &Live) -> bool {
    live.contains(&id)
        || LENDERS.with(|l| {
            let l = l.borrow();
            live.iter()
                .any(|h| l.get(h).is_some_and(|s| s.contains(&id)))
        })
}

/// Whether a value of this type may hold a borrow. A data type, a type
/// parameter or a function may, whatever its arguments.
fn may_hold_ref(t: &Ty) -> bool {
    match t {
        Ty::Ref(_) | Ty::RefMut(_) | Ty::Data(..) | Ty::Union(_) | Ty::Param(_) | Ty::Fn(_) => true,
        Ty::Vec(a)
        | Ty::Array(a)
        | Ty::Slice(a)
        | Ty::Option(a)
        | Ty::Info(a)
        | Ty::BudgetAnswer(a)
        | Ty::SharedVar(_, a) => may_hold_ref(a),
        Ty::Result(a, b) | Ty::Pair(a, b) => may_hold_ref(a) || may_hold_ref(b),
        Ty::Std(_, args) => args.iter().any(may_hold_ref),
        _ => false,
    }
}

/// Whether a local bound at this type may hold a borrow: a local that is a
/// borrow is given the type of what it borrows.
fn holds(l: &Local, ty: &Ty) -> bool {
    matches!(
        l.repr,
        Repr::Ref | Repr::RefMut | Repr::FnRef | Repr::BorrowClosure
    ) || may_hold_ref(ty)
}

fn bound_locals(p: &Pat, out: &mut Vec<(Local, Ty)>) {
    match p {
        Pat::Bind(l, t) => out.push((l.clone(), t.clone())),
        Pat::Ctor { fields, .. } => {
            for f in fields {
                bound_locals(f, out);
            }
        }
        Pat::Variant { pat, .. } => bound_locals(pat, out),
        _ => {}
    }
}

/// What `e` borrows in place (`&x`), and the locals it reads, whose borrows
/// it may pass on.
fn roots(e: &Expr, refs: &mut Live, reads: &mut Live) {
    e.walk(&mut |x| match &x.kind {
        ExprKind::Ref(p) | ExprKind::RefMut(p) => {
            refs.insert(p.local.id);
        }
        ExprKind::Read { local, .. } => {
            reads.insert(local.id);
        }
        _ => {}
    });
}

/// The locals each holder of `body` may borrow from.
fn lenders(body: &Expr) -> std::collections::HashMap<u32, Live> {
    let mut refs: std::collections::HashMap<u32, Live> = std::collections::HashMap::new();
    let mut reads: std::collections::HashMap<u32, Live> = std::collections::HashMap::new();
    let mut add = |id: u32, from: &Expr| {
        let (mut r, mut v) = (Live::new(), Live::new());
        roots(from, &mut r, &mut v);
        refs.entry(id).or_default().extend(r);
        reads.entry(id).or_default().extend(v);
    };
    body.walk(&mut |x| match &x.kind {
        ExprKind::Block(b) => {
            for s in &b.stmts {
                match s {
                    Stmt::Let {
                        local, ty, init, ..
                    }
                    | Stmt::Var {
                        local, ty, init, ..
                    } if holds(local, ty) => add(local.id, init),
                    Stmt::Assign { target, value, .. }
                        if target.path.is_empty() && holds(&target.local, &target.ty) =>
                    {
                        add(target.local.id, value)
                    }
                    _ => {}
                }
            }
        }
        ExprKind::Match(m) => {
            for arm in &m.arms {
                let mut bound = Vec::new();
                bound_locals(&arm.pat, &mut bound);
                for (b, ty) in bound {
                    if holds(&b, &ty) {
                        add(b.id, &m.scrut);
                    }
                }
            }
        }
        _ => {}
    });
    // A holder read into another passes on what it borrows (`let r2 := r`).
    loop {
        let mut changed = false;
        let keys: Vec<u32> = refs.keys().copied().collect();
        for k in keys {
            let via: Vec<u32> = reads[&k]
                .iter()
                .filter(|h| **h != k)
                .filter_map(|h| refs.get(h))
                .flatten()
                .copied()
                .filter(|x| !refs[&k].contains(x))
                .collect();
            if !via.is_empty() {
                refs.get_mut(&k).unwrap().extend(via);
                changed = true;
            }
        }
        if !changed {
            break refs;
        }
    }
}

/// The locals a `let`, a `var` or a pattern binds anywhere in `e`.
fn bound_in(e: &Expr, out: &mut Live) {
    e.walk(&mut |x| match &x.kind {
        ExprKind::Block(b) => {
            for s in &b.stmts {
                if let Stmt::Let { local, .. } | Stmt::Var { local, .. } = s {
                    out.insert(local.id);
                }
            }
        }
        ExprKind::Match(m) => {
            for arm in &m.arms {
                let mut bound = Vec::new();
                binds(&arm.pat, &mut bound);
                out.extend(bound.into_iter().map(|(b, _)| b));
            }
        }
        _ => {}
    });
}

pub fn elide(pkg: &mut Package) {
    for f in &mut pkg.fns {
        let found = lenders(&f.body);
        LENDERS.with(|l| *l.borrow_mut() = found);
        let mut live = Live::new();
        live_in(&mut f.body, &mut live, true);
    }
}

/// The locals the node mentions anywhere, for what is opaque.
fn mentions(e: &Expr, out: &mut Live) {
    e.walk(&mut |x| match &x.kind {
        ExprKind::Read { local, .. } => {
            out.insert(local.id);
        }
        ExprKind::Ref(p) | ExprKind::RefMut(p) => {
            out.insert(p.local.id);
        }
        ExprKind::Call(c) => match &c.callee {
            Callee::Local(l) | Callee::Cont(l) => {
                out.insert(l.id);
            }
            _ => {}
        },
        ExprKind::Closure(c) => {
            out.extend(c.clones.iter().map(|l| l.id));
            out.extend(c.refs.iter().map(|reference| reference.outer.id));
            out.extend(c.owned_refs.iter().map(|local| local.id));
        }
        ExprKind::Handle(h) => {
            out.extend(h.captures.iter().map(|l| l.id));
            out.extend(h.clones.iter().map(|l| l.id));
        }
        _ => {}
    });
    // `walk` does not enter statements' targets.
    assigned(e, out);
}

fn assigned(e: &Expr, out: &mut Live) {
    e.walk(&mut |x| {
        if let ExprKind::Block(b) = &x.kind {
            block_targets(b, out);
        }
    });
}

fn block_targets(b: &Block, out: &mut Live) {
    for s in &b.stmts {
        match s {
            Stmt::Assign { target, .. } => {
                out.insert(target.local.id);
            }
            Stmt::While { body, .. } => block_targets(body, out),
            _ => {}
        }
    }
}

/// Makes `e` the expression it is after the elision, and `live` the set of
/// locals live before it, given the ones live after it.
fn live_in(e: &mut Expr, live: &mut Live, mutate: bool) {
    match &mut e.kind {
        ExprKind::Unit
        | ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Text(_)
        | ExprKind::Declaration(_) => {}
        ExprKind::FnValue { .. } => {}
        ExprKind::Read { local, how } => {
            if mutate
                && *how == Use::Clone
                && local.repr == Repr::Plain
                && !needed(local.id, live)
                && !pinned(local.id)
            {
                *how = Use::Move;
            }
            live.insert(local.id);
        }
        ExprKind::Ref(p) | ExprKind::RefMut(p) => {
            live.insert(p.local.id);
        }
        ExprKind::Call(c) => {
            match &c.callee {
                Callee::Local(l) | Callee::Cont(l) => {
                    live.insert(l.id);
                }
                _ => {}
            }
            for a in c.args.iter_mut().rev() {
                live_in(a, live, mutate);
            }
            if let Callee::Value(f) = &mut c.callee {
                live_in(f, live, mutate);
            }
        }
        ExprKind::Arith { args, .. } | ExprKind::Cmp { args, .. } | ExprKind::Eq { args, .. } => {
            for a in args.iter_mut().rev() {
                live_in(a, live, mutate);
            }
        }
        ExprKind::Not(a)
        | ExprKind::TempRef(a)
        | ExprKind::Shown(a)
        | ExprKind::Unreachable(a)
        | ExprKind::FnCast(a) => live_in(a, live, mutate),
        ExprKind::Inject { value, .. }
        | ExprKind::Remap { value, .. }
        | ExprKind::Deref { value, .. } => live_in(value, live, mutate),
        ExprKind::And(a, b) | ExprKind::Or(a, b) => {
            // `b` may not run.
            let after = live.clone();
            live_in(b, live, mutate);
            live.extend(after);
            live_in(a, live, mutate);
        }
        ExprKind::Ctor { fields, .. } => {
            for (_, f) in fields.iter_mut().rev() {
                live_in(f, live, mutate);
            }
        }
        ExprKind::Field { base, .. } => live_in(base, live, mutate),
        ExprKind::If {
            cond,
            then,
            otherwise,
        } => {
            let after = live.clone();
            live_in(then, live, mutate);
            let mut other = after;
            if let Some(o) = otherwise {
                live_in(o, &mut other, mutate);
            }
            live.extend(other);
            live_in(cond, live, mutate);
        }
        ExprKind::Block(b) => {
            live_block(b, live, mutate);
            // A block that gives a local a new value does not end what the
            // local held before it for the code that runs before the block:
            // only an assignment written right after a read in the same
            // block (`xs := Cons(x, xs)`) makes that read a move, as the
            // ownership pass sees one (`f(xs, { xs := ys; 0 })` keeps `xs`).
            let mut targets = Live::new();
            block_targets(b, &mut targets);
            live.extend(targets);
        }
        ExprKind::Match(m) => {
            let after = live.clone();
            let mut union = Live::new();
            // The arms that have a guard may fall to a later one.
            let mut arm_lives = Vec::new();
            for arm in m.arms.iter_mut() {
                let mut l = after.clone();
                live_in(&mut arm.body, &mut l, mutate);
                arm_lives.push(l);
            }
            for l in &arm_lives {
                union.extend(l.iter().copied());
            }
            for (arm, l) in m.arms.iter_mut().zip(arm_lives.iter_mut()) {
                if let Some(g) = &mut arm.guard {
                    let mut gl = union.clone();
                    gl.extend(after.iter().copied());
                    // A guard that fails leaves the value to a later arm, and
                    // one that holds leaves what the arm binds to its body:
                    // no read in it is a last use (a move of a binding there
                    // would take what the body or the scrutinee still owns).
                    live_in(g, &mut gl, false);
                    l.extend(gl);
                }
                // A name the pattern binds is new in each run of the arm.
                let mut bound = Vec::new();
                binds(&arm.pat, &mut bound);
                for (b, _) in &bound {
                    l.remove(b);
                }
            }
            // `match xs` of a name nobody reads again where an arm takes the
            // value apart: Rust moves the parts out. When no arm takes a
            // part, the match leaves `xs` as it is.
            if mutate
                && let ExprKind::Read { local, how } = &mut m.scrut.kind
                && *how == Use::Clone
                && local.repr == Repr::Plain
                && !pinned(local.id)
                // A machine that runs the match takes the scrutinee out of
                // its local: one read again after the match is not moved.
                && !needed(local.id, &after)
                // One arm that takes a part out of it moves the scrutinee
                // into the match, so an arm that takes nothing cannot read
                // it either: the backend holds the value in a temporary
                // (`match unrc(x) { Cons(Some(w), more) => …, _ => … x … }`).
                && (!m.arms.iter().any(|arm| {
                    let mut bound = Vec::new();
                    binds(&arm.pat, &mut bound);
                    bound.iter().any(|(_, ty)| !is_copy(ty))
                }) || arm_lives.iter().all(|l| !l.contains(&local.id)))
            {
                *how = Use::Move;
            }
            *live = after;
            for l in arm_lives {
                live.extend(l);
            }
            live_in(&mut m.scrut, live, mutate);
        }
        ExprKind::Handle(h) if !h.m && !h.kept && h.susp.is_empty() => {
            // What the arms mention is live while the body runs and after it.
            let mut arms = Live::new();
            mentions(e, &mut arms);
            let ExprKind::Handle(h) = &mut e.kind else {
                unreachable!()
            };
            let mut inside = Live::new();
            bound_in(&h.body, &mut inside);
            let outer: Live = arms.difference(&inside).copied().collect();
            let added: Vec<u32> = PINNED.with(|p| {
                let mut p = p.borrow_mut();
                outer.iter().copied().filter(|id| p.insert(*id)).collect()
            });
            let mut l = live.clone();
            l.extend(outer.iter().copied());
            live_in(&mut h.body, &mut l, mutate);
            PINNED.with(|p| {
                let mut p = p.borrow_mut();
                for id in &added {
                    p.remove(id);
                }
            });
            live.extend(l);
            live.extend(outer);
        }
        ExprKind::Closure(_) | ExprKind::Perform(_) | ExprKind::Handle(_) | ExprKind::Budget(_) => {
            if let ExprKind::Perform(p) = &mut e.kind {
                for a in p.args.iter_mut().rev() {
                    live_in(a, live, mutate);
                }
            } else {
                mentions(e, live);
            }
        }
    }
}

fn binds(p: &Pat, out: &mut Vec<(u32, Ty)>) {
    match p {
        Pat::Bind(l, t) => out.push((l.id, t.clone())),
        Pat::Ctor { fields, .. } => {
            for f in fields {
                binds(f, out);
            }
        }
        Pat::Variant { pat, .. } => binds(pat, out),
        _ => {}
    }
}

fn is_copy(t: &Ty) -> bool {
    matches!(
        t,
        Ty::Int(_) | Ty::Bool | Ty::Unit | Ty::Never | Ty::Float | Ty::Float32 | Ty::Ref(_)
    ) && !matches!(t, Ty::Int(Width::Nat))
}

fn live_block(b: &mut Block, live: &mut Live, mutate: bool) {
    if let Some(t) = &mut b.tail {
        live_in(t, live, mutate);
    }
    for s in b.stmts.iter_mut().rev() {
        match s {
            Stmt::Let { local, init, .. } | Stmt::Var { local, init, .. } => {
                live.remove(&local.id);
                live_in(init, live, mutate);
            }
            Stmt::Assign { target, value, .. } => {
                if target.path.is_empty() {
                    live.remove(&target.local.id);
                } else {
                    live.insert(target.local.id);
                }
                live_in(value, live, mutate);
            }
            Stmt::Expr(e) => live_in(e, live, mutate),
            Stmt::Return { value, .. } => {
                live.clear();
                if let Some(v) = value {
                    live_in(v, live, mutate);
                }
            }
            Stmt::While { cond, body, .. } => {
                // The set live at the head of the loop, until it settles.
                let exit = live.clone();
                let mut head = exit.clone();
                loop {
                    let mut l = head.clone();
                    live_block(&mut body.clone(), &mut l, false);
                    l.extend(exit.iter().copied());
                    live_in(&mut cond.clone(), &mut l, false);
                    l.extend(head.iter().copied());
                    if l.len() == head.len() {
                        break;
                    }
                    head = l;
                }
                if mutate {
                    let mut l = head.clone();
                    live_block(body, &mut l, true);
                    l.extend(exit.iter().copied());
                    live_in(cond, &mut l, true);
                }
                *live = head;
            }
        }
    }
}
