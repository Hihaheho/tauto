//! `&mut` and `var` in programs in the proof language.
//!
//! A function that takes `&mut` parameters is read as a pure one that
//! returns, with its value, the parameters' last values:
//!
//! ```text
//! fn f(c: &mut C, x: A): R { body }   is   fn f(c: C, x: A): Mut1(R, C) { body' }
//! ```
//!
//! `MutK(R, S1, …, SK)` is a family with the one constructor
//! `mutK(value': R, s'1: S1, …, s'K: SK)` (fields a program cannot name, so
//! they never stand for a program's own), declared the first time a function
//! needs it. In `body'`, the state (the `&mut` parameters and the `var`s in
//! scope) is passed along by name:
//!
//! * a call `g(&mut x, &mut y.f, e)` is
//!   `match g(x, y.f, e) { mut2(v, x, t) => … }`, `y` then made again with
//!   `t` as its field `f`; the call's value is `v`;
//! * `x := e` and `var x = e` are `match mut0(e) { mut0(x) => … }`;
//! * a `match` (or an `if`, which is a `match` on `true` and `false`) that changes
//!   the state returns the whole state, `mutK(v, s1, …)`, and what follows
//!   takes it apart; in the function's last position each arm ends the
//!   function itself;
//! * the function ends with `mutK(v, p1, …)`, its `&mut` parameters' last
//!   values.
//!
//! The arguments are evaluated in the order written: an argument read before
//! a later one changes the state is bound first. `&x` is `x`, and `()` is
//! `Star` (its type `Unit`). Extraction reads the function as written.

use crate::surface::Name;
use std::collections::HashSet;
use std::sync::Arc;

use tauto_message::msg;
use tauto_parol::Span;

use super::{Diagnostic, Kernel, err};
use crate::surface::{
    Constructor, FnDecl, InductiveDecl, MatchArm, Pattern, Stmt, SurfaceTerm, TermKind,
};

type T = SurfaceTerm;

fn var(name: impl Into<Name>, span: Span) -> T {
    T::var(&name.into(), span)
}

fn app(function: impl Into<Name>, arguments: Vec<T>, span: Span) -> T {
    T::app(&function.into(), arguments, span)
}

/// The family and the constructor that carry a value and `k` states.
pub(super) fn family(k: usize) -> (Name, Name) {
    let (family, constructor) = tauto_surface::bindings::state_family(k);
    (family.into(), constructor.into())
}

fn is_unit(t: &T) -> bool {
    t.is_unit()
}

fn any(t: &T, p: &dyn Fn(&T) -> bool) -> bool {
    let mut found = false;
    crate::surface::walk::term(&mut t.clone(), &mut |t: &mut T| found |= p(t));
    found
}

fn changes(stmts: &[Stmt]) -> bool {
    stmts
        .iter()
        .any(|s| matches!(s, Stmt::Var { .. } | Stmt::Assign { .. }))
}

/// Whether `t` changes a state: it holds a `&mut`, a `var` or a `:=`.
fn mutates(t: &T) -> bool {
    any(t, &|t| match &*t.kind {
        TermKind::Borrow { mutable: true, .. } => true,
        TermKind::Block(stmts) => changes(stmts),
        _ => false,
    })
}

fn holds_borrow(t: &T) -> bool {
    any(t, &|t| matches!(&*t.kind, TermKind::Borrow { .. }))
}

fn needs(f: &FnDecl) -> bool {
    // A function with effects is read by `check/effects.rs` or not at all.
    if f.effects.as_ref().is_some_and(|e| !e.is_empty()) {
        return false;
    }
    if f.borrows.iter().any(Option::is_some) {
        return true;
    }
    // A loop or a `return` keeps the function executable, and so does a
    // `handle` where the state changes: its arms run under the handler and
    // resume through `k`, so the state cannot be passed along by name.
    if mutates(&f.body) && any(&f.body, &|t| matches!(&*t.kind, TermKind::Handle { .. })) {
        return false;
    }
    let other = any(&f.body, &|t| match &*t.kind {
        TermKind::Block(stmts) => stmts.iter().any(|s| {
            !matches!(
                s,
                Stmt::Let { .. }
                    | Stmt::Var { borrow: false, .. }
                    | Stmt::Assign { .. }
                    | Stmt::Expr(_)
            )
        }),
        _ => false,
    });
    !other
        && any(&f.body, &|t| match &*t.kind {
            TermKind::Borrow { .. } | TermKind::If { .. } => true,
            TermKind::Block(stmts) => changes(stmts),
            _ => is_unit(t),
        })
}

/// `t` made ready for the rewrite:
///
/// * `a && b` and `a || b` whose `b` changes the state are matches on `a`,
///   so `b` runs only when it would;
/// * a `match` on a variable that an arm changing the state uses matches
///   `mut0(x)` instead: the rewrite takes the variable out of scope in such
///   an arm.
fn prepare(t: &T) -> T {
    let mut t = t.clone();
    crate::surface::walk::term(&mut t, &mut |t: &mut T| {
        let sp = t.span;
        match Arc::make_mut(&mut t.kind) {
            TermKind::App {
                function,
                arguments,
            } if arguments.len() == 2 && mutates(&arguments[1]) => {
                let TermKind::Var(op) = &*function.kind else {
                    return;
                };
                let (a, b) = (arguments[0].clone(), arguments[1].clone());
                let (then, otherwise) = if tauto_surface::bindings::is_library(op, "&&") {
                    (b, var(&tauto_surface::bindings::library_name("false"), sp))
                } else if tauto_surface::bindings::is_library(op, "||") {
                    (var(&tauto_surface::bindings::library_name("true"), sp), b)
                } else {
                    return;
                };
                let arm = |name: &str, body: T| MatchArm {
                    goal: None,
                    pattern: Pattern::Ctor {
                        name: tauto_surface::bindings::library_name(name),
                        args: Vec::new(),
                    },
                    guard: None,
                    body,
                };
                t.kind = Arc::new(TermKind::Match {
                    binder: None,
                    scrutinee: Box::new(a),
                    result: Some(Box::new(var(
                        &tauto_surface::bindings::library_name("Bool"),
                        sp,
                    ))),
                    arms: vec![arm("true", then), arm("false", otherwise)],
                    binder_unused: None,
                });
            }
            TermKind::Match {
                scrutinee, arms, ..
            } => {
                let TermKind::Var(x) = &*scrutinee.kind else {
                    return;
                };
                // Only an arm that changes the state is rebuilt with the
                // state passed by name, where `x` would be out of scope; an
                // arm that does not is read as written, and the kernel's own
                // match reads `x` there. Copying `x` then would only hide
                // that the match is on `x`, so a recursive call on a part of
                // it would no longer be structural.
                if !arms
                    .iter()
                    .any(|a| mutates(&a.body) && super::occurs(&a.body, x))
                {
                    return;
                }
                // `match mut0(x) { mut0(x') => match x' { … } }`
                let (_, ctor) = family(0);
                let copy = Name::Local(tauto_surface::identity::LocalRef::fresh(format!("{x}'m")));
                let inner = T::new(
                    TermKind::Match {
                        binder: None,
                        scrutinee: Box::new(var(&copy, sp)),
                        result: None,
                        arms: std::mem::take(arms),
                        binder_unused: None,
                    },
                    sp,
                );
                **scrutinee = app(&ctor, vec![(**scrutinee).clone()], sp);
                *arms = vec![MatchArm {
                    goal: None,
                    pattern: Pattern::Ctor {
                        name: ctor,
                        args: vec![Pattern::Bind { name: copy, unused: None }],
                    },
                    guard: None,
                    body: inner,
                }];
            }
            _ => {}
        }
    });
    t
}

enum Bind {
    /// `match call { mutK(value, outs…) => … }`.
    Call {
        call: T,
        value: Name,
        outs: Vec<Name>,
    },
    /// `let name: ty = value`, as written.
    Let { name: Name, ty: Option<T>, value: T },
}

struct Rewrite<'k> {
    kernel: &'k Kernel,
    /// The states in scope, the latest last: each name and its type when
    /// known.
    states: Vec<(Name, Option<T>)>,
    /// The `&mut` parameters, which the function returns.
    outs: Vec<Name>,
    /// The families `MutK` used.
    used: HashSet<usize>,
    fresh: usize,
}

impl Rewrite<'_> {
    fn fresh(&mut self) -> Name {
        self.fresh += 1;
        tauto_surface::identity::LocalRef::fresh(format!("v'{}", self.fresh)).into()
    }

    fn state(&self, name: &Name) -> Option<&Option<T>> {
        self.states
            .iter()
            .rev()
            .find(|(n, _)| n == name)
            .map(|(_, t)| t)
    }

    /// Whether the state `name` is a `&mut` parameter, not a `var`.
    fn borrowed(&self, name: &Name) -> bool {
        let depth = self.states.iter().rposition(|(n, _)| n == name);
        depth.is_some_and(|d| d < self.outs.len() && self.outs.contains(name))
    }

    fn ctor(&mut self, k: usize, value: T, states: Vec<T>, span: Span) -> T {
        self.used.insert(k);
        let mut args = vec![value];
        args.extend(states);
        app(&family(k).1, args, span)
    }

    /// `binds` around `rest`, the first outermost; `goal` is the type of
    /// the whole, when known.
    fn wrap(&mut self, binds: Vec<Bind>, mut rest: T, goal: Option<&T>) -> T {
        for b in binds.into_iter().rev() {
            let span = rest.span;
            rest = match b {
                Bind::Call { call, value, outs } => {
                    self.used.insert(outs.len());
                    let mut args = vec![Pattern::Bind { name: value, unused: None }];
                    args.extend(outs.into_iter().map(Pattern::bind));
                    T::new(
                        TermKind::Match {
                            binder: None,
                            scrutinee: Box::new(call),
                            result: goal.cloned().map(Box::new),
                            arms: vec![MatchArm {
                                goal: None,
                                pattern: Pattern::Ctor {
                                    name: family(args.len() - 1).1,
                                    args,
                                },
                                guard: None,
                                body: rest,
                            }],
                            binder_unused: None,
                        },
                        span,
                    )
                }
                Bind::Let { name, ty, value } => T::new(
                    TermKind::Block(vec![
                        Stmt::Let {
                            stack: None,
                            name,
                            ty,
                            value,
                            borrow: false,
                            borrow_mut: false,
                            unused: None,
                        },
                        Stmt::Expr(rest),
                    ]),
                    span,
                ),
            };
        }
        rest
    }

    /// `name` bound to `value`.
    fn assign(&mut self, name: &Name, value: T, binds: &mut Vec<Bind>) {
        let span = value.span;
        let value = match self.state(name).cloned().flatten() {
            Some(t) => vec![t, value],
            None => vec![value],
        };
        self.used.insert(0);
        binds.push(Bind::Call {
            call: app(&family(0).1, value, span),
            value: name.clone(),
            outs: Vec::new(),
        });
    }

    /// The type of the state `name` as a record: its constructor and fields.
    fn record_of(&self, name: &Name, span: Span) -> Result<(Name, Vec<Name>), Diagnostic> {
        let head = match self.state(name) {
            Some(Some(t)) => match &*t.kind {
                TermKind::Var(n) => Some(n.clone()),
                TermKind::App { function, .. } => match &*function.kind {
                    TermKind::Var(n) => Some(n.clone()),
                    _ => None,
                },
                _ => None,
            },
            _ => None,
        };
        let records = self.kernel.records();
        match head.and_then(|h| records.get(&h).cloned()) {
            Some(r) => Ok(r),
            None => err(
                msg!("kernel-mut-field-family", name = (name).to_string()),
                span,
            ),
        }
    }

    /// The terms `ts`, evaluated in order, each read before what follows it
    /// changes the state.
    fn all(&mut self, ts: &[T], binds: &mut Vec<Bind>) -> Result<Vec<T>, Diagnostic> {
        self.all_lending(ts, &[], binds)
    }

    /// `all`, where `lent[i]` marks a place a call lends `&mut`: the callee
    /// reads it when it runs, after the arguments to its right, so it is
    /// read after what they change, as the binary does.
    fn all_lending(
        &mut self,
        ts: &[T],
        lent: &[bool],
        binds: &mut Vec<Bind>,
    ) -> Result<Vec<T>, Diagnostic> {
        let mut parts = Vec::new();
        for t in ts {
            let mut own = Vec::new();
            let v = self.expr(t, &mut own, None)?;
            parts.push((own, v));
        }
        let last_change = parts.iter().rposition(|(b, _)| !b.is_empty());
        let mut values = Vec::new();
        for (i, (own, v)) in parts.into_iter().enumerate() {
            binds.extend(own);
            // Only reads of mutable state can change across later bindings.
            // An immutable recursive field retains its structural identity.
            let read_early = !lent.get(i).copied().unwrap_or(false)
                && last_change.is_some_and(|l| i < l)
                && self
                    .states
                    .iter()
                    .any(|(state, _)| super::occurs(&v, state));
            if read_early {
                let name = self.fresh();
                let span = v.span;
                self.used.insert(0);
                binds.push(Bind::Call {
                    call: app(&family(0).1, vec![v], span),
                    value: name.clone(),
                    outs: Vec::new(),
                });
                values.push(var(&name, span));
            } else {
                values.push(v);
            }
        }
        Ok(values)
    }

    /// The value of `t`, what it needs bound first pushed to `binds`. `want`
    /// is its type when known, which a `match` that changes the state needs.
    fn expr(&mut self, t: &T, binds: &mut Vec<Bind>, want: Option<&T>) -> Result<T, Diagnostic> {
        let sp = t.span;
        // Rewriting a source expression keeps its occurrence for checked
        // implicit-argument metadata, including calls nested in effect code.
        let same = |kind| Ok(t.with_kind(kind, sp));
        match &*t.kind {
            _ if is_unit(t) => Ok(var(&tauto_surface::bindings::library_name("Star"), sp)),
            TermKind::App {
                function,
                arguments,
            } => {
                let TermKind::Var(g) = &*function.kind else {
                    let function = self.expr(function, binds, None)?;
                    let arguments = self.all(arguments, binds)?;
                    return same(TermKind::App {
                        function: Box::new(function),
                        arguments,
                    });
                };
                // The places `&mut` lends to a callee's `&mut` parameter, read
                // when the call runs. A constructor field of type `&mut T`, and
                // an item-lending callee (`borrows(…)` / borrow result), keep
                // the place in Nib: erase the borrow without a Mut'k out.
                let place_call = !self.kernel.ctors.contains_key(g)
                    && !self.kernel.item_lends.contains(g);
                let mut places = Vec::new();
                let mut plain = Vec::new();
                let mut lent = Vec::new();
                for a in arguments {
                    match &*a.kind {
                        TermKind::Borrow {
                            mutable: true,
                            term,..
                        } if place_call => {
                            lent.push(true);
                            let place = match &*term.kind {
                                TermKind::Var(x) if self.state(x).is_some() => (x.clone(), None),
                                TermKind::Field { base, name } => match &*base.kind {
                                    TermKind::Var(x) if self.state(x).is_some() => {
                                        (x.clone(), Some(name.clone()))
                                    }
                                    _ => {
                                        return err(msg!("kernel-mut-lends"), a.span);
                                    }
                                },
                                _ => {
                                    return err(msg!("kernel-mut-lends"), a.span);
                                }
                            };
                            places.push(place);
                            plain.push((**term).clone());
                        }
                        TermKind::Borrow {
                            mutable: true,
                            term,..
                        } => {
                            lent.push(false);
                            plain.push((**term).clone());
                        }
                        _ => {
                            lent.push(false);
                            plain.push(a.clone());
                        }
                    }
                }
                let arguments = self.all_lending(&plain, &lent, binds)?;
                // The head keeps its occurrence too: the constructor the
                // kernel selects for it (`Batch` of two enums) is recorded
                // by that occurrence, and extraction reads it back by it.
                let call = same(TermKind::App {
                    function: function.clone(),
                    arguments,
                })?;
                if places.is_empty() {
                    return Ok(call);
                }
                let value = self.fresh();
                let mut outs = Vec::new();
                let mut fields = Vec::new();
                for (x, field) in &places {
                    match field {
                        None => outs.push(x.clone()),
                        Some(f) => {
                            let t = self.fresh();
                            outs.push(t.clone());
                            fields.push((x.clone(), f.clone(), t));
                        }
                    }
                }
                self.used.insert(outs.len());
                binds.push(Bind::Call {
                    call,
                    value: value.clone(),
                    outs,
                });
                for (x, f, t) in fields {
                    let (ctor, names) = self.record_of(&x, sp)?;
                    let made = names
                        .iter()
                        .map(|n| match n.as_str() == f {
                            true => var(&t, sp),
                            false => T::new(
                                TermKind::Field {
                                    base: Box::new(var(&x, sp)),
                                    name: n.to_string(),
                                },
                                sp,
                            ),
                        })
                        .collect();
                    self.assign(&x, app(&ctor, made, sp), binds);
                }
                Ok(var(&value, sp))
            }
            // `&x` and `&mut x` are the place's value to the kernel. Nib checks
            // exclusivity; proofs erase the borrow the same way for both.
            TermKind::Borrow { term, .. } => self.expr(term, binds, want),
            TermKind::Field { base, name } => same(TermKind::Field {
                base: Box::new(self.expr(base, binds, None)?),
                name: name.clone(),
            }),
            TermKind::Record { name, fields, .. } => {
                let values: Vec<T> = fields.iter().map(|(_, v)| v.clone()).collect();
                let values = self.all(&values, binds)?;
                same(TermKind::Record {
                    name: name.clone(),
                    fields: fields.iter().map(|(n, _)| n.clone()).zip(values).collect(),
                    base: None,
                })
            }
            TermKind::Lam { .. } | TermKind::BorrowLam { .. } if mutates(t) => {
                err(msg!("kernel-mut-lambda"), sp)
            }
            TermKind::If { .. } => {
                let m = if_match(t);
                self.expr(&m, binds, want)
            }
            TermKind::Match {
                scrutinee,
                result,
                binder,
                arms,
                ..
            } => {
                let scrutinee = self.expr(scrutinee, binds, None)?;
                if self.states.is_empty() || !arms.iter().any(|a| mutates(&a.body)) {
                    let goal = result.as_deref().cloned().or(want.cloned());
                    let arms = arms
                        .iter()
                        .map(|a| {
                            Ok(MatchArm {
                                goal: a.goal.clone(),
                                pattern: a.pattern.clone(),
                                guard: a.guard.clone(),
                                body: self.pure(&a.body, goal.as_ref())?,
                            })
                        })
                        .collect::<Result<_, Diagnostic>>()?;
                    return same(TermKind::Match {
                        binder: binder.clone(),
                        scrutinee: Box::new(scrutinee),
                        result: result.clone().or(goal.clone().map(Box::new)),
                        arms,
                        binder_unused: None,
                    });
                }
                // The whole state goes in and comes out.
                let Some(value_ty) = result.as_deref().cloned().or(want.cloned()) else {
                    return err(msg!("kernel-mut-match-type"), sp);
                };
                // The latest binding of each state, all typed.
                let mut names: Vec<Name> = Vec::new();
                for (n, _) in self.states.iter().rev() {
                    if !names.contains(n) {
                        names.push(n.clone());
                    }
                }
                names.reverse();
                let mut tys = vec![value_ty];
                for n in &names {
                    match self.state(n).cloned().flatten() {
                        Some(t) => tys.push(t),
                        None => {
                            return err(msg!("kernel-mut-var-type", name = (n).to_string()), sp);
                        }
                    }
                }
                let k = names.len();
                let finish = names.clone();
                let whole_ty = app(&family(k).0, tys, sp);
                let arms = arms
                    .iter()
                    .map(|a| {
                        let body = self.tail(&a.body, &finish, Some(&whole_ty))?;
                        Ok(MatchArm {
                            // A goal written on the arm is the type of its value; the arm
                            // now gives the value with the states, so it is not compared.
                            goal: None,
                            pattern: a.pattern.clone(),
                            guard: a.guard.clone(),
                            body,
                        })
                    })
                    .collect::<Result<_, Diagnostic>>()?;
                self.used.insert(k);
                let whole = same(TermKind::Match {
                    binder: binder.clone(),
                    scrutinee: Box::new(scrutinee),
                    result: Some(Box::new(whole_ty)),
                    arms,
                    binder_unused: None,
                })?;
                let value = self.fresh();
                binds.push(Bind::Call {
                    call: whole,
                    value: value.clone(),
                    outs: names,
                });
                Ok(var(&value, sp))
            }
            TermKind::Block(stmts) => self.block(stmts, binds, want, true),
            TermKind::Var(_)
            | TermKind::Nat(_)
            | TermKind::Float(_)
            | TermKind::Text(_)
            | TermKind::Bool(_)
            | TermKind::Hole(_)
            | TermKind::Pi { .. } => Ok(t.clone()),
            // A lambda that changes no state: its `if`s are matches, as they
            // are outside it.
            TermKind::Lam { .. } => {
                let mut t = t.clone();
                crate::surface::walk::term(&mut t, &mut |t: &mut T| {
                    if matches!(&*t.kind, TermKind::If { .. }) {
                        *t = if_match(t);
                    }
                });
                Ok(t)
            }
            _ if !mutates(t) => Ok(t.clone()),
            _ => err(msg!("kernel-mut-term"), sp),
        }
    }

    fn pure(&mut self, t: &T, want: Option<&T>) -> Result<T, Diagnostic> {
        let mut binds = Vec::new();
        let v = self.expr(t, &mut binds, want)?;
        Ok(self.wrap(binds, v, want))
    }

    /// The statements of a block; its value is the last one's (when
    /// `valued`).
    fn block(
        &mut self,
        stmts: &[Stmt],
        binds: &mut Vec<Bind>,
        want: Option<&T>,
        valued: bool,
    ) -> Result<T, Diagnostic> {
        let depth = self.states.len();
        let mut value = None;
        for (i, s) in stmts.iter().enumerate() {
            let last = valued && i + 1 == stmts.len();
            match s {
                Stmt::Let {
                    name,
                    ty: t,
                    value: v,
                    ..
                } => {
                    let t = t.clone();
                    let v = self.expr(v, binds, t.as_ref())?;
                    if self.states.is_empty() {
                        binds.push(Bind::Let {
                            name: name.clone(),
                            ty: t,
                            value: v,
                        });
                    } else {
                        // A `let` stands for its value (`expand_lets`), which
                        // would read the state as it is where the name is
                        // used: bound, it reads the state as it is here.
                        let span = v.span;
                        let args = t.into_iter().chain(std::iter::once(v)).collect();
                        self.used.insert(0);
                        binds.push(Bind::Call {
                            call: app(&family(0).1, args, span),
                            value: name.clone(),
                            outs: Vec::new(),
                        });
                    }
                }
                Stmt::Var {
                    name,
                    ty: t,
                    value: v,
                    borrow: false,
                    ..
                } => {
                    let t = t.clone();
                    let v = self.expr(v, binds, t.as_ref())?;
                    self.states.push((name.clone(), t));
                    self.assign(name, v, binds);
                }
                // `x.f := v` is `x := X { f: v, … }`, the other fields read
                // from `x`.
                Stmt::Assign {
                    name,
                    place: Some(p),
                    value: v,
                    ..
                } if matches!(&*p.kind, TermKind::Field { base, .. }
                    if matches!(&*base.kind, TermKind::Var(x) if x == name))
                    && self.state(name).is_some() =>
                {
                    let TermKind::Field { name: field, .. } = &*p.kind else {
                        unreachable!("matched a field")
                    };
                    let sp = p.span;
                    let v = self.expr(v, binds, None)?;
                    let (ctor, names) = self.record_of(name, sp)?;
                    let mut v = Some(v);
                    let made = names
                        .iter()
                        .map(|n| match n.as_str() == field {
                            true => v.take().expect("one field of that name"),
                            false => T::new(
                                TermKind::Field {
                                    base: Box::new(var(name, sp)),
                                    name: n.to_string(),
                                },
                                sp,
                            ),
                        })
                        .collect();
                    if v.is_some() {
                        return err(msg!("kernel-mut-field-family", name = name.to_string()), sp);
                    }
                    self.assign(name, app(&ctor, made, sp), binds);
                }
                Stmt::Assign { place: Some(p), .. } => {
                    return err(
                        msg!(
                            "kernel-effect-assign-field",
                            place = crate::surface::print::print_term(p)
                        ),
                        p.span,
                    );
                }
                Stmt::Assign {
                    name,
                    value: v,
                    deref,
                    ..
                } => {
                    if self.state(name).is_none() {
                        return err(msg!("kernel-mut-assign", name = (name).to_string()), v.span);
                    }
                    // A `&mut` parameter is written through, `*x := v`; a
                    // `var` is assigned, `x := v`. The state is the same.
                    let borrow = self.borrowed(name);
                    if borrow && deref.is_none() {
                        return err(
                            msg!("kernel-assign-through-borrow", place = name.to_string()),
                            v.span,
                        );
                    }
                    if !borrow && deref.is_some() {
                        return err(
                            msg!("kernel-deref-needs-mut-borrow", place = name.to_string()),
                            v.span,
                        );
                    }
                    let want = self.state(name).cloned().flatten();
                    let v = self.expr(v, binds, want.as_ref())?;
                    self.assign(name, v, binds);
                }
                Stmt::Expr(e) if last => value = Some(self.expr(e, binds, want)?),
                Stmt::Expr(e) => {
                    let unit = var(&tauto_surface::bindings::library_name("Unit"), e.span);
                    self.expr(e, binds, Some(&unit))?;
                }
                _ => {
                    return err(msg!("kernel-mut-block"), t_span(stmts));
                }
            }
        }
        self.states.truncate(depth);
        Ok(value.unwrap_or_else(|| {
            var(
                &tauto_surface::bindings::library_name("Star"),
                t_span(stmts),
            )
        }))
    }

    /// `t` in last position: the term that ends with `mutK(v, finish…)`.
    /// `goal` is its type, when known.
    fn tail(&mut self, t: &T, finish: &[Name], goal: Option<&T>) -> Result<T, Diagnostic> {
        let sp = t.span;
        match &*t.kind {
            TermKind::If { .. } => self.tail(&if_match(t), finish, goal),
            // Each arm ends the function: a `match` on the steps stays one
            // (`steps.rs`).
            TermKind::Match {
                scrutinee,
                binder,
                arms,
                ..
            } if !finish.is_empty() || arms.iter().any(|a| mutates(&a.body)) => {
                let mut binds = Vec::new();
                let scrutinee = self.expr(scrutinee, &mut binds, None)?;
                let arms = arms
                    .iter()
                    .map(|a| {
                        Ok(MatchArm {
                            // The arm gives its value with the states: a goal written on it,
                            // the value's type, is not compared.
                            goal: None,
                            pattern: a.pattern.clone(),
                            guard: a.guard.clone(),
                            body: self.tail(&a.body, finish, goal)?,
                        })
                    })
                    .collect::<Result<_, Diagnostic>>()?;
                let m = T::new(
                    TermKind::Match {
                        binder: binder.clone(),
                        scrutinee: Box::new(scrutinee),
                        result: goal.cloned().map(Box::new),
                        arms,
                        binder_unused: None,
                    },
                    sp,
                );
                Ok(self.wrap(binds, m, goal))
            }
            TermKind::Block(stmts) if matches!(stmts.last(), Some(Stmt::Expr(_))) => {
                let Some((Stmt::Expr(last), init)) = stmts.split_last() else {
                    unreachable!()
                };
                let depth = self.states.len();
                let mut binds = Vec::new();
                self.block(init, &mut binds, None, false)?;
                // `block` drops the `var`s it declared; the last term sees
                // them.
                let mut inner = Vec::new();
                for s in init {
                    if let Stmt::Var { name, ty: t, .. } = s {
                        inner.push((name.clone(), t.clone()));
                    }
                }
                self.states.extend(inner);
                let body = self.tail(last, finish, goal);
                self.states.truncate(depth);
                Ok(self.wrap(binds, body?, goal))
            }
            _ => {
                let mut binds = Vec::new();
                // Without states, the value's type is the goal.
                let want = if finish.is_empty() { goal } else { None };
                let v = self.expr(t, &mut binds, want)?;
                let end = match finish.len() {
                    0 => v,
                    k => {
                        let states = finish.iter().map(|n| var(n, sp)).collect();
                        self.ctor(k, v, states, sp)
                    }
                };
                Ok(self.wrap(binds, end, goal))
            }
        }
    }
}

fn t_span(stmts: &[Stmt]) -> Span {
    for s in stmts {
        match s {
            Stmt::Expr(e)
            | Stmt::Let { value: e, .. }
            | Stmt::Var { value: e, .. }
            | Stmt::Assign { value: e, .. } => return e.span,
            _ => {}
        }
    }
    Span::default()
}

pub(super) fn if_match(t: &T) -> T {
    let TermKind::If {
        condition,
        then,
        otherwise,
    } = &*t.kind
    else {
        unreachable!()
    };
    let arm = |name: &str, body: T| MatchArm {
        goal: None,
        pattern: Pattern::Ctor {
            name: tauto_surface::bindings::library_name(name),
            args: Vec::new(),
        },
        guard: None,
        body,
    };
    let otherwise = otherwise
        .as_deref()
        .cloned()
        .unwrap_or_else(|| var(&tauto_surface::bindings::library_name("Star"), t.span));
    T::new(
        TermKind::Match {
            binder: None,
            scrutinee: condition.clone(),
            result: None,
            arms: vec![arm("true", (**then).clone()), arm("false", otherwise)],
            binder_unused: None,
        },
        t.span,
    )
}

impl Kernel {
    /// `stmt` with its functions' `&mut` and `var`s read as above, the
    /// families `MutK` they use declared first.
    pub(super) fn mutable_sugar(&mut self, stmt: &Stmt) -> Result<Stmt, (Name, Diagnostic)> {
        match stmt {
            Stmt::Fn(f) if needs(f) => Ok(Stmt::Fn(self.mutable_fn(f)?)),
            Stmt::Mutual { items, span }
                if items.iter().any(|s| matches!(s, Stmt::Fn(f) if needs(f))) =>
            {
                let items = items
                    .iter()
                    .map(|s| match s {
                        Stmt::Fn(f) if needs(f) => Ok(Stmt::Fn(self.mutable_fn(f)?)),
                        s => Ok(s.clone()),
                    })
                    .collect::<Result<_, _>>()?;
                Ok(Stmt::Mutual { items, span: *span })
            }
            s => Ok(s.clone()),
        }
    }

    fn mutable_fn(&mut self, f: &FnDecl) -> Result<FnDecl, (Name, Diagnostic)> {
        let failed = |d| (f.name.clone(), d);
        let mut out_tys = Vec::new();
        // Methods that lend from a source (`borrows(…)`, or a result that
        // carries `&` / `&mut`) are not the Mut'k out-parameter encoding.
        // Erase `&mut` in the body only.
        let item_lend =
            f.lends.is_some() || f.result.as_ref().is_some_and(holds_borrow);
        if item_lend {
            self.item_lends.insert(f.name.clone());
        }
        let mut rw = Rewrite {
            kernel: self,
            states: Vec::new(),
            outs: Vec::new(),
            used: HashSet::new(),
            fresh: 0,
        };
        for ((p, b), t) in f.params.iter().zip(&f.borrows).zip(&f.param_types) {
            if *b == Some(true) && !item_lend {
                let t = t.clone();
                rw.states.push((p.clone(), t.clone()));
                rw.outs.push(p.clone());
                match t {
                    Some(t) => out_tys.push(t),
                    None => {
                        return Err(failed(Diagnostic::new(
                            msg!("kernel-mut-param-type", name = (p).to_string()),
                            Some(f.span),
                        )));
                    }
                }
            }
        }
        let outs = rw.outs.clone();
        let result = f.result.as_ref().map(|r| {
            let r = r.clone();
            match out_tys.len() {
                0 => r,
                k => {
                    let mut args = vec![r];
                    args.extend(out_tys.iter().cloned());
                    app(&family(k).0, args, r_span(f))
                }
            }
        });
        if let Some(why) = lent_then_written(&f.body, false) {
            return Err(failed(why));
        }
        rw.used.insert(0);
        let body = rw
            .tail(&prepare(&f.body), &outs, result.as_ref())
            .map_err(failed)?;
        let mut used: Vec<usize> = rw.used.into_iter().collect();
        if !outs.is_empty() {
            used.push(outs.len());
        }
        used.sort();
        used.dedup();
        for k in used {
            self.declare_mut(k, f.span).map_err(failed)?;
        }
        // When no `&mut` parameter became state, only borrows in the body
        // were erased: keep the written `borrows` so extraction still emits
        // `&mut TautoErasedValue` and Nib still sees exclusive parameters.
        let borrows = if outs.is_empty() {
            f.borrows.clone()
        } else {
            vec![None; f.params.len()]
        };
        Ok(FnDecl {
            borrows,
            param_types: f.param_types.clone(),
            result,
            body,
            ..f.clone()
        })
    }

    /// `Mut'k`, unless declared.
    pub(super) fn declare_mut(&mut self, k: usize, span: Span) -> Result<(), Diagnostic> {
        let (name, ctor) = family(k);
        if self.inds.contains_key(&name) {
            return Ok(());
        }
        let params: Vec<(Name, T)> = std::iter::once("R".to_string())
            .chain((1..=k).map(|i| format!("S{i}")))
            .map(|p| {
                (
                    Name::from(p),
                    var(&tauto_surface::bindings::library_name("Type"), span),
                )
            })
            .collect();
        let fields = std::iter::once((Name::from("value'"), var("R", span)))
            .chain((1..=k).map(|i| (Name::from(format!("s'{i}")), var(&format!("S{i}"), span))))
            .collect();
        let result = app(
            &name,
            params.iter().map(|(p, _)| var(p, span)).collect(),
            span,
        );
        let decl = InductiveDecl {
            vis: Default::default(),
            generates: Default::default(),
            name: name.clone(),
            params,
            sort: var(&tauto_surface::bindings::library_name("Type"), span),
            constructors: vec![Constructor {
                name: ctor,
                implicit: 0,
                params: fields,
                result,
            }],
            span,
        };
        let mut statements = [Stmt::Inductive(decl)];
        self.resolve_statements(&mut statements);
        let Stmt::Inductive(decl) = &statements[0] else {
            unreachable!()
        };
        match self.inductive(decl) {
            super::Verdict::Checked { .. } => {
                self.declared_states.push(k);
                Ok(())
            }
            super::Verdict::Failed(d) => Err(d),
            v => err(
                msg!(
                    "kernel-mut-verdict",
                    name = (name).to_string(),
                    verdict = format!("{v:?}")
                ),
                span,
            ),
        }
    }
}

fn r_span(f: &FnDecl) -> Span {
    f.result.as_ref().map(|r| r.span).unwrap_or(f.span)
}

/// A borrowed argument is read when the callee runs, after the arguments to
/// its right. The rewrite to `Mut'k` reads a `&mut` place then
/// (`all_lending`); a `&` one, which the rewrite passes as the value it
/// borrows, it cannot: the backends do not agree on what such a call sees.
/// The ownership rule refuses a `&` borrow next to a write of the same place
/// (`docs/design/ownership.md`, "Conflicts within one call"), and so does
/// this. `with_mut` also refuses a `&mut` place written by a later argument,
/// for the reading of functions with effects, which reads it before.
pub(super) fn lent_then_written(body: &T, with_mut: bool) -> Option<Diagnostic> {
    let mut overlap = None;
    crate::surface::walk::term(&mut body.clone(), &mut |t| {
        if overlap.is_some() {
            return;
        }
        let TermKind::App { arguments, .. } = &*t.kind else {
            return;
        };
        for (i, a) in arguments.iter().enumerate() {
            // `Lent::lend(&e)`, a borrow as the reading of `&` writes it.
            let a = match &*a.kind {
                TermKind::App { function, arguments: inner }
                    if matches!(&*function.kind, TermKind::Var(f)
                        if tauto_surface::bindings::is_library(f, "Lent::lend"))
                        && inner.len() == 1 =>
                {
                    &inner[0]
                }
                _ => a,
            };
            let TermKind::Borrow { term, mutable, .. } = &*a.kind else {
                continue;
            };
            if *mutable && !with_mut {
                continue;
            }
            let Some(root) = root(term) else {
                continue;
            };
            if arguments[i + 1..].iter().any(|b| writes(b, root)) {
                overlap = Some(Diagnostic::new(
                    msg!("kernel-mut-lent-written", name = root.to_string()),
                    Some(a.span),
                ));
                return;
            }
        }
    });
    overlap
}

/// `x` or `x.f`: the name `x`.
fn root(t: &T) -> Option<&Name> {
    match &*t.kind {
        TermKind::Var(x) => Some(x),
        TermKind::Field { base, .. } => match &*base.kind {
            TermKind::Var(x) => Some(x),
            _ => None,
        },
        _ => None,
    }
}

/// Whether `t` writes the place `x`: lends it `&mut`, or assigns it.
fn writes(t: &T, x: &Name) -> bool {
    let mut found = false;
    crate::surface::walk::term(&mut t.clone(), &mut |s| match &*s.kind {
        TermKind::Borrow {
            mutable: true,
            term,..
        } => {
            found |= root(term) == Some(x);
        }
        TermKind::Block(b) => {
            found |= b
                .iter()
                .any(|s| matches!(s, Stmt::Assign { name, .. } if name == x));
        }
        _ => {}
    });
    found
}
