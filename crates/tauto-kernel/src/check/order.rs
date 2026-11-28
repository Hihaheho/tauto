//! The order the kernel checks a file's declarations in: each one after the
//! declarations it uses, so a helper may be written after its first use.
//!
//! The kernel itself still reads one declaration at a time, each against those
//! before it; this only chooses that sequence. Nothing is moved unless a
//! declaration uses one written further on. Declarations that use each other
//! (a cycle) are not ordered among themselves: they are written together in a
//! `mutual` block, so recursion between declarations is always visible, and
//! the ones in a cycle keep their written order, where the kernel reports it.

use crate::surface::Name;
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use crate::surface::{Handler, Pattern, Stmt, SurfaceTerm, TermKind};

/// `stmts` with every declaration moved just before the first statement that
/// uses it, when it is written after that statement. The order is otherwise
/// the written one, and statements in a cycle of uses keep theirs.
pub(super) fn dependency_order(stmts: &[Stmt]) -> Vec<Stmt> {
    dependency_positions(stmts)
        .into_iter()
        .map(|i| stmts[i].clone())
        .collect()
}

/// The positions in `stmts` of the statements of [`dependency_order`], in
/// that order.
pub(super) fn dependency_positions(stmts: &[Stmt]) -> Vec<usize> {
    let mut owner = Owners::default();
    for (i, s) in stmts.iter().enumerate() {
        for name in defines(s) {
            owner.names.entry(name).or_insert(i);
        }
        if let Some(name) = type_name(s) {
            owner.types.entry(name).or_insert(i);
        }
    }
    let ctors = constructors(stmts);
    let uses: Vec<Vec<usize>> = stmts
        .iter()
        .enumerate()
        .map(|(i, s)| {
            let mut out: Vec<usize> = Vec::new();
            for name in mentions(s, &ctors) {
                if let Some(j) = owner.find(&name)
                    && j != i
                    && !out.contains(&j)
                {
                    out.push(j);
                }
            }
            out
        })
        .collect();
    if uses
        .iter()
        .enumerate()
        .all(|(i, u)| u.iter().all(|&j| j < i))
    {
        return (0..stmts.len()).collect();
    }
    let group = cycles(&uses);
    let count = group.iter().max().map_or(0, |g| g + 1);
    let mut members: Vec<Vec<usize>> = vec![Vec::new(); count];
    let mut group_uses: Vec<Vec<usize>> = vec![Vec::new(); count];
    for (i, u) in uses.iter().enumerate() {
        members[group[i]].push(i);
        for &j in u {
            if group[j] != group[i] && !group_uses[group[i]].contains(&group[j]) {
                group_uses[group[i]].push(group[j]);
            }
        }
    }
    let mut placed = vec![false; count];
    let mut order = Vec::with_capacity(stmts.len());
    for i in 0..stmts.len() {
        place(group[i], &group_uses, &members, &mut placed, &mut order);
    }
    order
}

/// Places the groups `g` uses, then the statements of `g` in written order.
/// Groups use each other in no cycle, so this ends.
fn place(
    g: usize,
    uses: &[Vec<usize>],
    members: &[Vec<usize>],
    placed: &mut [bool],
    order: &mut Vec<usize>,
) {
    if placed[g] {
        return;
    }
    placed[g] = true;
    for &h in &uses[g] {
        place(h, uses, members, placed, order);
    }
    order.extend(&members[g]);
}

/// For each statement, its group: the statements it is in a cycle of uses
/// with share one (Tarjan's strongly connected components). A group of more
/// than one keeps its written order, where the kernel reports the use of one
/// written further on.
fn cycles(uses: &[Vec<usize>]) -> Vec<usize> {
    struct Walk<'a> {
        uses: &'a [Vec<usize>],
        index: Vec<Option<usize>>,
        low: Vec<usize>,
        stack: Vec<usize>,
        on_stack: Vec<bool>,
        group: Vec<usize>,
        next: usize,
        groups: usize,
    }
    fn visit(w: &mut Walk, i: usize) {
        w.index[i] = Some(w.next);
        w.low[i] = w.next;
        w.next += 1;
        w.stack.push(i);
        w.on_stack[i] = true;
        for k in 0..w.uses[i].len() {
            let j = w.uses[i][k];
            match w.index[j] {
                None => {
                    visit(w, j);
                    w.low[i] = w.low[i].min(w.low[j]);
                }
                Some(at) if w.on_stack[j] => w.low[i] = w.low[i].min(at),
                Some(_) => {}
            }
        }
        if Some(w.low[i]) == w.index[i] {
            while let Some(j) = w.stack.pop() {
                w.on_stack[j] = false;
                w.group[j] = w.groups;
                if j == i {
                    break;
                }
            }
            w.groups += 1;
        }
    }
    let n = uses.len();
    let mut w = Walk {
        uses,
        index: vec![None; n],
        low: vec![0; n],
        stack: Vec::new(),
        on_stack: vec![false; n],
        group: vec![0; n],
        next: 0,
        groups: 0,
    };
    for i in 0..n {
        if w.index[i].is_none() {
            visit(&mut w, i);
        }
    }
    w.group
}

#[derive(Default)]
struct Owners {
    names: HashMap<Name, usize>,
    /// Types and classes, whose generated names start with theirs.
    types: HashMap<Name, usize>,
}

impl Owners {
    /// The statement that declares `name`: the declaration of that name, or
    /// of the type whose generated name (`T::rec`, `T::beq`, `C::m`) it is.
    fn find(&self, name: &Name) -> Option<usize> {
        if let Some(&i) = self.names.get(name) {
            return Some(i);
        }
        if let Name::Global(reference) = name {
            return reference
                .owner()
                .or_else(|| reference.origin())
                .and_then(|owner| self.find(&owner.clone().into()));
        }
        let name = name.spelling()?;
        name.char_indices()
            .rev()
            .filter(|&(_, c)| c == '_' || c == ':')
            .find_map(|(at, _)| self.types.get(&Name::from(&name[..at])).copied())
    }
}

fn type_name(s: &Stmt) -> Option<Name> {
    match s {
        Stmt::Inductive(d) => Some(d.name.clone()),
        Stmt::Struct(d) | Stmt::Enum(d) => Some(d.name.clone()),
        Stmt::Class(c) => Some(c.name.clone()),
        _ => None,
    }
}

/// The names a statement declares.
pub(super) fn defines(s: &Stmt) -> Vec<Name> {
    match s {
        Stmt::Theorem(t) | Stmt::Def(t) => vec![t.name.clone()],
        // `f::eq` of `opaque fn f` and of `decreasing_by`.
        Stmt::Fn(f) => std::iter::once(f.name.clone())
            .chain(
                f.generates
                    .iter()
                    .flat_map(|g| g.items.iter().map(|(_, n)| Name::from(n))),
            )
            .collect(),
        Stmt::Let { name, .. } => vec![name.clone()],
        Stmt::Inductive(d) => std::iter::once(d.name.clone())
            .chain(d.constructors.iter().map(|c| c.name.clone()))
            .chain(d.generates.items.iter().map(|(_, n)| Name::from(n)))
            .collect(),
        Stmt::Struct(d) | Stmt::Enum(d) => std::iter::once(d.name.clone())
            .chain(d.constructors.iter().map(|c| c.name.clone()))
            .collect(),
        Stmt::Effect(e) => vec![e.name.clone()],
        Stmt::Class(c) => std::iter::once(c.name.clone())
            .chain(c.methods.iter().map(|m| m.name.clone()))
            .collect(),
        Stmt::Extern { fns, .. } => fns.iter().map(|f| f.name.clone()).collect(),
        Stmt::Mutual { items, .. } => items.iter().flat_map(defines).collect(),
        _ => Vec::new(),
    }
}

/// Every name the statement's terms mention that they do not bind: a name a
/// parameter, a λ, a `∀`, an `∃`, a pattern, a `let` or a step arm binds is a
/// variable there, not a use of a declaration written under that name
/// elsewhere (a local `t` of one file is not the theorem `t` of another).
/// A name that is a constructor of a declaration in `stmts` binds nothing in a
/// pattern: it is that constructor.
fn mentions(s: &Stmt, ctors: &HashSet<Name>) -> Vec<Name> {
    let mut out = Vec::new();
    let mut s = s.clone();
    scan_stmt(&mut s, &mut Vec::new(), ctors, &mut out);
    out
}

fn constructors(stmts: &[Stmt]) -> HashSet<Name> {
    fn go(s: &Stmt, out: &mut HashSet<Name>) {
        match s {
            Stmt::Inductive(d) => out.extend(d.constructors.iter().map(|c| c.name.clone())),
            Stmt::Struct(d) | Stmt::Enum(d) => {
                out.extend(d.constructors.iter().map(|c| c.name.clone()))
            }
            Stmt::Mutual { items, .. } | Stmt::Module { items, .. } => {
                items.iter().for_each(|i| go(i, out))
            }
            _ => {}
        }
    }
    let mut out = HashSet::new();
    stmts.iter().for_each(|s| go(s, &mut out));
    out
}

fn pattern_binders(p: &Pattern, ctors: &HashSet<Name>, out: &mut Vec<Name>) {
    match p {
        Pattern::Bind { name: n, .. } if !ctors.contains(n) => out.push(n.clone()),
        Pattern::Typed { name, .. } => out.push(name.clone()),
        Pattern::Ctor { args, .. } => args.iter().for_each(|a| pattern_binders(a, ctors, out)),
        Pattern::Record { fields, .. } => fields
            .iter()
            .for_each(|(_, f)| pattern_binders(f, ctors, out)),
        Pattern::Bind { .. }
        | Pattern::Wild
        | Pattern::Int(_)
        | Pattern::Bool(_)
        | Pattern::Text(_)
        | Pattern::Other(_) => {}
    }
}

fn scan_stmt(s: &mut Stmt, bound: &mut Vec<Name>, ctors: &HashSet<Name>, out: &mut Vec<Name>) {
    let depth = bound.len();
    match s {
        Stmt::Instance(i) => {
            out.push(i.class.clone());
            crate::surface::walk::roots(s, &mut |t| scan(t, bound, ctors, out));
        }
        Stmt::Fn(f) => {
            bound.extend(f.generics.iter().cloned());
            bound.extend(f.params.iter().cloned());
            crate::surface::walk::roots(s, &mut |t| scan(t, bound, ctors, out));
        }
        Stmt::Theorem(d) | Stmt::Def(d) => {
            bound.extend(d.params.iter().map(|(n, _)| n.clone()));
            crate::surface::walk::roots(s, &mut |t| scan(t, bound, ctors, out));
        }
        Stmt::Mutual { items, .. } | Stmt::Module { items, .. } => {
            for i in items {
                scan_stmt(i, bound, ctors, out);
            }
        }
        _ => crate::surface::walk::roots(s, &mut |t| scan(t, bound, ctors, out)),
    }
    bound.truncate(depth);
}

fn scan(t: &mut SurfaceTerm, bound: &mut Vec<Name>, ctors: &HashSet<Name>, out: &mut Vec<Name>) {
    let depth = bound.len();
    match &mut *Arc::make_mut(&mut t.kind) {
        TermKind::Var(n) => {
            if !bound.contains(n) {
                out.push(n.clone());
            }
        }
        TermKind::Record { name, .. } => out.push(name.clone()),
        TermKind::Perform { effect, .. } => out.push(effect.clone()),
        TermKind::Pi { params, result, .. } => {
            for (n, d) in params.iter_mut() {
                scan(d, bound, ctors, out);
                bound.extend(n.clone());
            }
            scan(result, bound, ctors, out);
        }
        TermKind::Exists {
            binder,
            domain,
            body,
            ..
        } => {
            scan(domain, bound, ctors, out);
            bound.push(binder.clone());
            scan(body, bound, ctors, out);
        }
        TermKind::Lam {
            params,
            body,
            types,
            ..
        } => {
            for ty in types.iter_mut().flatten() {
                scan(ty, bound, ctors, out);
            }
            bound.extend(params.iter().cloned());
            scan(body, bound, ctors, out);
        }
        TermKind::Match {
            scrutinee,
            result,
            binder,
            arms,
            ..
        } => {
            scan(scrutinee, bound, ctors, out);
            if let Some(r) = result {
                scan(r, bound, ctors, out);
            }
            for a in arms {
                let arm_depth = bound.len();
                pattern_binders(&a.pattern, ctors, bound);
                bound.extend(binder.iter().cloned());
                if let Some(g) = &mut a.guard {
                    scan(g, bound, ctors, out);
                }
                if let Some(g) = &mut a.goal {
                    scan(g, bound, ctors, out);
                }
                scan(&mut a.body, bound, ctors, out);
                bound.truncate(arm_depth);
            }
        }
        TermKind::Step(step) => {
            scan(&mut step.arg, bound, ctors, out);
            if let Some(b) = &mut step.before {
                scan(b, bound, ctors, out);
            }
            for a in &mut step.arms {
                let arm_depth = bound.len();
                for (n, ty) in &mut a.binders {
                    scan(ty, bound, ctors, out);
                    bound.push(n.clone());
                }
                scan(&mut a.goal, bound, ctors, out);
                scan(&mut a.body, bound, ctors, out);
                bound.truncate(arm_depth);
            }
        }
        TermKind::Block(stmts) | TermKind::Quote { body: stmts, .. } => {
            for s in stmts.iter_mut() {
                scan_stmt(s, bound, ctors, out);
                match s {
                    Stmt::Let { name, .. } | Stmt::Var { name, .. } => bound.push(name.clone()),
                    Stmt::Fn(f) => bound.push(f.name.clone()),
                    _ => {}
                }
            }
        }
        TermKind::Handle { body, handlers } => {
            scan(body, bound, ctors, out);
            for h in handlers {
                let arm_depth = bound.len();
                match h {
                    Handler::Return { pattern, body } => {
                        pattern_binders(pattern, ctors, bound);
                        scan(body, bound, ctors, out);
                    }
                    Handler::Operation {
                        instance,
                        patterns,
                        cont,
                        guard,
                        body,
                        ..
                    } => {
                        bound.extend(instance.forall.iter().cloned());
                        for p in patterns.iter() {
                            pattern_binders(p, ctors, bound);
                        }
                        bound.extend(cont.iter().cloned());
                        if let Some(g) = guard {
                            scan(g, bound, ctors, out);
                        }
                        scan(body, bound, ctors, out);
                    }
                }
                bound.truncate(arm_depth);
            }
        }
        _ => crate::surface::walk::children(t, &mut |c| scan(c, bound, ctors, out)),
    }
    bound.truncate(depth);
}

/// The statements of `prefix` that checking `decl` after them can depend on:
/// those `decl` uses, and those they use in turn; every statement that can
/// matter to a later one other than through a name it declares, and what it
/// uses.
///
/// A declaration of names (a function, theorem, definition, type, effect,
/// external function or class, or a `mutual` block of them) changes what a
/// later statement checks to only where that statement names it, directly or
/// through what it names; the kernel does not search the declarations it has.
/// Anything else is kept whether `decl` names it or not: an instance is found
/// by its class, not by its name, and a statement of another kind (an
/// attributed one, a top-level `let` or expression) is not known to matter
/// only by name. A statement that uses a name of `decl` comes after it in the
/// order the kernel checks in, so it is left out as [`used_later`] leaves it.
pub(super) fn needed(decl: &Stmt, prefix: &[Stmt]) -> Vec<Stmt> {
    needed_positions(decl, prefix)
        .into_iter()
        .map(|i| prefix[i].clone())
        .collect()
}

/// Whether one of `users` may use one of `decls`: mentions a name one of them declares (or a
/// name generated from it), or `decls` hold a statement found otherwise than by its name (an
/// instance) or a function an operator stands for. `context` holds the constructors.
pub(super) fn may_use(users: &[&Stmt], decls: &[&Stmt], context: &[Stmt]) -> bool {
    let mut owner = Owners::default();
    for (i, s) in decls.iter().enumerate() {
        if !by_name(s) {
            return true;
        }
        for name in defines(s) {
            let shown = name.to_string();
            if super::sugar::Sugar::OPERATORS
                .iter()
                .any(|(_, f, _)| *f == shown)
            {
                return true;
            }
            owner.names.entry(name).or_insert(i);
        }
        if let Some(name) = type_name(s) {
            owner.types.entry(name).or_insert(i);
        }
    }
    if decls.is_empty() {
        return false;
    }
    let mut all: Vec<Stmt> = context.to_vec();
    all.extend(users.iter().map(|s| (*s).clone()));
    let ctors = constructors(&all);
    users
        .iter()
        .any(|u| mentions(u, &ctors).iter().any(|n| owner.find(n).is_some()))
}

fn by_name(s: &Stmt) -> bool {
    match s {
        Stmt::Fn(_)
        | Stmt::Theorem(_)
        | Stmt::Def(_)
        | Stmt::Inductive(_)
        | Stmt::Struct(_)
        | Stmt::Enum(_)
        | Stmt::Effect(_)
        | Stmt::Extern { .. }
        | Stmt::Class(_) => true,
        Stmt::Mutual { items, .. } => items.iter().all(by_name),
        _ => false,
    }
}

pub(super) fn needed_positions(decl: &Stmt, prefix: &[Stmt]) -> Vec<usize> {
    let mut needs = Needs::new(prefix, std::slice::from_ref(decl));
    let own: HashSet<Name> = defines(decl).into_iter().collect();
    let mut taken = needs.always(prefix, &own);
    let mentioned = needs.mentions(decl);
    taken.extend(needs.take(prefix, mentioned, &own));
    taken.sort_unstable();
    taken
}

/// What a check against a part of `prefix` needs of it, found a little at a time: the statements
/// found otherwise than by name ([`Needs::always`]), then the declarations of the names a check
/// mentions and of those they mention in turn ([`Needs::take`]). Each statement is given once;
/// what has been given holds every declaration it uses. [`needed_positions`] is one
/// declaration's needs taken at once; an elaboration of terms a macro writes one after another
/// takes them as each term comes ([`super::Elaborator`]).
/// The statements are always those of the `prefix` it was made with.
pub(super) struct Needs {
    owner: Owners,
    operators: HashMap<&'static str, usize>,
    ctors: HashSet<Name>,
    taken: Vec<bool>,
}

impl Needs {
    /// `extra` are statements after `prefix` whose constructors bind nothing in a pattern.
    pub(super) fn new(prefix: &[Stmt], extra: &[Stmt]) -> Self {
        let mut owner = Owners::default();
        for (i, s) in prefix.iter().enumerate() {
            for name in defines(s) {
                owner.names.entry(name).or_insert(i);
            }
            if let Some(name) = type_name(s) {
                owner.types.entry(name).or_insert(i);
            }
        }
        // An operator is a use of the function it is sugar for (`<=` of
        // `Nat::le`), which the kernel finds by that name and not by the
        // operator's.
        let mut operators: HashMap<&'static str, usize> = HashMap::new();
        for (i, s) in prefix.iter().enumerate() {
            for name in defines(s) {
                let shown = name.to_string();
                if let Some((o, _, _)) = super::sugar::Sugar::OPERATORS
                    .iter()
                    .find(|(_, f, _)| *f == shown)
                {
                    operators.entry(o).or_insert(i);
                }
            }
        }
        let mut ctors = constructors(prefix);
        ctors.extend(constructors(extra));
        Needs {
            owner,
            operators,
            ctors,
            taken: vec![false; prefix.len()],
        }
    }

    fn owner_of(&self, name: &Name) -> Option<usize> {
        self.owner.find(name).or_else(|| {
            super::sugar::Sugar::OPERATORS
                .iter()
                .find(|(o, _, _)| tauto_surface::bindings::is_library(name, o))
                .and_then(|(o, _, _)| self.operators.get(o).copied())
        })
    }

    /// The statements that are not found by name, with what they use: an instance is found by
    /// its class, and a statement of another kind is not known to matter only by name.
    pub(super) fn always(&mut self, prefix: &[Stmt], own: &HashSet<Name>) -> Vec<usize> {
        let mut pending = Vec::new();
        let mut out = Vec::new();
        for (i, s) in prefix.iter().enumerate() {
            if !by_name(s) && !self.taken[i] {
                self.taken[i] = true;
                out.push(i);
                pending.extend(mentions(s, &self.ctors));
            }
        }
        out.extend(self.take(prefix, pending, own));
        out
    }

    /// The positions not given before of the declarations of `names` and of those they use in
    /// turn, leaving out a declaration that uses one of `own`.
    pub(super) fn take(
        &mut self,
        prefix: &[Stmt],
        mut pending: Vec<Name>,
        own: &HashSet<Name>,
    ) -> Vec<usize> {
        let mut out = Vec::new();
        while let Some(name) = pending.pop() {
            let Some(j) = self.owner_of(&name) else {
                continue;
            };
            if self.taken[j] {
                continue;
            }
            let uses = mentions(&prefix[j], &self.ctors);
            if uses.iter().any(|n| own.contains(n)) {
                continue;
            }
            self.taken[j] = true;
            out.push(j);
            pending.extend(uses);
        }
        out
    }

    /// The names `s` mentions that it does not bind.
    pub(super) fn mentions(&self, s: &Stmt) -> Vec<Name> {
        mentions(s, &self.ctors)
    }

    /// The names `t` mentions that it does not bind, `bound` being the names bound around it.
    pub(super) fn term_mentions(&self, t: &SurfaceTerm, bound: &[Name]) -> Vec<Name> {
        let mut out = Vec::new();
        let mut t = t.clone();
        scan(&mut t, &mut bound.to_vec(), &self.ctors, &mut out);
        out
    }
}

/// The declarations of `later` (written after `decl`) that `decl` uses, with
/// the ones they use in turn, in written order: what the whole file's check
/// (`dependency_order`) declares ahead of `decl`. A declaration that uses
/// `decl` is in a cycle with it and stays after it, as there.
pub(super) fn used_later(decl: &Stmt, later: &[Stmt]) -> Vec<Stmt> {
    let mut owner = Owners::default();
    for (i, s) in later.iter().enumerate() {
        for name in defines(s) {
            owner.names.entry(name).or_insert(i);
        }
        if let Some(name) = type_name(s) {
            owner.types.entry(name).or_insert(i);
        }
    }
    let mut all = later.to_vec();
    all.push(decl.clone());
    let ctors = constructors(&all);
    let own: HashSet<Name> = defines(decl).into_iter().collect();
    let mut taken = vec![false; later.len()];
    let mut pending = mentions(decl, &ctors);
    while let Some(name) = pending.pop() {
        let Some(j) = owner.find(&name) else {
            continue;
        };
        if taken[j] {
            continue;
        }
        let uses = mentions(&later[j], &ctors);
        if uses.iter().any(|n| own.contains(n)) {
            continue;
        }
        taken[j] = true;
        pending.extend(uses);
    }
    later
        .iter()
        .zip(taken)
        .filter_map(|(s, t)| t.then(|| s.clone()))
        .collect()
}

#[cfg(test)]
mod needed_tests {
    use super::*;

    const PROGRAM: &str = "class Size(A: Type) { fn size(a: A): Nat }\n\
        fn one(): Nat { 1 }\n\
        instance Size(Bool) { fn size(a: Bool): Nat { one() } }\n\
        fn two(): Nat { 2 }\n\
        fn three(): Nat { two() + 1 }\n\
        fn unrelated(): Nat { 7 }\n\
        theorem unrelated_is(): unrelated() = 7 { Refl }\n\
        fn uses(): Nat { three() }\n";

    fn split() -> (Vec<Stmt>, Stmt) {
        let mut stmts = super::super::parse_program(PROGRAM).unwrap().stmts;
        let decl = stmts.pop().unwrap();
        (stmts, decl)
    }

    fn names(stmts: &[Stmt]) -> Vec<String> {
        stmts
            .iter()
            .flat_map(defines)
            .map(|n| n.to_string())
            .collect()
    }

    /// What the declaration names is kept with what that names in turn, and
    /// the instance is kept though nothing names it, with what it uses; a
    /// declaration nothing kept names is left out.
    #[test]
    fn needed_keeps_what_is_named_and_every_instance() {
        tauto_parse::install();
        let (prefix, decl) = split();
        let kept = names(&needed(&decl, &prefix));
        for name in ["three", "two", "Size", "one"] {
            assert!(kept.iter().any(|k| k.ends_with(name)), "{name} in {kept:?}");
        }
        assert!(
            prefix.iter().any(|s| matches!(s, Stmt::Instance(_)))
                && needed(&decl, &prefix)
                    .iter()
                    .any(|s| matches!(s, Stmt::Instance(_)))
        );
        for name in ["unrelated", "unrelated_is"] {
            assert!(
                !kept.iter().any(|k| k.ends_with(name)),
                "{name} in {kept:?}"
            );
        }
    }

    /// The declaration checks the same after what is needed as after the
    /// whole prefix.
    #[test]
    fn needed_checks_as_the_whole_prefix() {
        tauto_parse::install();
        tauto_messages::install();
        let (prefix, decl) = split();
        let whole = super::super::check_in(&prefix, &decl).unwrap();
        let some = super::super::declare_prefix(&needed(&decl, &prefix))
            .map(|mut k| {
                k.declare(
                    &crate::surface::Program {
                        stmts: vec![decl.clone()],
                        errors: Vec::new(),
                    },
                    false,
                )
            })
            .unwrap();
        assert_eq!(
            whole.iter().map(|e| &e.verdict).collect::<Vec<_>>(),
            some.iter().map(|e| &e.verdict).collect::<Vec<_>>()
        );
        assert!(whole.iter().all(|e| !e.failed()), "{whole:?}");
    }
}
