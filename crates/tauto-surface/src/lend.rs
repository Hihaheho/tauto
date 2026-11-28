//! How the kernel reads the shared borrow `&A` of a type variable that may be
//! affine or linear: as a type of its own, given with the `lend` that makes
//! it, so that the term the kernel proves things of is the term that runs.
//!
//! At run time, `&A` of a type with `struct &T` is the lent value, made by
//! that type's `Lend::lend`. Reading `&A` as `A` would let a proof see the
//! owner where the program sees the lent value. So, in the declarations
//! the kernel reads:
//!
//! - a generic `A` (not `Copy` or `Shared`) whose `&A` is written, or that a
//!   class needing it is asked of, takes a generic `A@lent` and the constraint
//!   `Lent(A, A@lent)` after it; its `&A` is `A@lent`;
//! - a class whose parameter `K` may be affine or linear and whose methods take
//!   `&K` takes a parameter `K@lent` after it, and a method `lend@K` that every
//!   instance defines as `Lent::lend` of its head, for the laws to lend with;
//! - a borrow `&e` of a value is `Lent::lend(&e)`, which the kernel reads as `e`
//!   for a type with no `struct &T` (`check/implicit.rs`);
//! - each `instance Lend(T)` of a type with `struct &T` is also an instance
//!   `Lent(T, &T)` with the same `lend`.
//!
//! Only arguments are added: the kernel gets no new rule. A copyable type
//! variable (`Copy`, `Shared`) has no `struct &T`, so its `&A` stays
//! `A`. Callers fill the added arguments by resolution, as any `where`.

use crate::surface::{Constraint, Name, Stmt, SurfaceTerm, TermKind, walk};
use std::collections::{HashMap, HashSet};
use std::sync::Arc;
use crate::surface::print::print_term;
use crate::surface::{ClassDecl, FnDecl, InferCondition, InstanceDecl, TheoremDecl};

/// The suffix of the generic that stands for `&A`.
const LENT: &str = "@lent";

fn lent_name(n: &Name) -> Name {
    Name::from(format!("{}{LENT}", n.as_str()).as_str())
}

/// Whether a lending class asked of `g` in `wheres` gives its `Lent`: the
/// kernel makes `Lent(g, g@lent)` from that record's `lend@K`, so `g` has one
/// lend, not a second record of its own.
fn lent_by_class(wheres: &[Constraint], g: &Name, lending: &Lending) -> bool {
    wheres
        .iter()
        .any(|c| lending.class(&c.class).is_some() && matches!(&*c.ty.kind, TermKind::Var(n) if n == g))
}

fn lent_class() -> Name {
    crate::bindings::library_name("Lent")
}

fn lend_method() -> Name {
    crate::bindings::library_name("Lent::lend")
}

fn short(n: &str) -> &str {
    n.rsplit("::").next().unwrap_or(n)
}

/// Whether a generic of this bound can be copied, so that its type has no
/// `struct &T`.
fn copyable(bound: Option<&str>) -> bool {
    bound.is_some_and(|b| {
        b.split('+').any(|one| {
            matches!(short(one.trim()).to_ascii_lowercase().as_str(), "copy" | "shared")
        })
    })
}

/// Whether a generic's type says it is a type (`Type` or a kind), not a value.
fn is_kind(t: Option<&SurfaceTerm>) -> bool {
    match t.map(|t| &*t.kind) {
        None => true,
        Some(TermKind::Var(n)) => matches!(
            short(n.as_str()),
            "Type" | "Shared" | "Affine" | "Linear" | "Copy"
        ),
        _ => false,
    }
}

fn is_var(t: &SurfaceTerm, n: &Name) -> bool {
    matches!(&*t.kind, TermKind::Var(m) if m.as_str() == n.as_str())
}

/// `&n` written as a type: a shared borrow of `n`, not `&orig` or `&rc`.
fn borrow_of<'a>(t: &'a SurfaceTerm) -> Option<&'a SurfaceTerm> {
    match &*t.kind {
        TermKind::Borrow {
            mutable: false,
            orig: false,
            rc: false,
            term,
        } => Some(term),
        _ => None,
    }
}

fn mentions_borrow_of(t: &SurfaceTerm, n: &Name) -> bool {
    let mut found = false;
    walk::visit(t, &mut |t| {
        if borrow_of(t).is_some_and(|b| is_var(b, n)) {
            found = true;
        }
        !found
    });
    found
}

/// The classes whose parameter takes a lent type, by name: the class's
/// parameter, and for each method the positions of its parameters of type `&K`.
#[derive(Default, Clone)]
pub struct Lending {
    /// The `struct &T` of each `T` that has one, by the owner's name.
    pub types: HashMap<String, Name>,
    classes: HashMap<String, LendingClass>,
    /// The data types that take the lent types of some arguments ([`DataLent`]).
    pub data: DataLent,
    /// The names of the types the files declare, which a borrow written in a
    /// type (`&List(A)`) has at its head.
    type_names: HashSet<String>,
    /// The functions known to lend nothing (by bare name): no `&` written, no
    /// lending class asked of, no data type taking a lent type named, and no
    /// call of a function that is not one of them. They take no lent types.
    plain: HashSet<String>,
}

#[derive(Clone)]
struct LendingClass {
    name: Name,
    param: Name,
    /// For each method by its bare name, which parameters are `&K`.
    methods: HashMap<String, Vec<bool>>,
}

impl Lending {
    pub fn new<'a>(files: impl Iterator<Item = &'a Vec<Stmt>> + Clone, types: HashMap<String, Name>) -> Self {
        let mut lending = Lending {
            types,
            ..Default::default()
        };
        for stmts in files.clone() {
            lending.collect_types(stmts);
        }
        for stmts in files {
            lending.collect_classes(stmts);
        }
        lending
    }

    /// Finds the functions that lend nothing ([`Lending::plain`]), once the data
    /// types are known: a fixpoint, each function lending when one it names does.
    pub fn find_plain<'a>(&mut self, files: impl Iterator<Item = &'a Vec<Stmt>>) {
        let mut fns: Vec<&FnDecl> = Vec::new();
        fn collect<'a>(stmts: &'a [Stmt], out: &mut Vec<&'a FnDecl>) {
            for s in stmts {
                match s {
                    Stmt::Fn(f) => out.push(f),
                    Stmt::Mutual { items, .. } | Stmt::Module { items, .. } => collect(items, out),
                    _ => {}
                }
            }
        }
        for stmts in files {
            collect(stmts, &mut fns);
        }
        let mut names_of: Vec<(String, HashSet<String>, bool)> = Vec::new();
        for f in &fns {
            let mut named = HashSet::new();
            let mut bound: HashSet<String> = f.params.iter().map(|p| p.as_str().to_string()).collect();
            walk::visit(&f.body, &mut |t| {
                if let TermKind::Lam { params, .. } = &*t.kind {
                    bound.extend(params.iter().map(|p| p.as_str().to_string()));
                }
                true
            });
            let mut lends = f.borrows.iter().any(|b| *b == Some(false))
                || f.where_.iter().any(|c| self.class(&c.class).is_some());
            let mut look = |t: &SurfaceTerm| {
                walk::visit(t, &mut |t| {
                    if borrow_of(t).is_some() {
                        lends = true;
                    }
                    if let TermKind::Var(n) = &*t.kind {
                        if self.method(n).is_some() || data_key(&self.data, n.as_str()).is_some() {
                            lends = true;
                        }
                        // A parameter (`next`, `step`) is not the function of its name.
                        if !matches!(n, Name::Local(_)) && !bound.contains(n.as_str()) {
                            named.insert(short(n.as_str()).to_string());
                        }
                    }
                    true
                });
            };
            for t in f.param_types.iter().flatten().chain(f.result.iter()) {
                look(t);
            }
            look(&f.body);
            for c in &f.where_ {
                look(&c.ty);
            }
            names_of.push((short(f.name.as_str()).to_string(), named, lends));
        }
        let mut lending: HashSet<String> =
            names_of.iter().filter(|(_, _, l)| *l).map(|(n, _, _)| n.clone()).collect();
        loop {
            let before = lending.len();
            for (n, named, _) in &names_of {
                if !lending.contains(n) && named.iter().any(|m| lending.contains(m)) {
                    lending.insert(n.clone());
                }
            }
            if lending.len() == before {
                break;
            }
        }
        self.plain = names_of
            .into_iter()
            .map(|(n, _, _)| n)
            .filter(|n| !lending.contains(n))
            .collect();
    }

    fn collect_types(&mut self, stmts: &[Stmt]) {
        for s in stmts {
            match s {
                Stmt::Inductive(d) => {
                    self.type_names.insert(d.name.as_str().to_string());
                }
                Stmt::Struct(d) | Stmt::Enum(d) => {
                    self.type_names.insert(d.name.as_str().to_string());
                }
                Stmt::Mutual { items, .. } | Stmt::Module { items, .. } => self.collect_types(items),
                _ => {}
            }
        }
    }

    /// Adds the lending classes of `stmts`, declarations read elsewhere (the
    /// kernel prelude's), without taking anything else of them.
    pub fn add_classes(&mut self, stmts: &[Stmt]) {
        self.collect_classes(stmts);
    }

    fn collect_classes(&mut self, stmts: &[Stmt]) {
        for s in stmts {
            match s {
                Stmt::Class(c) => {
                    if let Some(class) = lending_class(c) {
                        self.classes.insert(c.name.as_str().to_string(), class);
                    }
                }
                Stmt::Mutual { items, .. } | Stmt::Module { items, .. } => self.collect_classes(items),
                _ => {}
            }
        }
    }

    fn class(&self, n: &Name) -> Option<&LendingClass> {
        self.classes.get(n.as_str())
    }

    /// The class and method a call's head names, when the class lends.
    fn method(&self, n: &Name) -> Option<(&LendingClass, &Vec<bool>)> {
        let (class, method) = n.as_str().rsplit_once("::")?;
        let c = self.classes.get(class)?;
        Some((c, c.methods.get(method)?))
    }

    /// The type that stands for `&t`, where it can be told from how `t` is
    /// written: the generic's lent type, the `struct &T`, or `t` itself.
    fn lent_of(&self, t: &SurfaceTerm, lent_generics: &HashSet<String>) -> SurfaceTerm {
        match &*t.kind {
            TermKind::Var(n) if lent_generics.contains(n.as_str()) => {
                SurfaceTerm::var(&lent_name(n), t.span)
            }
            TermKind::Var(n) => match self.types.get(n.as_str()) {
                Some(l) => SurfaceTerm::var(l, t.span),
                None => t.clone(),
            },
            TermKind::App {
                function,
                arguments,
            } => match &*function.kind {
                TermKind::Var(n) => match self.types.get(n.as_str()) {
                    Some(l) => SurfaceTerm::app(l, arguments.clone(), t.span),
                    None => t.clone(),
                },
                _ => t.clone(),
            },
            _ => t.clone(),
        }
    }

    /// Whether `&t` written in a term is a type: a generic, or a type of the
    /// files or the prelude at its head.
    fn names_type(&self, t: &SurfaceTerm, generics: &HashSet<String>) -> bool {
        let head = match &*t.kind {
            TermKind::App { function, .. } => function,
            _ => t,
        };
        match &*head.kind {
            TermKind::Var(n) => {
                let s = n.as_str();
                generics.contains(s)
                    || self.type_names.contains(s)
                    || matches!(
                        short(s),
                        "Nat" | "Bool" | "List" | "Option" | "Pair" | "Ordering" | "Result" | "Unit"
                            | "Text" | "Type" | "Prop"
                    )
                    || crate::surface::qualify::BUILTIN_TYPES.contains(&short(s))
            }
            TermKind::Pi { .. } | TermKind::FnKind { .. } => true,
            _ => false,
        }
    }
}

fn lending_class(c: &ClassDecl) -> Option<LendingClass> {
    let (param, ty) = c.parameters.first()?;
    if copyable(c.bound.as_deref()) || copyable(Some(&describe_kind(ty))) {
        return None;
    }
    let mut methods = HashMap::new();
    let mut any = false;
    for m in &c.methods {
        let positions: Vec<bool> = m
            .borrows
            .iter()
            .zip(&m.param_types)
            .map(|(b, t)| *b == Some(false) && t.as_ref().is_some_and(|t| is_var(t, param)))
            .collect();
        let written = m
            .param_types
            .iter()
            .flatten()
            .chain(m.result.iter())
            .any(|t| mentions_borrow_of(t, param));
        any |= written || positions.iter().any(|p| *p);
        methods.insert(short(m.name.as_str()).to_string(), positions);
    }
    any.then(|| LendingClass {
        name: c.name.clone(),
        param: param.clone(),
        methods,
    })
}

fn describe_kind(t: &SurfaceTerm) -> String {
    match &*t.kind {
        TermKind::Var(n) => n.as_str().to_string(),
        _ => String::new(),
    }
}

/// Rewrites `stmts` (one kernel file) as the module documentation says.
pub fn read_lent_generics(stmts: &mut Vec<Stmt>, lending: &Lending) {
    for s in stmts.iter_mut() {
        stmt(s, lending);
        data_args_stmt(s, &lending.data, &lending.types);
    }
}

fn stmt(s: &mut Stmt, lending: &Lending) {
    match s {
        Stmt::Mutual { items, .. } | Stmt::Module { items, .. } => {
            items.iter_mut().for_each(|s| stmt(s, lending))
        }
        Stmt::Fn(f) => function(f, lending, &HashSet::new()),
        Stmt::Theorem(t) | Stmt::Def(t) => theorem(t, lending, &HashSet::new()),
        Stmt::Class(c) => class(c, lending),
        Stmt::Instance(i) => instance(i, lending),
        other => {
            let generics = HashSet::new();
            walk::roots(other, &mut |t| borrows_in_term(t, lending, &generics, &HashSet::new()));
        }
    }
}

/// Which of `generics` take a lent type: those that are types that may be
/// affine or linear, whose `&` is written in `terms` or that a lending class
/// in `wheres` is asked of.
fn lent_generics<'a>(
    generics: impl Iterator<Item = (&'a Name, Option<&'a SurfaceTerm>, Option<&'a str>)>,
    terms: &[&SurfaceTerm],
    borrowed_params: &[&SurfaceTerm],
    wheres: &[Constraint],
    lending: &Lending,
) -> Vec<Name> {
    generics
        .filter(|(_, ty, bound)| {
            // Every one, not only those whose `&` is written: a call in the body may
            // lend a value of the generic (`List::any(p, l)` lends the elements of
            // `l`), and the lent type it lends to must be the caller's.
            is_kind(*ty) && !copyable(*bound) && !ty.is_some_and(|t| copyable(Some(&describe_kind(t))))
        })
        .map(|(n, _, _)| n.clone())
        .collect()
}

fn function(f: &mut FnDecl, lending: &Lending, outer: &HashSet<String>) {
    let mut terms: Vec<&SurfaceTerm> = f.param_types.iter().flatten().collect();
    terms.extend(f.result.iter());
    terms.push(&f.body);
    let borrowed: Vec<&SurfaceTerm> = f
        .borrows
        .iter()
        .zip(&f.param_types)
        .filter(|(b, _)| **b == Some(false))
        .filter_map(|(_, t)| t.as_ref())
        .collect();
    let lent = lent_generics(
        // A row variable (`!e`) is not a type.
        f.generics.iter().enumerate().filter(|(i, _)| !f.rows.get(*i).copied().unwrap_or(false)).map(|(i, n)| {
            (
                n,
                f.generic_types.get(i),
                f.bounds.get(i).and_then(|b| b.as_deref()),
            )
        }),
        &terms,
        &borrowed,
        &f.where_,
        lending,
    );
    // A function that lends nothing takes no lent types.
    let lent = if outer.is_empty() && lending.plain.contains(short(f.name.as_str())) {
        Vec::new()
    } else {
        lent
    };
    let mut lent_set: HashSet<String> = outer.clone();
    lent_set.extend(lent.iter().map(|n| n.as_str().to_string()));
    for g in lent.iter().rev() {
        let i = f.generics.iter().position(|n| n == g).expect("a generic");
        let at = i + 1;
        f.generics.insert(at, lent_name(g));
        if i < f.generic_types.len() {
            let ty = f.generic_types[i].clone();
            f.generic_types.insert(at, ty);
        }
        if i < f.rows.len() {
            f.rows.insert(at, false);
        }
        if i < f.bounds.len() {
            let b = f.bounds[i].clone();
            f.bounds.insert(at, b);
        }
        if i < f.bound_spans.len() {
            let sp = f.bound_spans[i];
            f.bound_spans.insert(at, sp);
        }
        if i < f.unused_generics.len() {
            f.unused_generics.insert(at, None);
        }
    }
    for c in &mut f.where_ {
        if lending.class(&c.class).is_some() {
            let l = lending.lent_of(&c.ty, &lent_set);
            c.arguments.push(l);
        }
    }
    let given: Vec<Name> = lent.iter().filter(|g| lent_by_class(&f.where_, g, lending)).cloned().collect();
    for g in lent.iter().filter(|g| !given.contains(g)) {
        f.where_.push(Constraint {
            arguments: vec![SurfaceTerm::var(&lent_name(g), f.span)],
            class: lent_class(),
            ty: SurfaceTerm::var(g, f.span),
            span: f.span,
        });
    }
    for (b, t) in f.borrows.iter().zip(f.param_types.iter_mut()) {
        if let (Some(false), Some(t)) = (b, t) {
            if let TermKind::Var(n) = &*t.kind
                && lent_set.contains(n.as_str())
            {
                *t = SurfaceTerm::var(&lent_name(n), t.span);
            }
        }
    }
    let mut generics: HashSet<String> = f.generics.iter().map(|n| n.as_str().to_string()).collect();
    generics.extend(outer.iter().cloned());
    generics.extend(outer.iter().map(|n| format!("{n}{LENT}")));
    for t in f.param_types.iter_mut().flatten().chain(f.result.iter_mut()) {
        types_in(t, &lent_set);
        borrows_in_term(t, lending, &generics, &lent_set);
    }
    for c in &mut f.where_ {
        types_in(&mut c.ty, &lent_set);
        for a in &mut c.arguments {
            types_in(a, &lent_set);
        }
    }
    types_in(&mut f.body, &lent_set);
    borrows_in_term(&mut f.body, lending, &generics, &lent_set);
}

/// `&G` of a lent generic `G`, written as a type, is `G@lent`.
fn types_in(t: &mut SurfaceTerm, lent: &HashSet<String>) {
    if lent.is_empty() {
        return;
    }
    walk::term(t, &mut |t| {
        if let Some(b) = borrow_of(t)
            && let TermKind::Var(n) = &*b.kind
            && lent.contains(n.as_str())
        {
            *t = SurfaceTerm::var(&lent_name(n), t.span);
        }
    });
}

/// A borrow `&e` of a value is `Lent::lend(&e)`; a borrow of a type stays,
/// and the kernel reads it as the type. A call of a method of a lending class
/// takes `&K` arguments written without `&` as they are.
fn borrows_in_term(
    t: &mut SurfaceTerm,
    lending: &Lending,
    generics: &HashSet<String>,
    _lent: &HashSet<String>,
) {
    // Inside first, so that the borrow kept in the call is not walked again.
    walk::children(t, &mut |c| borrows_in_term(c, lending, generics, _lent));
    let Some(inner) = borrow_of(t) else { return };
    // A borrow of a type stays, and a λ is not lent: its type is a function's.
    if lending.names_type(inner, generics) || matches!(&*inner.kind, TermKind::Lam { .. }) {
        return;
    }
    // The borrow is kept inside, as the checks of what a call borrows read it.
    *t = SurfaceTerm::app(&lend_method(), vec![t.clone()], t.span);
}

fn theorem(t: &mut TheoremDecl, lending: &Lending, outer: &HashSet<String>) {
    let implicit = t.implicit.min(t.params.len());
    // A value of a generic given to a method of a lending class where it takes
    // `&K` is lent by the class's own `lend@K`, as the class's laws lend it: a
    // law then applies as stated.
    let generics: HashSet<String> = t.params[..implicit]
        .iter()
        .map(|(n, _)| n.as_str().to_string())
        .collect();
    let owned: HashSet<String> = t
        .params
        .iter()
        .filter(|(_, ty)| matches!(&*ty.kind, TermKind::Var(g) if generics.contains(g.as_str())))
        .map(|(n, _)| n.as_str().to_string())
        .collect();
    if !owned.is_empty() {
        let mut lend_owned = |t: &mut SurfaceTerm| {
            walk::term(t, &mut |t| {
                let TermKind::App { function, arguments } = &*t.kind else { return };
                let TermKind::Var(f) = &*function.kind else { return };
                let Some((c, positions)) = lending.method(f) else { return };
                if !arguments
                    .iter()
                    .zip(positions)
                    .any(|(a, l)| *l && matches!(&*a.kind, TermKind::Var(n) if owned.contains(n.as_str())))
                {
                    return;
                }
                let lend = Name::from(format!("{}::{}", c.name.as_str(), class_lend_method(&c.param).as_str()).as_str());
                let TermKind::App { arguments, .. } = Arc::make_mut(&mut t.kind) else { return };
                for (a, l) in arguments.iter_mut().zip(positions) {
                    if *l && matches!(&*a.kind, TermKind::Var(n) if owned.contains(n.as_str())) {
                        *a = SurfaceTerm::app(&lend, vec![a.clone()], a.span);
                    }
                }
            });
        };
        for (_, ty) in t.params.iter_mut().skip(implicit) {
            lend_owned(ty);
        }
        lend_owned(&mut t.ty);
        if let Some(b) = &mut t.body {
            lend_owned(b);
        }
    }
    let mut terms: Vec<&SurfaceTerm> = t.params.iter().map(|(_, ty)| ty).collect();
    terms.push(&t.ty);
    if let Some(b) = &t.body {
        terms.push(b);
    }
    // A `where` is a parameter here already: the records after the generics.
    let wheres: Vec<Constraint> = t.params[implicit..]
        .iter()
        .take_while(|(n, _)| n.starts_with(crate::surface::DICT))
        .filter_map(|(_, ty)| match &*ty.kind {
            TermKind::App {
                function,
                arguments,
            } => match (&*function.kind, arguments.first()) {
                (TermKind::Var(class), Some(first)) => Some(Constraint {
                    arguments: arguments[1..].to_vec(),
                    class: class.clone(),
                    ty: first.clone(),
                    span: ty.span,
                }),
                _ => None,
            },
            _ => None,
        })
        .collect();
    let lent = lent_generics(
        t.params[..implicit].iter().map(|(n, ty)| {
            let copy = t.copy_generics.iter().any(|c| c.as_str() == n.as_str());
            (n, Some(ty), copy.then_some("Shared"))
        }),
        &terms,
        &[],
        &wheres,
        lending,
    );
    // A theorem that lends nothing (no `&` written, no lending class asked of
    // or called, no data type taking a lent type named) takes no lent types: a
    // function it calls that lends is given the identity `Lent` of its generics,
    // the reading of `&A` as `A` it states its facts in.
    let mut lends = !wheres.iter().all(|c| lending.class(&c.class).is_none());
    for term in &terms {
        walk::visit(term, &mut |t| {
            if borrow_of(t).is_some() {
                lends = true;
            }
            if let TermKind::Var(n) = &*t.kind
                && (lending.method(n).is_some()
                    || n.as_str().contains("::lend@")
                    || data_key(&lending.data, n.as_str()).is_some())
            {
                lends = true;
            }
            !lends
        });
    }
    let lent = if outer.is_empty() && !lends { Vec::new() } else { lent };
    let mut lent_set: HashSet<String> = outer.clone();
    lent_set.extend(lent.iter().map(|n| n.as_str().to_string()));
    // The records of lending classes take the lent type too.
    let mut implicit = implicit;
    for (n, ty) in t.params[implicit..].iter_mut() {
        if !n.starts_with(crate::surface::DICT) {
            break;
        }
        if let TermKind::App {
            function,
            arguments,
        } = std::sync::Arc::make_mut(&mut ty.kind)
            && let TermKind::Var(class) = &*function.kind
            && lending.class(class).is_some()
            && let Some(first) = arguments.first()
        {
            let l = lending.lent_of(first, &lent_set);
            arguments.push(l);
        }
    }
    let mut records = 0;
    for g in lent.iter() {
        let i = t.params.iter().position(|(n, _)| n == g).expect("a generic");
        let ty = t.params[i].1.clone();
        t.params.insert(i + 1, (lent_name(g), ty));
        if i < t.unused_params.len() {
            t.unused_params.insert(i + 1, None);
        }
        implicit += 1;
    }
    let after_records = implicit
        + t.params[implicit..]
            .iter()
            .take_while(|(n, _)| n.starts_with(crate::surface::DICT))
            .count();
    for g in lent.iter().filter(|g| !lent_by_class(&wheres, g, lending)) {
        let record = Name::from(
            crate::surface::dictionary_name(&format!("Lent@{}", g.as_str()), records).as_str(),
        );
        records += 1;
        let ty = SurfaceTerm::app(
            &lent_class(),
            vec![
                SurfaceTerm::var(g, t.span),
                SurfaceTerm::var(&lent_name(g), t.span),
            ],
            t.span,
        );
        let at = after_records + records - 1;
        t.params.insert(at, (record, ty));
        if at <= t.unused_params.len() {
            t.unused_params.insert(at, None);
        }
    }
    t.implicit = implicit;
    let mut generics: HashSet<String> = t.params[..implicit]
        .iter()
        .map(|(n, _)| n.as_str().to_string())
        .collect();
    generics.extend(outer.iter().cloned());
    generics.extend(outer.iter().map(|n| format!("{n}{LENT}")));
    for (_, ty) in t.params.iter_mut() {
        types_in(ty, &lent_set);
        borrows_in_term(ty, lending, &generics, &lent_set);
    }
    types_in(&mut t.ty, &lent_set);
    borrows_in_term(&mut t.ty, lending, &generics, &lent_set);
    if let Some(b) = &mut t.body {
        types_in(b, &lent_set);
        borrows_in_term(b, lending, &generics, &lent_set);
    }
}

/// The name of the method a lending class gets for its laws to lend with.
fn class_lend_method(param: &Name) -> Name {
    Name::from(format!("lend@{}", param.as_str()).as_str())
}

fn class(c: &mut ClassDecl, lending: &Lending) {
    let Some(info) = lending.class(&c.name).cloned() else {
        let generics: HashSet<String> = c.parameters.iter().map(|(n, _)| n.as_str().to_string()).collect();
        for m in &mut c.methods {
            function(m, lending, &HashSet::new());
            let _ = &generics;
        }
        for l in &mut c.laws {
            theorem(&mut l.theorem, lending, &HashSet::new());
        }
        return;
    };
    let param = info.param.clone();
    let lent = lent_name(&param);
    let ty = c.parameters[0].1.clone();
    c.parameters.insert(1, (lent.clone(), ty));
    if c.unused_parameters.len() >= 1 {
        c.unused_parameters.insert(1, None);
    }
    c.arity += 1;
    let outer: HashSet<String> = [param.as_str().to_string()].into();
    for m in &mut c.methods {
        function(m, lending, &outer);
    }
    let mut lend = FnDecl {
        name: class_lend_method(&param),
        unused: None,
        vis: c.vis.clone(),
        generics: vec![],
        generic_types: vec![],
        rows: vec![],
        bounds: vec![],
        bound_spans: vec![],
        unused_generics: vec![],
        params: vec![Name::from("x")],
        unused_params: vec![None],
        borrows: vec![None],
        param_types: vec![Some(SurfaceTerm::var(&param, c.span))],
        result: Some(SurfaceTerm::var(&lent, c.span)),
        lends: None,
        effects: None,
        written_effects: None,
        row_hole: None,
        where_: vec![],
        span: c.span,
        opaque: false,
        ghost: false,
        decreasing_by: None,
        generates: None,
        budget: None,
        body: c
            .methods
            .first()
            .map(|m| m.body.clone())
            .unwrap_or_else(|| SurfaceTerm::var("x", c.span)),
    };
    lend.vis = c.vis.clone();
    c.methods.push(lend);
    for l in &mut c.laws {
        law(&mut l.theorem, &info, lending, &param, None);
    }
}

/// Whether `t` is the instance head `h`, its type named with or without its module.
fn same_head(t: &SurfaceTerm, h: &SurfaceTerm) -> bool {
    let parts = |t: &SurfaceTerm| match &*t.kind {
        TermKind::App { function, arguments } => match &*function.kind {
            TermKind::Var(n) => Some((
                short(n.as_str()).to_string(),
                arguments.iter().map(print_term).collect::<Vec<_>>(),
            )),
            _ => None,
        },
        TermKind::Var(n) => Some((short(n.as_str()).to_string(), vec![])),
        _ => None,
    };
    match (parts(t), parts(h)) {
        (Some(a), Some(b)) => a == b,
        _ => print_term(t) == print_term(h),
    }
}

/// A law of a lending class, in the class (`head` none) or in an instance:
/// an argument of type `K` (or the head) at a `&K` position of the class's
/// methods is lent by the class's `lend@K`, as is a written `&x` of one.
fn law(
    t: &mut TheoremDecl,
    info: &LendingClass,
    lending: &Lending,
    param: &Name,
    head: Option<&SurfaceTerm>,
) {
    let owned: HashSet<String> = t
        .params
        .iter()
        .filter(|(_, ty)| match head {
            None => is_var(ty, param),
            Some(h) => same_head(ty, h),
        })
        .map(|(n, _)| n.as_str().to_string())
        .collect();
    let lend_name = Name::from(format!("{}::{}", info.name.as_str(), class_lend_method(param).as_str()).as_str());
    let wrap = |t: &mut SurfaceTerm| {
        walk::term(t, &mut |t| {
            // `Lend::lend(&orig e)` of a value of the class's parameter, in a law
            // (`Clone::lend_clone`), is the class's own `lend@K`: the law asks no
            // `Lend` of its own, and the instance's `lend@K` is the type's `lend`.
            if let TermKind::App { function, arguments } = &*t.kind
                && let TermKind::Var(f) = &*function.kind
                && f.as_str().rsplit("::").take(2).collect::<Vec<_>>() == ["lend", "Lend"]
                && let [arg] = arguments.as_slice()
                && let TermKind::Borrow { orig: true, mutable: false, term, .. } = &*arg.kind
            {
                let inner = (**term).clone();
                *t = SurfaceTerm::app(&lend_name, vec![inner], t.span);
                return;
            }
            if let Some(inner) = borrow_of(t)
                && let TermKind::Var(n) = &*inner.kind
                && owned.contains(n.as_str())
            {
                let inner = inner.clone();
                *t = SurfaceTerm::app(&lend_name, vec![inner], t.span);
                return;
            }
            let TermKind::App {
                function,
                arguments,
            } = std::sync::Arc::make_mut(&mut t.kind)
            else {
                return;
            };
            let TermKind::Var(f) = &*function.kind else { return };
            let Some((c, positions)) = lending.method(f) else {
                return;
            };
            if c.name.as_str() != info.name.as_str() {
                return;
            }
            for (a, lent) in arguments.iter_mut().zip(positions) {
                if *lent
                    && let TermKind::Var(n) = &*a.kind
                    && owned.contains(n.as_str())
                {
                    *a = SurfaceTerm::app(&lend_name, vec![a.clone()], a.span);
                }
            }
        });
    };
    for (_, ty) in t.params.iter_mut() {
        wrap(ty);
        // In an instance, a parameter `&H` of the head `H` is the head's lent type.
        if let Some(h) = head
            && let Some(inner) = borrow_of(ty)
            && same_head(inner, h)
        {
            *ty = lending.lent_of(h, &HashSet::new());
        }
    }
    wrap(&mut t.ty);
    if let Some(b) = &mut t.body {
        wrap(b);
    }
    // The class's parameter is lent as its `K@lent`: `&K` in the law is that type.
    let outer: HashSet<String> = std::iter::once(param.as_str().to_string()).collect();
    theorem(t, lending, &outer);
}

fn instance(i: &mut InstanceDecl, lending: &Lending) {
    // Generics of the instance that lend.
    let mut terms: Vec<&SurfaceTerm> = Vec::new();
    let mut borrowed: Vec<&SurfaceTerm> = Vec::new();
    for m in &i.methods {
        terms.extend(m.param_types.iter().flatten());
        terms.extend(m.result.iter());
        terms.push(&m.body);
        borrowed.extend(
            m.borrows
                .iter()
                .zip(&m.param_types)
                .filter(|(b, _)| **b == Some(false))
                .filter_map(|(_, t)| t.as_ref()),
        );
    }
    let lent = lent_generics(
        i.generics.iter().enumerate().map(|(k, n)| {
            (
                n,
                i.generic_types.get(k),
                i.bounds.get(k).and_then(|b| b.as_deref()),
            )
        }),
        &terms,
        &borrowed,
        &i.where_,
        lending,
    );
    // A generic the head gives a class parameter other than the first, as
    // itself (`SharedIterator(ListSource(T), T, …)`): the class reads `&I` of
    // that parameter as before, and so does the instance.
    let as_parameter: HashSet<String> = i
        .arguments
        .iter()
        .filter_map(|a| match &*a.kind {
            TermKind::Var(n) => Some(n.as_str().to_string()),
            _ => None,
        })
        .collect();
    let lent: Vec<Name> = lent.into_iter().filter(|g| !as_parameter.contains(g.as_str())).collect();
    let lent_set: HashSet<String> = lent.iter().map(|n| n.as_str().to_string()).collect();
    for g in lent.iter().rev() {
        let k = i.generics.iter().position(|n| n == g).expect("a generic");
        i.generics.insert(k + 1, lent_name(g));
        if k < i.generic_types.len() {
            let ty = i.generic_types[k].clone();
            i.generic_types.insert(k + 1, ty);
        }
        if k < i.bounds.len() {
            let b = i.bounds[k].clone();
            i.bounds.insert(k + 1, b);
        }
        if k < i.unused_generics.len() {
            i.unused_generics.insert(k + 1, None);
        }
    }
    for c in &mut i.where_ {
        if lending.class(&c.class).is_some() {
            let l = lending.lent_of(&c.ty, &lent_set);
            c.arguments.push(l);
        }
    }
    let given: Vec<Name> = lent.iter().filter(|g| lent_by_class(&i.where_, g, lending)).cloned().collect();
    for g in lent.iter().filter(|g| !given.contains(g)) {
        i.where_.push(Constraint {
            arguments: vec![SurfaceTerm::var(&lent_name(g), i.span)],
            class: lent_class(),
            ty: SurfaceTerm::var(g, i.span),
            span: i.span,
        });
    }
    let class_info = lending.class(&i.class).cloned();
    let head_lent = lending.lent_of(&i.head, &lent_set);
    if let Some(info) = &class_info {
        i.arguments.insert(0, head_lent.clone());
        let param = info.param.clone();
        let both = InferCondition::Or(
            Box::new(InferCondition::Parameter(param.clone())),
            Box::new(InferCondition::Parameter(lent_name(&param))),
        );
        i.infer_from = Some(match i.infer_from.take() {
            Some(c) => InferCondition::Or(Box::new(c), Box::new(both)),
            None => both,
        });
        // A parameter `&K` of a method is the head's lent type.
        for m in &mut i.methods {
            if let Some(positions) = info.methods.get(short(m.name.as_str())) {
                for ((b, t), lent) in m.borrows.iter().zip(m.param_types.iter_mut()).zip(positions) {
                    if *lent && *b == Some(false) && let Some(t) = t {
                        *t = head_lent.clone();
                    }
                }
            }
        }
        let mut lend = i.methods.first().cloned().unwrap_or_else(|| unreachable_method(i.span));
        lend.name = class_lend_method(&param);
        lend.generics = vec![];
        lend.generic_types = vec![];
        lend.rows = vec![];
        lend.bounds = vec![];
        lend.bound_spans = vec![];
        lend.unused_generics = vec![];
        lend.params = vec![Name::from("x")];
        lend.unused_params = vec![None];
        lend.borrows = vec![None];
        lend.param_types = vec![Some(i.head.clone())];
        lend.result = Some(head_lent.clone());
        lend.lends = None;
        lend.effects = None;
        lend.written_effects = None;
        lend.row_hole = None;
        lend.where_ = vec![];
        lend.opaque = false;
        lend.ghost = false;
        lend.decreasing_by = None;
        lend.generates = None;
        lend.budget = None;
        lend.body = SurfaceTerm::app(&lend_method(), vec![SurfaceTerm::var("x", i.span)], i.span);
        i.methods.push(lend);
    }
    let generics: HashSet<String> = i.generics.iter().map(|n| n.as_str().to_string()).collect();
    for m in &mut i.methods {
        if m.name.as_str().starts_with("lend@") {
            continue;
        }
        function(m, lending, &lent_set);
        let _ = &generics;
    }
    for l in &mut i.laws {
        match &class_info {
            Some(info) => {
                let param = info.param.clone();
                law(&mut l.theorem, info, lending, &param, Some(&i.head.clone()));
            }
            None => theorem(&mut l.theorem, lending, &lent_set),
        }
    }
}

fn unreachable_method(span: crate::span::Span) -> FnDecl {
    FnDecl {
        name: Name::from("lend"),
        unused: None,
        vis: Default::default(),
        generics: vec![],
        generic_types: vec![],
        rows: vec![],
        bounds: vec![],
        bound_spans: vec![],
        unused_generics: vec![],
        params: vec![],
        unused_params: vec![],
        borrows: vec![],
        param_types: vec![],
        result: None,
        lends: None,
        effects: None,
        written_effects: None,
        row_hole: None,
        where_: vec![],
        span,
        opaque: false,
        ghost: false,
        decreasing_by: None,
        generates: None,
        budget: None,
        body: SurfaceTerm::var("x", span),
    }
}

/// The instance `Lent(T, &T)` of each `instance Lend(T)` of a type with
/// `struct &T`: its `lend` is that of `Lend`, read by the kernel.
pub fn lent_instances(program: &[&Stmt], lending: &Lending) -> Vec<(Name, Stmt)> {
    let mut out = Vec::new();
    for s in program {
        let Stmt::Instance(i) = s else { continue };
        if short(i.class.as_str()) != "Lend" {
            continue;
        }
        let head_name = match &*i.head.kind {
            TermKind::Var(n) => n.clone(),
            TermKind::App { function, .. } => match &*function.kind {
                TermKind::Var(n) => n.clone(),
                _ => continue,
            },
            _ => continue,
        };
        let Some(_) = lending.types.get(head_name.as_str()) else {
            continue;
        };
        let Some(lend) = i.methods.iter().find(|m| short(m.name.as_str()) == "lend") else {
            continue;
        };
        let mut lent = i.clone();
        lent.class = lent_class();
        lent.arguments = vec![lending.lent_of(&i.head, &HashSet::new())];
        lent.infer_from = Some(InferCondition::Parameter(Name::from("T")));
        let mut lend = lend.clone();
        lend.borrows = vec![None; lend.params.len()];
        // The instance stands beside the types, before the classes declared
        // later: it keeps only the constraints its `lend` calls a method of.
        lent.where_.retain(|c| {
            let class = short(c.class.as_str()).to_string();
            !walk::visit(&lend.body, &mut |t| {
                !matches!(&*t.kind, TermKind::Var(n)
                    if n.as_str().rsplit_once("::").is_some_and(|(owner, _)| short(owner) == class))
            })
        });
        lent.methods = vec![lend];
        lent.laws = vec![];
        out.push((head_name, Stmt::Instance(lent)));
    }
    out
}

/// For each data type with a type argument written under `&` in its fields, its
/// number of arguments as written and the positions of those arguments: the type
/// takes the lent type of each after it (`&Slots(S, M, A)` is
/// `&Slots(S, M, A, A@lent)`, its `items: List(Option(&A))` a list of `A@lent`).
/// A field that passes an argument on to such a position of another type counts
/// too, so the positions are found together for every type of the files.
pub type DataLent = HashMap<String, (usize, Vec<usize>)>;

fn data_key<'a>(data: &'a DataLent, n: &str) -> Option<&'a (usize, Vec<usize>)> {
    data.get(n)
}

fn lent_struct_of<'a>(lent_types: &'a HashMap<String, Name>, n: &str) -> Option<&'a Name> {
    lent_types.get(n)
}

fn datas<'a>(stmts: &'a [Stmt], out: &mut Vec<&'a crate::surface::DataDecl>) {
    for s in stmts {
        match s {
            Stmt::Struct(d) | Stmt::Enum(d) => out.push(d),
            Stmt::Mutual { items, .. } | Stmt::Module { items, .. } => datas(items, out),
            _ => {}
        }
    }
}

pub fn data_lent(files: &[Vec<Stmt>], lent_types: &HashMap<String, Name>) -> DataLent {
    let mut all = Vec::new();
    for f in files {
        datas(f, &mut all);
    }
    let mut data: DataLent = HashMap::new();
    loop {
        let mut changed = false;
        for d in &all {
            let candidates: Vec<usize> = (0..d.generics.len())
                .filter(|i| !d.rows.get(*i).copied().unwrap_or(false))
                .filter(|i| d.unused_generics.get(*i).is_none_or(|u| u.is_none()))
                .collect();
            let mut found: Vec<usize> = data
                .get(d.name.as_str())
                .map(|(_, p)| p.clone())
                .unwrap_or_default();
            for i in candidates {
                if found.contains(&i) {
                    continue;
                }
                let g = &d.generics[i];
                let under = d.constructors.iter().flat_map(|c| &c.fields).any(|(_, ty)| {
                    !walk::visit(ty, &mut |t| !passes_lent(t, g, &data, lent_types))
                });
                if under {
                    found.push(i);
                }
            }
            if !found.is_empty() {
                found.sort();
                let entry = (d.generics.len(), found);
                if data.get(d.name.as_str()) != Some(&entry) {
                    data.insert(d.name.as_str().to_string(), entry.clone());
                    changed = true;
                }
            }
        }
        if !changed {
            return data;
        }
    }
}

/// Whether `t` borrows the generic `g` (`&g`), or hands it to a position of a type
/// that takes its lent type.
fn passes_lent(t: &SurfaceTerm, g: &Name, data: &DataLent, lent_types: &HashMap<String, Name>) -> bool {
    if borrow_of(t).is_some_and(|b| is_var(b, g)) {
        return true;
    }
    let (head, args, borrowed) = match (&*t.kind, borrow_of(t)) {
        (_, Some(inner)) => match &*inner.kind {
            TermKind::App { function, arguments } => (function, arguments, true),
            _ => return false,
        },
        (TermKind::App { function, arguments }, None) => (function, arguments, false),
        _ => return false,
    };
    let TermKind::Var(n) = &*head.kind else { return false };
    let key = if borrowed {
        match lent_struct_of(lent_types, n.as_str()) {
            Some(l) => l.as_str().to_string(),
            None => return false,
        }
    } else {
        n.as_str().to_string()
    };
    let Some((arity, positions)) = data_key(data, &key) else { return false };
    args.len() == *arity && positions.iter().any(|j| args.get(*j).is_some_and(|a| is_var(a, g)))
}

/// `&t` as a type, told from how `t` is written: the generic's lent type, the
/// `struct &T`, or `t` itself.
fn lent_of_with(
    t: &SurfaceTerm,
    lent_types: &HashMap<String, Name>,
    lent_generics: &HashSet<String>,
) -> SurfaceTerm {
    match &*t.kind {
        TermKind::Var(n) if lent_generics.contains(n.as_str()) => SurfaceTerm::var(&lent_name(n), t.span),
        TermKind::Var(n) => match lent_types.get(n.as_str()) {
            Some(l) => SurfaceTerm::var(l, t.span),
            None => t.clone(),
        },
        TermKind::App { function, arguments } => match &*function.kind {
            TermKind::Var(n) => match lent_types.get(n.as_str()) {
                Some(l) => SurfaceTerm::app(l, arguments.clone(), t.span),
                None => t.clone(),
            },
            _ => t.clone(),
        },
        _ => t.clone(),
    }
}

/// Each application of a type of `data` in `t` given the lent types of its
/// arguments at the positions that take them. A borrow `&T(…)` of a type with a
/// `struct &T` is given those of the `struct &T`.
fn data_args(
    t: &mut SurfaceTerm,
    data: &DataLent,
    lent_types: &HashMap<String, Name>,
    lent_generics: &HashSet<String>,
) {
    if data.is_empty() {
        return;
    }
    // `&T(…)`: the arguments are those of `struct &T`.
    if let TermKind::Borrow { mutable: false, orig: false, rc: false, term } = &*t.kind
        && let TermKind::App { function, .. } = &*term.kind
        && let TermKind::Var(n) = &*function.kind
        && let Some(l) = lent_struct_of(lent_types, n.as_str())
        && let Some((arity, positions)) = data_key(data, l.as_str()).cloned()
    {
        let TermKind::Borrow { term, .. } = Arc::make_mut(&mut t.kind) else { unreachable!() };
        let TermKind::App { arguments, .. } = Arc::make_mut(&mut term.kind) else { unreachable!() };
        for a in arguments.iter_mut() {
            data_args(a, data, lent_types, lent_generics);
        }
        insert_lent(arguments, arity, &positions, data, lent_types, lent_generics);
        return;
    }
    walk::children(t, &mut |c| data_args(c, data, lent_types, lent_generics));
    if let TermKind::App { function, .. } = &*t.kind
        && let TermKind::Var(n) = &*function.kind
        && let Some((arity, positions)) = data_key(data, n.as_str()).cloned()
    {
        let TermKind::App { arguments, .. } = Arc::make_mut(&mut t.kind) else { unreachable!() };
        insert_lent(arguments, arity, &positions, data, lent_types, lent_generics);
    }
}

fn insert_lent(
    arguments: &mut Vec<SurfaceTerm>,
    arity: usize,
    positions: &[usize],
    data: &DataLent,
    lent_types: &HashMap<String, Name>,
    lent_generics: &HashSet<String>,
) {
    if arguments.len() != arity {
        return;
    }
    for j in positions.iter().rev() {
        let mut l = lent_of_with(&arguments[*j], lent_types, lent_generics);
        if !std::ptr::eq(&*l.kind, &*arguments[*j].kind) {
            data_args(&mut l, data, lent_types, lent_generics);
        }
        arguments.insert(j + 1, l);
    }
}

/// The data types of `stmts` with the lent types of the arguments their fields
/// borrow: the parameters added after them, and `&A` in a field read as `A@lent`.
pub fn read_lent_data(stmts: &mut [Stmt], data: &DataLent, lent_types: &HashMap<String, Name>) {
    for s in stmts.iter_mut() {
        match s {
            Stmt::Struct(d) | Stmt::Enum(d) => {
                let positions = data_key(data, d.name.as_str()).map(|(_, p)| p.clone()).unwrap_or_default();
                let lent: HashSet<String> = positions
                    .iter()
                    .map(|i| d.generics[*i].as_str().to_string())
                    .collect();
                for c in &mut d.constructors {
                    for (_, ty) in &mut c.fields {
                        data_args(ty, data, lent_types, &lent);
                        walk::term(ty, &mut |t| {
                            if let Some(b) = borrow_of(t)
                                && let TermKind::Var(n) = &*b.kind
                                && lent.contains(n.as_str())
                            {
                                *t = SurfaceTerm::var(&lent_name(n), t.span);
                            }
                        });
                    }
                }
                for i in positions.iter().rev() {
                    let g = lent_name(&d.generics[*i]);
                    d.generics.insert(i + 1, g);
                    if *i < d.unused_generics.len() {
                        d.unused_generics.insert(i + 1, None);
                    }
                    if *i < d.rows.len() {
                        d.rows.insert(i + 1, false);
                    }
                }
            }
            Stmt::Mutual { items, .. } | Stmt::Module { items, .. } => read_lent_data(items, data, lent_types),
            _ => {}
        }
    }
}

/// The applications of the data types of `data` in a declaration other than a
/// data type, after its generics took their lent types.
fn data_args_stmt(s: &mut Stmt, data: &DataLent, lent_types: &HashMap<String, Name>) {
    match s {
        Stmt::Struct(_) | Stmt::Enum(_) => {}
        Stmt::Mutual { items, .. } | Stmt::Module { items, .. } => {
            items.iter_mut().for_each(|s| data_args_stmt(s, data, lent_types))
        }
        other => {
            // The generics that have a lent type here: those named `G@lent` in it.
            let mut lent: HashSet<String> = HashSet::new();
            if let Stmt::Fn(f) = &*other {
                lent.extend(f.generics.iter().filter_map(|g| g.as_str().strip_suffix(LENT).map(str::to_string)));
            }
            if let Stmt::Instance(i) = &*other {
                lent.extend(i.generics.iter().filter_map(|g| g.as_str().strip_suffix(LENT).map(str::to_string)));
                for m in &i.methods {
                    lent.extend(m.generics.iter().filter_map(|g| g.as_str().strip_suffix(LENT).map(str::to_string)));
                }
            }
            if let Stmt::Theorem(t) | Stmt::Def(t) = &*other {
                lent.extend(t.params.iter().filter_map(|(g, _)| g.as_str().strip_suffix(LENT).map(str::to_string)));
            }
            walk::visit_roots(other, &mut |t| {
                walk::visit(t, &mut |t| {
                    if let TermKind::Var(n) = &*t.kind
                        && let Some(g) = n.as_str().strip_suffix(LENT)
                    {
                        lent.insert(g.to_string());
                    }
                    true
                });
            });
            walk::roots(other, &mut |t| data_args(t, data, lent_types, &lent));
            // The laws of an instance, which `roots` does not visit.
            if let Stmt::Instance(i) = other {
                for l in &mut i.laws {
                    let t = &mut l.theorem;
                    for (_, ty) in t.params.iter_mut() {
                        data_args(ty, data, lent_types, &lent);
                    }
                    data_args(&mut t.ty, data, lent_types, &lent);
                    if let Some(b) = &mut t.body {
                        data_args(b, data, lent_types, &lent);
                    }
                }
            }
        }
    }
}
