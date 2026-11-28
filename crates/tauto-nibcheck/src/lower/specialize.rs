//! A function over a type constructor variable (`F: (Shared) -> Shared`), or
//! one that takes the method of a class with generics of its own (the
//! expansion makes its dictionary a polymorphic function), has no Rust or
//! NIR shape as it is. Each call names what the function runs with: the
//! checked instantiation gives the type constructor, and the arguments the
//! expansion added give the dictionaries, which are the instances' functions.
//! So each such function becomes one copy for each constructor and
//! dictionaries it is called with: the variable written as that constructor,
//! the class's argument a dictionary's type is in terms of written as the
//! type the call gives, the dictionary parameter as the instance's function,
//! and the call as a call of the copy without the dictionaries. The other
//! generics stay the copy's. Calls inside a copy are copied
//! in turn. The program that results is checked again as any program, and
//! lowered only when it checks.

use std::collections::{HashMap, HashSet, VecDeque};

use crate::types::{Kind, ParamId, Ty, TypeReport, Width};
use tauto_surface::identity::DeclRef;
use tauto_surface::surface::{FnDecl, Name, Program, Stmt, SurfaceTerm, TermKind, walk};

/// More copies than this is a recursion that grows its types: not lowered.
const LIMIT: usize = 512;

struct Target {
    decl: FnDecl,
    /// The type generics the copy is made for (the type constructor
    /// variables among them): their index and their identity in the checked
    /// scheme.
    ctors: Vec<(usize, ParamId)>,
    /// The parameters whose type is a polymorphic function.
    dictionaries: Vec<usize>,
    /// The parameters whose type is a function (`(A) -> B`): a call that
    /// gives one a closed function (a declared function, or a closure of
    /// only declared ones) calls a copy that runs that function directly,
    /// not through a function value.
    closures: Vec<usize>,
}

impl Target {
    /// Whether the declaration stays as it is beside its copies: one with
    /// only `closures` runs as written for a call that gives it a function
    /// value no copy can name.
    fn kept(&self) -> bool {
        self.dictionaries.is_empty() && self.ctors.is_empty()
    }
}

#[derive(Default, Clone)]
struct Env {
    /// What a generic is in this copy, by identity.
    types: HashMap<ParamId, Ty>,
    /// The same, as written: by the generic's name.
    written: HashMap<Name, SurfaceTerm>,
    /// The dictionaries, by the parameter's name.
    values: HashMap<Name, SurfaceTerm>,
}

struct Specializer<'a> {
    report: &'a TypeReport,
    targets: HashMap<Name, Target>,
    copies: HashMap<String, Name>,
    /// A copy to make: its name, the target, what it runs with, and the
    /// parameters it is made for.
    work: VecDeque<(Name, Name, Env, Vec<usize>)>,
    made: HashMap<Name, Vec<Stmt>>,
    /// The declared functions, which a closed function value names.
    declared: HashSet<Name>,
    /// The declaration each copy is made from.
    origins: HashMap<Name, Name>,
    failed: bool,
}

/// `program` with its functions over type constructors and polymorphic
/// dictionaries copied for each use, or `None` when it has none or a use is
/// not one this can copy (the function as a value, a constructor that is
/// still a variable). A function no use reaches has no copy, so it is not in
/// the result. With it, the declaration each copy is made from.
pub(super) fn program(
    program: &Program,
    report: &TypeReport,
) -> Option<(Program, HashMap<Name, Name>)> {
    let mut targets = HashMap::new();
    let mut declared = HashSet::new();
    collect(&program.stmts, report, &mut targets, &mut declared);
    if targets.is_empty() {
        return None;
    }
    let mut sp = Specializer {
        report,
        targets,
        copies: HashMap::new(),
        work: VecDeque::new(),
        made: HashMap::new(),
        declared,
        origins: HashMap::new(),
        failed: false,
    };
    let stmts = sp.stmts(&program.stmts);
    while let Some((name, source, env, made_for)) = sp.work.pop_front() {
        if sp.failed || sp.copies.len() > LIMIT {
            return None;
        }
        let copy = sp.copy(&name, &source, &env, &made_for);
        sp.made.entry(source).or_default().push(Stmt::Fn(copy));
    }
    if sp.failed {
        return None;
    }
    let mut out = program.clone();
    out.stmts = sp.place(stmts);
    Some((out, sp.origins))
}

/// The targets among `stmts`, and in the modules among them (an instance's
/// functions are in the class's module).
fn collect(
    stmts: &[Stmt],
    report: &TypeReport,
    out: &mut HashMap<Name, Target>,
    declared: &mut HashSet<Name>,
) {
    for s in stmts {
        match s {
            Stmt::Fn(f) => {
                declared.insert(f.name.clone());
                if let Some(t) = target(f, report) {
                    out.insert(f.name.clone(), t);
                }
            }
            Stmt::Module { items, .. } => collect(items, report, out, declared),
            // A replaceable block's fallback bodies run as any function's
            // do, so they are copied as one is; the copies stay in the block,
            // whose representation they read.
            Stmt::Extern { fns, .. } => {
                for f in fns {
                    declared.insert(f.name.clone());
                    if tauto_surface::surface::extern_fn_has_body(f)
                        && let Some(t) = target(f, report)
                        && !t.kept()
                    {
                        out.insert(f.name.clone(), t);
                    }
                }
            }
            _ => {}
        }
    }
}

/// A statement as it runs, or the place of a target its copies go to.
enum Placed {
    Stmt(Stmt),
    Module(Stmt, Vec<Placed>),
    Target(Name),
    /// A target that stays (`Target::kept`), followed by its copies.
    Kept(Stmt, Name),
    /// An `extern` block: its targets give way to their copies in it.
    Extern(Stmt, Vec<Option<Name>>),
}

fn target(f: &FnDecl, report: &TypeReport) -> Option<Target> {
    let scheme = report.schemes.get(&f.name)?;
    let Ty::Fn(params, ..) = &scheme.ty else {
        return None;
    };
    let dictionaries: Vec<usize> = params
        .iter()
        .enumerate()
        .filter(|(_, p)| matches!(p.unborrowed(), Ty::Poly(..)))
        .map(|(i, _)| i)
        .collect();
    let constructor = |i: usize| {
        f.generic_types
            .get(i)
            .is_some_and(|t| matches!(&*t.kind, TermKind::Pi { .. }))
    };
    let closures: Vec<usize> = params
        .iter()
        .enumerate()
        .filter(|(_, p)| matches!(p, Ty::Fn(_, _, Kind::Shared)))
        // A declared function fixes the types it takes, which a generic
        // of the copy would not.
        .filter(|(_, p)| !scheme.generics.iter().any(|(g, _)| mentions(p, g.id())))
        // So does its row: a copy keeps its row generics, and a row generic
        // the call fills with a declared function's effects would leave the
        // copy performing what its own row does not name.
        .filter(|(i, _)| !mentions_row_generic(f, *i))
        .map(|(i, _)| i)
        .collect();
    // A generic `K` whose `&K` the function takes or gives is lent as
    // `struct &T` for a `T` that has one (`docs/design/ownership.md`): the
    // representation of `&K` is that of the type the call gives, so the
    // copy is made for that generic, as the kernel reads it, when a call
    // gives such a type.
    let lent_generic = |p: &ParamId| {
        lends_generic(&scheme.ty, p)
            && report
                .instantiations
                .values()
                .filter_map(|inst| inst.get(p))
                .any(|t| {
                    report
                        .datas
                        .lent_struct(&Ty::Borrow(Box::new(t.clone()), false))
                        .is_some()
                })
    };
    let lent: Vec<ParamId> = scheme
        .generics
        .iter()
        .map(|(p, _)| p.id().clone())
        .filter(|p| lent_generic(p))
        .collect();
    if dictionaries.is_empty()
        && closures.is_empty()
        && lent.is_empty()
        && !(0..f.generics.len()).any(constructor)
    {
        return None;
    }
    // A dictionary's type is in terms of the class's argument, so the copy
    // is made for that generic too, not only for the constructors: the
    // instance's function the copy calls takes the type the call gives.
    // The other generics stay the copy's.
    let mut ctors = Vec::new();
    for (i, g) in f.generics.iter().enumerate() {
        if f.rows.get(i).copied().unwrap_or(false) {
            continue;
        }
        match scheme.generics.iter().find(|(p, _)| p.reference() == g) {
            Some((p, _))
                if constructor(i)
                    || lent.contains(p.id())
                    || dictionaries.iter().any(|&d| mentions(&params[d], p.id())) =>
            {
                ctors.push((i, p.id().clone()))
            }
            None if constructor(i) => return None,
            _ => {}
        }
    }
    Some(Target {
        decl: f.clone(),
        ctors,
        dictionaries,
        closures,
    })
}

impl Specializer<'_> {
    fn stmts(&mut self, stmts: &[Stmt]) -> Vec<Placed> {
        stmts
            .iter()
            .map(|s| match s {
                Stmt::Fn(f) if self.targets.get(&f.name).is_some_and(Target::kept) => {
                    let mut s = s.clone();
                    walk::roots(&mut s, &mut |t| self.rewrite(t, &Env::default()));
                    Placed::Kept(s, f.name.clone())
                }
                Stmt::Fn(f) if self.targets.contains_key(&f.name) => Placed::Target(f.name.clone()),
                Stmt::Module { items, .. } => Placed::Module(s.clone(), self.stmts(items)),
                Stmt::Extern { fns, .. }
                    if fns.iter().any(|f| self.targets.contains_key(&f.name)) =>
                {
                    let mut s = s.clone();
                    let mut slots = Vec::new();
                    if let Stmt::Extern { fns, .. } = &mut s {
                        for f in fns.iter_mut() {
                            if self.targets.contains_key(&f.name) {
                                slots.push(Some(f.name.clone()));
                            } else {
                                slots.push(None);
                                self.rewrite(&mut f.body, &Env::default());
                            }
                        }
                    }
                    Placed::Extern(s, slots)
                }
                s => {
                    let mut s = s.clone();
                    walk::roots(&mut s, &mut |t| self.rewrite(t, &Env::default()));
                    Placed::Stmt(s)
                }
            })
            .collect()
    }

    /// The statements with each target's copies where it was.
    fn place(&mut self, placed: Vec<Placed>) -> Vec<Stmt> {
        let mut out = Vec::new();
        for p in placed {
            match p {
                Placed::Stmt(s) => out.push(s),
                Placed::Target(name) => out.extend(self.made.remove(&name).into_iter().flatten()),
                Placed::Kept(s, name) => {
                    out.push(s);
                    out.extend(self.made.remove(&name).into_iter().flatten());
                }
                Placed::Extern(mut s, slots) => {
                    if let Stmt::Extern { fns, .. } = &mut s {
                        let mut kept = Vec::new();
                        for (f, slot) in std::mem::take(fns).into_iter().zip(slots) {
                            match slot {
                                None => kept.push(f),
                                Some(name) => {
                                    kept.extend(
                                        self.made.remove(&name).into_iter().flatten().filter_map(
                                            |s| match s {
                                                Stmt::Fn(f) => Some(f),
                                                _ => None,
                                            },
                                        ),
                                    )
                                }
                            }
                        }
                        *fns = kept;
                    }
                    out.push(s);
                }
                Placed::Module(mut s, inner) => {
                    let placed = self.place(inner);
                    if let Stmt::Module { items, .. } = &mut s {
                        *items = placed;
                    }
                    out.push(s);
                }
            }
        }
        out
    }

    /// `t` as it runs in `env`: the dictionaries and type constructor
    /// variables of the copy replaced, and the calls of a target made calls
    /// of its copy.
    fn rewrite(&mut self, t: &mut SurfaceTerm, env: &Env) {
        walk::term(t, &mut |t| {
            if self.failed {
                return;
            }
            let replaced = match &*t.kind {
                TermKind::Var(n) if env.values.contains_key(n) => Some(env.values[n].clone()),
                TermKind::Var(n) if env.written.contains_key(n) => Some(env.written[n].clone()),
                // The function as a value: no copy says what it runs with.
                TermKind::Var(n) if self.targets.get(n).is_some_and(|t| !t.kept()) => {
                    self.failed = true;
                    None
                }
                TermKind::App {
                    function,
                    arguments,
                } => match &*function.kind {
                    TermKind::Var(f) if self.targets.contains_key(f) => {
                        self.call(f, function, arguments, env, t.span)
                    }
                    TermKind::Var(n) if env.values.contains_key(n) => {
                        applied(&env.values[n], arguments)
                    }
                    _ => None,
                },
                _ => None,
            };
            if let Some(r) = replaced {
                *t = r;
            }
        });
    }

    fn call(
        &mut self,
        f: &Name,
        function: &SurfaceTerm,
        arguments: &[SurfaceTerm],
        env: &Env,
        span: tauto_parol::Span,
    ) -> Option<SurfaceTerm> {
        // The type arguments written by name (`f(<A: T>, …)`) are not
        // parameters: the copy is made for some of them, and the call of
        // the copy names only the others.
        let (implicits, arguments) = match arguments.split_first() {
            Some((first, rest)) if is_implicits(first) => (Some(first), rest),
            _ => (None, arguments),
        };
        let target = &self.targets[f];
        if arguments.len() != target.decl.params.len() {
            self.failed = true;
            return None;
        }
        // Only the generics the copy is made for are read off the call's
        // instantiation. A call that fixes none (a function that only takes
        // a function value) needs none: a call the checker records no
        // instantiation for, as one in a proposition a proof states, is
        // still copied.
        let mut types = Vec::new();
        let inst = self.report.instantiations.get(&function.id());
        if inst.is_none() && !target.ctors.is_empty() {
            self.failed = true;
            return None;
        }
        for (_, p) in &target.ctors {
            match inst
                .and_then(|inst| inst.get(p))
                .map(|t| substitute(t, &env.types))
            {
                Some(t) if closed(&t) => types.push(t),
                _ => {
                    self.failed = true;
                    return None;
                }
            }
        }
        let mut dictionaries = target.dictionaries.clone();
        let kept = target.kept();
        for &i in &target.closures.clone() {
            let mut v = arguments[i].clone();
            self.rewrite(&mut v, env);
            if self.closed_function(&v) {
                dictionaries.push(i);
            }
        }
        if self.failed || kept && dictionaries.is_empty() {
            return None;
        }
        dictionaries.sort_unstable();
        let mut values = Vec::new();
        let mut key = format!("{f:?}|{dictionaries:?}");
        for t in &types {
            key.push_str(&format!("|{t:?}"));
        }
        for &i in &dictionaries {
            let mut v = arguments[i].clone();
            self.rewrite(&mut v, env);
            let Some(shape) = shape(&v) else {
                self.failed = true;
                return None;
            };
            key.push('|');
            key.push_str(&shape);
            values.push(v);
        }
        if self.failed {
            return None;
        }
        let name = match self.copies.get(&key) {
            Some(n) => n.clone(),
            None if self.copies.len() >= LIMIT && kept => return None,
            None => {
                let target = &self.targets[f];
                let n: Name = Name::Global(DeclRef::fresh(format!("{f}@{}", self.copies.len())));
                self.origins.insert(n.clone(), f.clone());
                let mut copy_env = Env::default();
                for ((i, p), t) in target.ctors.iter().zip(&types) {
                    let Some(w) = written(t, span) else {
                        self.failed = true;
                        return None;
                    };
                    copy_env.types.insert(p.clone(), t.clone());
                    copy_env.written.insert(target.decl.generics[*i].clone(), w);
                }
                for (&i, v) in dictionaries.iter().zip(values) {
                    copy_env.values.insert(target.decl.params[i].clone(), v);
                }
                self.copies.insert(key, n.clone());
                self.work
                    .push_back((n.clone(), f.clone(), copy_env, dictionaries.clone()));
                n
            }
        };
        let kept: Vec<SurfaceTerm> = arguments
            .iter()
            .enumerate()
            .filter(|(i, _)| !dictionaries.contains(i))
            .map(|(_, a)| a.clone())
            .collect();
        let mut kept = kept;
        if let Some(record) = implicits {
            let target = &self.targets[f];
            let made: HashSet<String> = target
                .ctors
                .iter()
                .map(|(i, _)| target.decl.generics[*i].to_string())
                .collect();
            let mut record = record.clone();
            if let TermKind::Record { fields, .. } = std::sync::Arc::make_mut(&mut record.kind) {
                fields.retain(|(name, _)| !made.contains(name.as_str()));
                if !fields.is_empty() {
                    kept.insert(0, record);
                }
            }
        }
        Some(SurfaceTerm::new(
            TermKind::App {
                function: Box::new(SurfaceTerm::new(TermKind::Var(name), function.span)),
                arguments: kept,
            },
            span,
        ))
    }

    /// Whether `v` is a function value that names only declared functions:
    /// a declared function, or a closure whose free names are declared
    /// functions.
    fn closed_function(&self, v: &SurfaceTerm) -> bool {
        let function = match &*v.kind {
            TermKind::Var(n) => return self.declared.contains(n),
            TermKind::BorrowLam { .. } => return false,
            TermKind::Lam { .. } => v,
            _ => return false,
        };
        shape(function).is_some()
            && crate::lin::free_vars(function)
                .iter()
                .all(|n| self.declared.contains(n))
    }

    fn copy(&mut self, name: &Name, source: &Name, env: &Env, made_for: &[usize]) -> FnDecl {
        let target = &self.targets[source];
        let mut d = target.decl.clone();
        let generics: HashSet<usize> = target.ctors.iter().map(|(i, _)| *i).collect();
        let params: HashSet<usize> = made_for.iter().copied().collect();
        d.name = name.clone();
        retain_indices(&mut d.generics, &generics);
        retain_indices(&mut d.generic_types, &generics);
        retain_indices(&mut d.rows, &generics);
        retain_indices(&mut d.bounds, &generics);
        retain_indices(&mut d.bound_spans, &generics);
        retain_indices(&mut d.unused_generics, &generics);
        retain_indices(&mut d.params, &params);
        retain_indices(&mut d.borrows, &params);
        retain_indices(&mut d.param_types, &params);
        retain_indices(&mut d.unused_params, &params);
        let mut terms: Vec<&mut SurfaceTerm> = Vec::new();
        terms.extend(d.generic_types.iter_mut());
        terms.extend(d.param_types.iter_mut().flatten());
        terms.extend(d.result.iter_mut());
        terms.extend(d.where_.iter_mut().map(|c| &mut c.ty));
        terms.push(&mut d.body);
        for t in terms {
            self.rewrite(t, env);
            refresh(t);
        }
        // A copy is a declaration of its own: its remaining generics and
        // parameters are binders of its own, so the rows check does not give
        // a row variable of the copy the declaration it was copied from (or
        // another copy) as its owner.
        let locals: HashMap<Name, Name> = d
            .generics
            .iter()
            .chain(&d.params)
            .filter_map(|name| {
                name.as_local()
                    .map(|local| (name.clone(), Name::Local(local.freshened(name.to_string()))))
            })
            .collect();
        let mut s = Stmt::Fn(d);
        tauto_surface::surface::references::statement(&mut s, &mut |name| {
            if let Some(local) = locals.get(name) {
                *name = local.clone();
            }
        });
        let Stmt::Fn(d) = s else { unreachable!() };
        d
    }
}

/// The call of a dictionary that is a closure the expansion wrote (an
/// instance's function given the dictionaries it asks for itself) as the
/// call of that function: each parameter of the closure is used once, in
/// order, so the arguments take their places.
fn applied(value: &SurfaceTerm, arguments: &[SurfaceTerm]) -> Option<SurfaceTerm> {
    let lam = match &*value.kind {
        TermKind::BorrowLam { lam, .. } => lam,
        TermKind::Lam { .. } => value,
        _ => return None,
    };
    let TermKind::Lam { params, body, .. } = &*lam.kind else {
        return None;
    };
    if params.len() != arguments.len() {
        return None;
    }
    let by: HashMap<&Name, &SurfaceTerm> = params.iter().zip(arguments).collect();
    let mut body = (**body).clone();
    walk::term(&mut body, &mut |t| {
        if let TermKind::Var(n) = &*t.kind
            && let Some(a) = by.get(n)
        {
            *t = (*a).clone();
        }
    });
    Some(body)
}

fn retain_indices<T>(v: &mut Vec<T>, drop: &HashSet<usize>) {
    let mut i = 0;
    v.retain(|_| {
        let keep = !drop.contains(&i);
        i += 1;
        keep
    });
}

/// Every term of `t` a distinct occurrence: a copy is checked apart from the
/// declaration it was copied from, and from the other copies.
fn refresh(t: &mut SurfaceTerm) {
    walk::term(t, &mut |t| {
        *t = SurfaceTerm::new((*t.kind).clone(), t.span);
    });
}

/// A dictionary as the copy's key: the names and the closures the expansion
/// writes. `None` for anything else.
fn shape(t: &SurfaceTerm) -> Option<String> {
    Some(match &*t.kind {
        TermKind::Var(n) => format!("{n:?}"),
        TermKind::App {
            function,
            arguments,
        } => {
            let mut s = format!("({}", shape(function)?);
            for a in arguments {
                s.push(' ');
                s.push_str(&shape(a)?);
            }
            s.push(')');
            s
        }
        TermKind::Lam {
            params,
            body,
            types,
            ..
        } if types.is_empty() => {
            format!("(λ {params:?} {})", shape(body)?)
        }
        TermKind::BorrowLam { borrows, lam } => format!("(& {borrows:?} {})", shape(lam)?),
        _ => return None,
    })
}

/// Whether the type written for parameter `i` of `f` has a row that names
/// one of `f`'s row generics.
fn mentions_row_generic(f: &FnDecl, i: usize) -> bool {
    let rows: HashSet<&Name> = f
        .generics
        .iter()
        .zip(&f.rows)
        .filter(|(_, row)| **row)
        .map(|(g, _)| g)
        .collect();
    let Some(Some(ty)) = f.param_types.get(i) else {
        return false;
    };
    let mut ty = ty.clone();
    let mut found = false;
    walk::term(&mut ty, &mut |t| {
        if let TermKind::Pi {
            effects: Some(row), ..
        } = &*t.kind
            && row.iter().any(|e| rows.contains(e))
        {
            found = true;
        }
    });
    found
}

fn mentions(t: &Ty, p: &ParamId) -> bool {
    match t {
        Ty::Param(q, _) => q.id() == p,
        Ty::Fn(ps, r, _) => ps.iter().any(|t| mentions(t, p)) || mentions(r, p),
        Ty::Union(ts) | Ty::Named(_, ts) => ts.iter().any(|t| mentions(t, p)),
        Ty::Tagged(_, t) | Ty::Info(t) | Ty::Borrow(t, _) | Ty::Poly(_, t) => mentions(t, p),
        Ty::App(h, x) => mentions(h, p) || mentions(x, p),
        _ => false,
    }
}

/// Whether `t` is the record of type arguments written by name.
fn is_implicits(t: &SurfaceTerm) -> bool {
    matches!(&*t.kind, TermKind::Record { name, .. } if name.to_string() == tauto_surface::IMPLICITS)
}

/// Whether `t` has a shared `&p` of the generic `p` in it.
fn lends_generic(t: &Ty, p: &ParamId) -> bool {
    match t {
        Ty::Borrow(inner, false) if matches!(&**inner, Ty::Param(q, _) if q.id() == p) => true,
        Ty::Fn(ps, r, _) => ps.iter().any(|t| lends_generic(t, p)) || lends_generic(r, p),
        Ty::Union(ts) | Ty::Named(_, ts) => ts.iter().any(|t| lends_generic(t, p)),
        Ty::Tagged(_, t) | Ty::Info(t) | Ty::Borrow(t, _) | Ty::Poly(_, t) => lends_generic(t, p),
        Ty::App(h, x) => lends_generic(h, p) || lends_generic(x, p),
        _ => false,
    }
}

fn closed(t: &Ty) -> bool {
    match t {
        Ty::Param(..) | Ty::Var(_) | Ty::App(..) | Ty::Poly(..) => false,
        Ty::Fn(ps, r, _) => ps.iter().all(closed) && closed(r),
        Ty::Union(ts) | Ty::Named(_, ts) => ts.iter().all(closed),
        Ty::Tagged(_, t) | Ty::Info(t) | Ty::Borrow(t, _) => closed(t),
        _ => true,
    }
}

/// `t` with the generics of `env` replaced, and an
/// application of a known constructor read as the type it makes.
fn substitute(t: &Ty, env: &HashMap<ParamId, Ty>) -> Ty {
    match t {
        Ty::Param(p, _) => env.get(p.id()).cloned().unwrap_or_else(|| t.clone()),
        Ty::App(h, x) => match (substitute(h, env), substitute(x, env)) {
            (Ty::Named(n, mut args), x) => {
                args.push(x);
                Ty::Named(n, args)
            }
            (h, x) => Ty::App(Box::new(h), Box::new(x)),
        },
        Ty::Fn(ps, r, k) => Ty::Fn(
            ps.iter().map(|p| substitute(p, env)).collect(),
            Box::new(substitute(r, env)),
            *k,
        ),
        Ty::Union(ts) => Ty::Union(ts.iter().map(|t| substitute(t, env)).collect()),
        Ty::Named(n, ts) => Ty::Named(n.clone(), ts.iter().map(|t| substitute(t, env)).collect()),
        Ty::Tagged(tags, t) => Ty::Tagged(tags.clone(), Box::new(substitute(t, env))),
        Ty::Info(t) => Ty::Info(Box::new(substitute(t, env))),
        Ty::Borrow(t, m) => Ty::Borrow(Box::new(substitute(t, env)), *m),
        _ => t.clone(),
    }
}

/// A closed type as the program would write it, for the copy's annotations.
fn written(t: &Ty, span: tauto_parol::Span) -> Option<SurfaceTerm> {
    let var = |n: Name| SurfaceTerm::new(TermKind::Var(n), span);
    let library = |s: &str| var(tauto_surface::bindings::library_name(s));
    let app = |function: SurfaceTerm, arguments: Vec<SurfaceTerm>| {
        SurfaceTerm::new(
            TermKind::App {
                function: Box::new(function),
                arguments,
            },
            span,
        )
    };
    Some(match t {
        Ty::Int(w) => library(match w {
            Width::W8 => "i8",
            Width::W16 => "i16",
            Width::W32 => "i32",
            Width::W64 => "i64",
            Width::U8 => "u8",
            Width::U16 => "u16",
            Width::U32 => "u32",
            Width::U64 => "u64",
            Width::Host => "uhost",
            Width::Nat => "nat",
        }),
        Ty::Bool => library("Bool"),
        Ty::Text => library("Text"),
        Ty::Never => library("Never"),
        Ty::Decimal => library("Decimal"),
        Ty::Float => library("Float"),
        Ty::Float32 => library("Float32"),
        Ty::Unit => library("Unit"),
        Ty::Info(t) => app(library("Info"), vec![written(t, span)?]),
        Ty::Named(n, args) if args.is_empty() => var(n.clone()),
        Ty::Named(n, args) => app(
            var(n.clone()),
            args.iter()
                .map(|a| written(a, span))
                .collect::<Option<_>>()?,
        ),
        Ty::Borrow(t, mutable) => SurfaceTerm::new(
            TermKind::Borrow {
                orig: false,
                rc: false,
                mutable: *mutable,
                term: Box::new(written(t, span)?),
            },
            span,
        ),
        Ty::Fn(ps, r, Kind::Shared) => SurfaceTerm::new(
            TermKind::Pi {
                params: ps
                    .iter()
                    .map(|p| Some((None, written(p, span)?)))
                    .collect::<Option<_>>()?,
                unused: Vec::new(),
                result: Box::new(written(r, span)?),
                effects: None,
            },
            span,
        ),
        _ => return None,
    })
}
