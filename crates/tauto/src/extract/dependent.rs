//! Value representation for checked programs whose data carries erased constraints.
//!
//! The representation is private to the checked compilation unit. Boundary
//! wrappers use nominal data types; no representation cast is exposed to Nib.
use super::*;
use std::collections::BTreeMap;

mod boundary;
mod calls;
mod computation;
mod levels;
mod patterns;
mod references;
mod runtime;

const ERASED: &str = "TautoErasedUnit#r0";
const VALUE: &str = "TautoErasedValue#r0";
const NAT: &str = "TautoErasedNat#r0";
const BOOL: &str = "TautoErasedBool#r0";
const FUN: &str = "TautoErasedFunction#r0";

pub(super) struct Lowered {
    pub text: String,
    /// Where the text is read: its terms have spans from here on, a place of
    /// their own that no file has.
    pub at: u32,
    /// How many bytes from `at` the text read takes.
    pub len: u32,
    /// The written place the text stands for: the start of the first function
    /// of a root file that it was made for (the root's own `fn`), so that an
    /// error found in the text is shown in the program, not in no file.
    pub site: Option<u32>,
    pub statements: Vec<Stmt>,
    pub functions: HashSet<Name>,
    pub families: HashSet<Name>,
    pub exports: HashSet<Name>,
    pub effects: HashSet<Name>,
    pub total: HashSet<Name>,
    pub protected: HashSet<Name>,
}

/// Whether `f` takes apart the state family the kernel makes for `&mut`
/// (`Mut1`, with the constructor `mut1`: no file declares it, so no code can
/// run it): such a function is only for proofs about `&mut` functions.
fn reads_state_family(f: &FnDecl) -> bool {
    fn ctor(n: &Name) -> bool {
        let n = n.to_string();
        let Some((family, ctor)) = n.rsplit_once("::") else {
            return false;
        };
        let family = family.rsplit("::").next().unwrap_or(family);
        let numbered = |s: &str, p: &str| {
            s.strip_prefix(p)
                .is_some_and(|d| !d.is_empty() && d.chars().all(|c| c.is_ascii_digit()))
        };
        numbered(family, "Mut") && numbered(ctor, "mut")
    }
    fn pattern(p: &Pattern) -> bool {
        match p {
            Pattern::Ctor { name, args } => ctor(name) || args.iter().any(pattern),
            Pattern::Record { fields, .. } => fields.iter().any(|(_, p)| pattern(p)),
            _ => false,
        }
    }
    let mut found = false;
    let mut body = f.body.clone();
    crate::surface::walk::term(&mut body, &mut |t| {
        if let TermKind::Match { arms, .. } = &*t.kind
            && arms.iter().any(|a| pattern(&a.pattern))
        {
            found = true;
        }
        if let TermKind::Var(n) = &*t.kind
            && ctor(n)
        {
            found = true;
        }
    });
    found
}

pub(super) fn lower(
    input: &crate::read::ExtractionInput,
    roots: &[PathBuf],
    std: &StdNames,
    at: u32,
) -> Result<Option<Lowered>, Message> {
    let checked = &input.checked;
    let mut functions = BTreeMap::new();
    fn gather(stmts: &[Stmt], path: &Path, fs: &mut BTreeMap<Name, (PathBuf, FnDecl)>) {
        for s in stmts {
            match s {
                Stmt::Fn(f) => {
                    fs.insert(f.name.clone(), (path.to_owned(), f.clone()));
                }
                Stmt::Mutual { items, .. } => gather(items, path, fs),
                _ => {}
            }
        }
    }
    gather(
        &bound_kernel_prelude()?.stmts,
        Path::new("prelude"),
        &mut functions,
    );
    for (file, stmts) in &input.sources {
        gather(stmts, &file.path, &mut functions);
    }
    let root_paths: HashSet<_> = roots
        .iter()
        .map(|p| crate::program::canonical_path(p))
        .collect();
    let mut requested = HashSet::new();
    for (_, stmts) in &input.sources {
        for stmt in stmts {
            if executable(stmt, &checked.runtime) {
                let mut stmt = stmt.clone();
                crate::surface::walk::stmt(&mut stmt, &mut |t| {
                    if let TermKind::Var(n) = &*t.kind {
                        requested.insert(n.clone());
                    }
                    if let Some(n) = dotted(t) {
                        requested.insert(n.into());
                    }
                });
            }
        }
    }
    fn data(stmts: &[Stmt], out: &mut BTreeMap<Name, InductiveDecl>) {
        for stmt in stmts {
            match stmt {
                Stmt::Inductive(i) => {
                    out.insert(i.name.clone(), i.clone());
                }
                Stmt::Mutual { items, .. } => data(items, out),
                _ => {}
            }
        }
    }
    let mut templates = levels::Templates::default();
    for (_, stmts) in &input.sources {
        levels::Templates::gather(stmts, &mut templates);
    }
    let mut declarations = BTreeMap::new();
    data(&bound_kernel_prelude()?.stmts, &mut declarations);
    for (_, stmts) in &input.sources {
        data(stmts, &mut declarations);
    }
    // A family whose constructors carry an outer `&mut` must stay native: the
    // shared VALUE sum cannot hold places, and packing those fields would
    // turn VALUE itself into a borrow type.
    let place_families: HashSet<_> = declarations
        .iter()
        .filter(|(_, decl)| {
            decl.constructors.iter().any(|c| {
                c.params.iter().any(|(_, ty)| {
                    matches!(&*ty.kind, TermKind::Borrow { mutable: true, .. })
                })
            })
        })
        .map(|(name, _)| name.clone())
        .collect();
    let mut constrained: HashSet<_> = checked
        .families
        .iter()
        .filter(|(name, f)| {
            !place_families.contains(*name)
                && !f.prop
                && !f.predicate
                // A family written as a builtin of Nib (`SlotsModel` as `Slots`)
                // has its own representation: its constraints are not carried.
                && !std.of(name).is_some_and(|m| mapped_type(m).is_some())
                && (f.indices > 0
                    || f.ctors
                        .first()
                        .and_then(|c| checked.signatures.get(c))
                        .is_some_and(|s| s.params[..f.params].iter().any(|r| *r != Role::Type))
                    || f.ctors.iter().any(|c| {
                        checked
                            .signatures
                            .get(c)
                            .is_some_and(|s| s.params[f.params..].contains(&Role::Type))
                    }))
        })
        .map(|(n, _)| n.clone())
        .collect();
    let mut family_refs = BTreeMap::new();
    fn family_dependencies(stmts: &[Stmt], out: &mut BTreeMap<Name, HashSet<Name>>) {
        for stmt in stmts {
            match stmt {
                Stmt::Inductive(i) => {
                    let mut refs = HashSet::new();
                    for c in &i.constructors {
                        for (_, ty) in &c.params {
                            let mut ty = ty.clone();
                            crate::surface::walk::term(&mut ty, &mut |t| {
                                if let TermKind::Var(n) = &*t.kind {
                                    refs.insert(n.clone());
                                }
                            });
                        }
                    }
                    out.insert(i.name.clone(), refs);
                }
                Stmt::Mutual { items, .. } => family_dependencies(items, out),
                _ => {}
            }
        }
    }
    for (_, stmts) in &input.sources {
        family_dependencies(stmts, &mut family_refs);
    }
    // A checked class dictionary carries executable method closures. Its
    // parameter telescope is erased only after the kernel selected evidence.
    // Classes whose methods mention a place-carrying family stay off the
    // VALUE path: packing them would erase those `&mut` places. The standard
    // key class has a Nib method telescope and uses the executable class
    // expander: its evidence is not an erased dictionary.
    constrained.extend(
        checked
            .classes
            .iter()
            .filter(|name| declarations.contains_key(*name))
            .filter(|name| !std.native_key_class(name))
            .filter(|name| {
                !declarations.get(*name).is_some_and(|decl| {
                    decl.constructors.iter().any(|c| {
                        c.params.iter().any(|(_, ty)| {
                            crate::check::free_vars(ty)
                                .iter()
                                .any(|n| place_families.contains(n))
                        })
                    })
                })
            })
            .cloned(),
    );
    loop {
        let before = constrained.len();
        for (name, refs) in &family_refs {
            if place_families.contains(name) {
                continue;
            }
            if refs.iter().any(|n| constrained.contains(n)) {
                constrained.insert(name.clone());
            }
        }
        if before == constrained.len() {
            break;
        }
    }
    let mut dependencies = BTreeMap::new();
    // Class dictionaries stay constrained for erasure of their telescopes.
    // Place-carrying ones (exclusive `&mut` items) stay out of `affected` so
    // calling them does not pack the caller into VALUE; other classes stay in
    // `affected` so their projections and users still seed dependent erasure.
    let place_classes: HashSet<_> = checked
        .classes
        .iter()
        .filter(|name| {
            declarations.get(*name).is_some_and(|decl| {
                decl.constructors.iter().any(|c| {
                    c.params.iter().any(|(_, ty)| {
                        crate::check::free_vars(ty)
                            .iter()
                            .any(|n| place_families.contains(n))
                    })
                })
            })
        })
        .cloned()
        .collect();
    let mut affected: HashSet<_> = constrained
        .iter()
        .filter(|name| !place_classes.contains(*name))
        .cloned()
        .collect();
    let mut contracts: BTreeMap<Name, HashSet<usize>> = BTreeMap::new();
    fn callable_contracts(info: &crate::check::BoundaryType, out: &mut HashSet<usize>) {
        if matches!(&*info.ty.kind, TermKind::Pi { .. }) {
            out.insert(info.id);
        }
        for argument in &info.arguments {
            callable_contracts(argument, out);
        }
    }
    for (name, types) in &checked.boundary_types {
        let mut ids = HashSet::new();
        for info in types.iter().flatten() {
            callable_contracts(info, &mut ids);
        }
        contracts.insert(name.clone(), ids);
    }
    for (name, (_, f)) in &functions {
        let mut refs = HashSet::new();
        if let Some(sig) = checked.signatures.get(name) {
            let arity = checked
                .arities
                .get(name)
                .copied()
                .unwrap_or(sig.params.len());
            let offset = arity.saturating_sub(f.params.len());
            let source_generic_roles = sig.source_generic_roles(f);
            if !std.of(name).is_some_and(|n| mapped_fn(n).is_some())
                && source_generic_roles.iter().any(|role| *role != Role::Type)
            {
                // A value generic alone does not require an erased sum: it
                // can be an ordinary typed Nib parameter. Keep dependent
                // lowering whenever a telescope type refers to a term binder.
                // Proof domains count too: they can determine omitted values
                // whose checked application metadata must be retained.
                let terms: HashSet<_> = f
                    .generics
                    .iter()
                    .zip(&source_generic_roles)
                    .chain(
                        f.params
                            .iter()
                            .zip(sig.params.get(offset..arity).unwrap_or_default()),
                    )
                    .filter(|(_, role)| **role != Role::Type)
                    .map(|(name, _)| name.clone())
                    .collect();
                let generic_types = f.generic_parameters();
                let telescope: Vec<_> = generic_types
                    .iter()
                    .map(|(_, ty)| ty)
                    .chain(f.param_types.iter().flatten())
                    .chain(f.result.iter())
                    .collect();
                let uses_place = telescope.iter().any(|ty| {
                    crate::check::free_vars(ty)
                        .iter()
                        .any(|name| place_families.contains(name))
                });
                let dependent = telescope.iter().any(|ty| {
                    crate::check::free_vars(ty)
                        .iter()
                        .any(|name| terms.contains(name))
                });
                // Keep place-carrying steps on the native extract path so
                // `&mut` fields stay writable places.
                if dependent && !uses_place {
                    affected.insert(name.clone());
                }
            }
            let roles = sig.params.get(offset..arity).unwrap_or_default();
            let parameters = f.param_types.iter().zip(roles).filter_map(|(ty, role)| {
                if *role == Role::Value {
                    ty.as_ref()
                } else {
                    None
                }
            });
            for ty in parameters.chain(f.result.iter().filter(|_| sig.result == Role::Value)) {
                let mut callable = false;
                let mut erased_domain = false;
                let mut ty = ty.clone();
                crate::surface::walk::term(&mut ty, &mut |term| {
                    callable |= matches!(&*term.kind, TermKind::Pi { .. });
                    erased_domain |= matches!(&*term.kind, TermKind::Var(n)
                        if n.sort_symbol().is_some() || tauto_surface::bindings::is_library(n, "=") || checked.props.contains(n));
                });
                if callable && erased_domain {
                    affected.insert(name.clone());
                }
            }
        }
        if !std.of(name).is_some_and(|n| mapped_fn(n).is_some()) {
            let mut stmt = Stmt::Fn(f.clone());
            crate::surface::walk::stmt(&mut stmt, &mut |t| {
                if let TermKind::Var(n) = &*t.kind {
                    refs.insert(n.clone());
                }
                if let TermKind::App {
                    function,
                    arguments,
                } = &*t.kind
                    && matches!(&*function.kind, TermKind::Var(n) if n == name)
                    && let Some(sig) = checked.signatures.get(name)
                    && arguments.len() == sig.params.len()
                    && arguments
                        .iter()
                        .zip(&sig.params)
                        .any(|(a, r)| *r == Role::Type && !passes_type_unchanged(a))
                {
                    affected.insert(name.clone());
                }
            });
        }
        dependencies.insert(name.clone(), refs);
    }
    let place_fn = |name: &Name, f: &FnDecl| {
        let mut hit = place_families.contains(name);
        let mut stmt = Stmt::Fn(f.clone());
        crate::surface::walk::stmt(&mut stmt, &mut |t| {
            if let TermKind::Var(n) = &*t.kind {
                hit |= place_families.contains(n);
            }
        });
        for ty in f
            .generic_parameters()
            .iter()
            .map(|(_, ty)| ty)
            .chain(f.param_types.iter().flatten())
            .chain(f.result.iter())
        {
            hit |= crate::check::free_vars(ty)
                .iter()
                .any(|n| place_families.contains(n));
        }
        hit
    };
    loop {
        let before = affected.len();
        for (name, refs) in &dependencies {
            if refs.iter().any(|n| affected.contains(n))
                && functions.get(name).is_none_or(|(_, f)| !place_fn(name, f))
            {
                affected.insert(name.clone());
            }
        }
        let opaque_contracts: HashSet<_> = contracts
            .iter()
            .filter(|(name, _)| affected.contains(*name))
            .flat_map(|(_, ids)| ids.iter().copied())
            .collect();
        for (name, ids) in &contracts {
            if ids.iter().any(|id| opaque_contracts.contains(id)) {
                affected.insert(name.clone());
            }
        }
        if before == affected.len() {
            break;
        }
    }
    let mut seeds: Vec<_> = functions
        .iter()
        .filter(|(n, (p, _))| {
            affected.contains(*n)
                && (root_paths.contains(&crate::program::canonical_path(p))
                    || requested.contains(*n))
                && !checked.runtime.contains(*n)
                && !reads_state_family(&functions[*n].1)
                && checked
                    .signatures
                    .get(*n)
                    .is_some_and(|s| s.result == Role::Value)
        })
        .map(|(n, _)| n.clone())
        .collect();
    seeds.sort_by(|a, b| a.as_str().cmp(b.as_str()).then(a.cmp(b)));
    // Generated proof records need no runtime representation unless a checked
    // executable function reaches them. Only source data declarations can
    // require a representation independently of those functions.
    if seeds.is_empty()
        && !constrained
            .iter()
            .any(|name| declarations.contains_key(name))
    {
        return Ok(None);
    }
    let mut reachable = seeds.clone();
    let mut seen = HashSet::new();
    let mut computations = false;
    while let Some(name) = reachable.pop() {
        if !seen.insert(name.clone()) {
            continue;
        }
        if let Some((_, f)) = functions.get(&name) {
            computations |= f.effects.as_ref().is_some_and(|row| !row.is_empty());
            let mut body = f.body.clone();
            crate::surface::walk::term(&mut body, &mut |t| {
                computations |= matches!(
                    &*t.kind,
                    TermKind::Handle { .. } | TermKind::Perform { .. }
                ) || matches!(&*t.kind, TermKind::Block(stmts) if stmts.iter().any(|s| matches!(s, Stmt::Var { .. })));
            });
        }
        if let Some(deps) = dependencies.get(&name) {
            reachable.extend(deps.iter().cloned());
        }
    }
    let site = seeds
        .iter()
        .filter(|name| root_paths.contains(&crate::program::canonical_path(&functions[*name].0)))
        .chain(seeds.iter())
        .map(|name| functions[name].1.span.start)
        .next();
    let mut e = Eraser {
        references: Default::default(),
        computations,
        effect_tags: BTreeMap::new(),
        native_effects: HashSet::new(),
        applications: calls::Applications::new(checked),
        checked,
        std,
        functions,
        emitted: HashSet::new(),
        definitions: Vec::new(),
        ctors: BTreeMap::new(),
        families: HashSet::new(),
        next: 0,
        names: BTreeMap::new(),
        opaque: BTreeMap::new(),
        exports: HashSet::new(),
        total: HashSet::new(),
        forbidden: HashSet::new(),
        declarations,
        constrained: constrained.clone(),
        bridges: BTreeMap::new(),
        active_bridges: HashSet::new(),
        templates,
    };
    for name in &seeds {
        e.function(name)?;
    }
    let mut wrappers = Vec::new();
    for name in &seeds {
        if let Some(w) = e.wrapper(name)? {
            wrappers.push(w);
        }
    }
    if computations {
        for effect in e.effect_tags.keys().cloned().collect::<Vec<_>>() {
            e.native_effect(&effect)?;
        }
    }
    let mut text = format!(
        "enum(shared) {VALUE} {{\n  {NAT}(nat)\n  {BOOL}(Bool)\n  TautoErasedI64#r0(i64)\n  TautoErasedText#r0(Text)\n  {ERASED}\n  {FUN}(nat, (List({VALUE})) -> {VALUE} ! {{div}})\n"
    );
    if computations {
        let _ = writeln!(
            text,
            "  {}(nat, List({VALUE}), {VALUE})\n  {}(nat, {VALUE})",
            computation::REQUEST,
            computation::HANDLER
        );
    }
    let mut ordered_ctors: Vec<_> = e.ctors.iter().collect();
    ordered_ctors.sort_by(|(a, _), (b, _)| a.as_str().cmp(b.as_str()).then(a.cmp(b)));
    for (name, (variant, fields)) in ordered_ctors {
        let _ = name;
        if *fields == 0 {
            let _ = writeln!(text, "  {variant}");
        } else {
            let _ = writeln!(text, "  {variant}({})", vec![VALUE; *fields].join(", "));
        }
    }
    text.push_str("}\n");
    text.push_str(&format!("\nfn TautoErasedGetNat#r0(v: {VALUE}): nat {{ match v {{ {NAT}(n) => n\n _ => extract_unreachable() }} }}\nfn TautoErasedGetBool#r0(v: {VALUE}): Bool {{ match v {{ {BOOL}(b) => b\n _ => extract_unreachable() }} }}"));
    text.push_str(&format!("\nfn TautoErasedGetI64#r0(v: {VALUE}): i64 {{ match v {{ TautoErasedI64#r0(n) => n\n _ => extract_unreachable() }} }}\nfn TautoErasedGetText#r0(v: {VALUE}): Text {{ match v {{ TautoErasedText#r0(t) => t\n _ => extract_unreachable() }} }}\n"));
    text.push_str(&runtime::definitions(computations));
    if computations {
        text.push_str(&computation::definitions());
        e.total
            .extend(computation::HELPERS.iter().map(|n| Name::from(*n)));
        e.forbidden
            .extend(computation::HELPERS.iter().map(|n| n.to_string()));
        e.forbidden
            .extend([computation::REQUEST.into(), computation::HANDLER.into()]);
    }
    e.total
        .extend(runtime::FUNCTIONS.iter().map(|name| Name::from(*name)));
    e.forbidden
        .extend(runtime::FUNCTIONS.iter().map(|name| name.to_string()));
    e.forbidden.insert(ERASED.into());
    e.total.extend([
        "TautoErasedGetI64#r0".into(),
        "TautoErasedGetText#r0".into(),
    ]);
    e.total.extend([
        "TautoErasedGetNat#r0".into(),
        "TautoErasedGetBool#r0".into(),
        "TautoErasedApply#r0".into(),
    ]);
    for (_, name) in &e.opaque {
        let _ = writeln!(text, "pub struct {name} {{ value: {VALUE} }}");
    }
    for d in &e.definitions {
        text.push_str(d);
        text.push('\n');
    }
    for w in wrappers {
        text.push_str(&w);
        text.push('\n');
    }
    e.forbidden.extend([
        VALUE.into(),
        NAT.into(),
        BOOL.into(),
        FUN.into(),
        "TautoErasedGetNat#r0".into(),
        "TautoErasedGetBool#r0".into(),
        "TautoErasedApply#r0".into(),
    ]);
    e.forbidden.extend(e.names.values().cloned());
    e.forbidden.extend(e.ctors.values().map(|(n, _)| n.clone()));
    e.forbidden.extend(e.opaque.values().cloned());
    e.forbidden.extend([
        "TautoErasedI64#r0".into(),
        "TautoErasedText#r0".into(),
        "TautoErasedGetI64#r0".into(),
        "TautoErasedGetText#r0".into(),
    ]);
    let (statements, generated, len) = e.references.statements(&text, at)?;
    let total = e
        .total
        .into_iter()
        .map(|name| {
            if let Name::Spelled(label) = &name {
                generated.get(label).cloned().unwrap_or(name)
            } else {
                name
            }
        })
        .collect();
    let protected = e
        .forbidden
        .into_iter()
        .filter_map(|label| generated.get(&label).cloned())
        .collect();
    Ok(Some(Lowered {
        text,
        at,
        len,
        site,
        statements,
        effects: e.effect_tags.keys().cloned().collect(),
        functions: e
            .emitted
            .into_iter()
            .filter(|n| affected.contains(n))
            .collect(),
        families: constrained,
        exports: e.exports,
        total,
        protected,
    }))
}

#[derive(Clone)]
enum Binding {
    Value,
    /// A parameter taken by `&` or `&mut`: assignments write through it, and
    /// a continuation that mentions it must capture the borrow, not a copy.
    Borrow {
        mutable: bool,
    },
    Mutable {
        ty: String,
        pack: String,
        unpack: String,
    },
    Erased,
}

#[derive(Clone, Default)]
struct Scope {
    bindings: HashMap<Name, Binding>,
}

impl Scope {
    fn contains(&self, name: &Name) -> bool {
        self.bindings.contains_key(name)
    }
    fn is_erased(&self, name: &Name) -> bool {
        matches!(self.bindings.get(name), Some(Binding::Erased))
    }
    fn insert(&mut self, name: Name) {
        self.bindings.insert(name, Binding::Value);
    }
    fn insert_borrow(&mut self, name: Name, mutable: bool) {
        self.bindings.insert(name, Binding::Borrow { mutable });
    }
    fn extend(&mut self, names: impl IntoIterator<Item = Name>) {
        for name in names {
            self.insert(name);
        }
    }
    fn erase_pattern(&mut self, pattern: &Pattern) {
        match pattern {
            Pattern::Bind { name: name, .. } => self.erase(name.clone()),
            Pattern::Ctor { args, .. } => {
                for arg in args {
                    self.erase_pattern(arg);
                }
            }
            _ => {}
        }
    }
    fn erase(&mut self, name: Name) {
        self.bindings.insert(name, Binding::Erased);
    }
}

struct Eraser<'a> {
    references: references::References,
    computations: bool,
    effect_tags: BTreeMap<Name, usize>,
    native_effects: HashSet<Name>,
    applications: calls::Applications,
    checked: &'a Checked,
    std: &'a StdNames,
    functions: BTreeMap<Name, (PathBuf, FnDecl)>,
    emitted: HashSet<Name>,
    definitions: Vec<String>,
    ctors: BTreeMap<Name, (String, usize)>,
    families: HashSet<Name>,
    next: usize,
    names: BTreeMap<Name, String>,
    opaque: BTreeMap<usize, String>,
    exports: HashSet<Name>,
    total: HashSet<Name>,
    forbidden: HashSet<String>,
    declarations: BTreeMap<Name, InductiveDecl>,
    constrained: HashSet<Name>,
    bridges: BTreeMap<String, (String, String)>,
    active_bridges: HashSet<Name>,
    templates: levels::Templates,
}

impl Eraser<'_> {
    fn fresh(&mut self, suffix: &str) -> String {
        self.next += 1;
        format!("TautoErased{suffix}{}#r0", self.next)
    }
    fn name(&mut self, name: &Name) -> String {
        if let Some(n) = self.names.get(name) {
            return n.clone();
        }
        let n = self.fresh("Fn");
        self.names.insert(name.into(), n.clone());
        n
    }
    fn ctor(&mut self, name: &Name) -> Result<String, Message> {
        if let Some((n, _)) = self.ctors.get(name) {
            return Ok(n.clone());
        }
        let (family, fam) = self
            .checked
            .families
            .iter()
            .find(|(_, f)| f.ctors.iter().any(|c| c == name))
            .ok_or_else(|| format!("dependent extraction: unknown constructor {name}"))?;
        self.families.insert(family.clone());
        let fields = self.checked.signatures[name].params[fam.params..]
            .iter()
            .filter(|r| **r == Role::Value)
            .count();
        let variant = self.fresh("Ctor");
        self.ctors.insert(name.into(), (variant.clone(), fields));
        Ok(variant)
    }
    fn function(&mut self, name: &Name) -> Result<String, Message> {
        let generated = self.name(name);
        if !self.emitted.insert(name.into()) {
            return Ok(generated);
        }
        if self.checked.ghosts.contains(name) {
            return Err(msg!("tauto-extract-ghost-fn-is-not-run", n = name.to_string()));
        }
        let (_, f) = self
            .functions
            .get(name)
            .cloned()
            .ok_or_else(|| format!("dependent extraction: no checked body for {name}"))?;
        let Stmt::Fn(mut f) = record_sugar(&self.checked.records, &Stmt::Fn(f)) else {
            unreachable!("record sugar preserves function declarations")
        };
        crate::surface::walk::strip_recursion_proofs(&mut f);
        let sig = &self.checked.signatures[name];
        let offset = self
            .arity(name)
            .checked_sub(f.params.len())
            .ok_or("dependent extraction: parameter roles")?;
        let mut locals = Scope::default();
        let mut params = Vec::new();
        for (name, role) in f.generics.iter().zip(sig.source_generic_roles(&f)) {
            if role == Role::Value {
                params.push(format!("{}: {VALUE}", self.symbol(name)));
                locals.insert(name.clone());
            } else {
                locals.erase(name.clone());
            }
        }
        // A `where` is a dictionary parameter after the generics (`inst@C0`), a
        // value the body passes on to what it calls.
        if f.where_.len() + f.generics.len() == offset {
            for (i, c) in f.where_.iter().enumerate() {
                let dict = Name::from(tauto_surface::surface::dictionary_name(c.class.as_str(), i));
                if sig.params.get(f.generics.len() + i) == Some(&Role::Value) {
                    params.push(format!("{}: {VALUE}", self.symbol(&dict)));
                    locals.insert(dict);
                }
            }
        }
        for (k, (n, role)) in f.params.iter().zip(&sig.params[offset..]).enumerate() {
            if *role == Role::Value {
                // A borrowed parameter stays a borrow: the lowered body assigns
                // through it, and its callers lend as the source does.
                let ty = match f.borrows.get(k).copied().flatten() {
                    Some(true) => {
                        locals.insert_borrow(n.clone(), true);
                        format!("&mut {VALUE}")
                    }
                    Some(false) => {
                        locals.insert_borrow(n.clone(), false);
                        format!("&{VALUE}")
                    }
                    None => {
                        locals.insert(n.clone());
                        VALUE.to_string()
                    }
                };
                params.push(format!("{}: {ty}", self.symbol(n)));
            } else {
                locals.erase(n.clone());
            }
        }
        let mut mapped_body = None;
        // A function with effects keeps its declared body: what it performs
        // is a request in the checked value, which the operator of Nib that
        // the template writes would perform outside it. So does a function
        // whose template calls a function of the standard library, which is
        // lowered here and is not in the program under that name.
        if f.effects.as_ref().is_none_or(|row| row.is_empty())
            && let Some(template) = self.std.of(name).and_then(mapped_fn)
            && template_declarations(self.std, template)?.is_empty()
            && let Some(types) = self.checked.boundary_types.get(name).cloned()
            && types.len() == sig.params.len() + 1
        {
            let mut native = Vec::new();
            let mut supported = true;
            for (k, n) in f.params.iter().enumerate() {
                if sig.params[offset + k] != Role::Value {
                    continue;
                }
                match types[offset + k].as_ref() {
                    // A function argument cannot be passed to the native
                    // body: it is a checked function, which Nib may not
                    // treat as pure. The declaration's own body is lowered.
                    Some(info) if matches!(&*info.ty.kind, TermKind::Pi { .. }) => {
                        supported = false;
                        break;
                    }
                    Some(info) => match self.boundary(info)? {
                        Some((_, _, unpack)) => native.push(unpack.replace("$v", &self.symbol(n))),
                        None => {
                            supported = false;
                            break;
                        }
                    },
                    None => {
                        supported = false;
                        break;
                    }
                }
            }
            if supported
                && let Some(Some(info)) = types.last()
                && let Some((_, pack, _)) = self.boundary(info)?
            {
                mapped_body = Some(pack.replace("$v", &format!("({})", fill(template, &native))));
            }
        }
        let body = match mapped_body {
            Some(body) => body,
            None => self.expr(&f.body, &locals)?,
        };
        self.definitions.push(format!(
            "fn {generated}({}): {VALUE} {{ {body} }}\n",
            params.join(", ")
        ));
        self.total.insert(generated.clone().into());
        Ok(generated)
    }
    fn expr(&mut self, t: &SurfaceTerm, locals: &Scope) -> Result<String, Message> {
        if self.computations {
            self.computation(t, locals)
        } else {
            self.expr_value(t, locals)
        }
    }
    fn expr_value(&mut self, t: &SurfaceTerm, locals: &Scope) -> Result<String, Message> {
        // The surface unit is the reader's `Star`; the checked value is the
        // prelude's `Star`, by its library name.
        if is_unit(t) {
            return self.global(
                &crate::bindings::library_name("Star"),
                &[],
                locals,
                t,
                false,
            );
        }
        match &*t.kind {
            // The kernel reads `&A` as `A`: a shared borrow passes the value.
            TermKind::Borrow {
                mutable: false,
                term,..
            } => self.expr(term, locals),
            // A numeral the kernel read at a fixed width (`0` at `SInt(64)`
            // is `SInt::mk64(0, Refl)`) is that width's word.
            TermKind::Nat(n) => match self.width_reading(t.id(), None) {
                Some(mk) if crate::extract::width_literal(self.std.of(&mk)) => {
                    self.width_numeral(&mk, n)
                }
                _ => match self.int_reading(t.id()) {
                    // A numeral read as an `Int` is `IntOfNat` of it.
                    Some(ctor) => self.call(&ctor, &[format!("{NAT}({n})")]),
                    None => Ok(format!("{NAT}({n})")),
                },
            },
            TermKind::Bool(b) => Ok(format!("{BOOL}({b})")),
            TermKind::Text(t) => Ok(format!("TautoErasedText#r0({})", text_literal(t))),
            TermKind::Var(n) if locals.is_erased(n) => Ok(ERASED.into()),
            TermKind::Var(n) if locals.contains(n) => Ok(self.symbol(n)),
            TermKind::Var(n) => self.global(n, &[], locals, t, false),
            TermKind::App {
                function,
                arguments,
            } => {
                if let TermKind::Var(n) = &*function.kind
                    && !locals.contains(n)
                {
                    if tauto_surface::bindings::is_library(n, "recursor") {
                        if let Some(r) = self.recursor_application(function, &[arguments], locals)? {
                            return Ok(r);
                        }
                    }
                    return self.global(n, arguments, locals, t, true);
                }
                if let TermKind::App {
                    function: inner,
                    arguments: first,
                } = &*function.kind
                    && let Some(r) = self.recursor_application(inner, &[first, arguments], locals)?
                {
                    return Ok(r);
                }
                let f = self.expr(function, locals)?;
                let callee = match &*function.kind {
                    TermKind::Var(name) => Some(name),
                    _ => None,
                };
                let inserted = self
                    .inserted(
                        t.id(),
                        crate::extract::explicit_args(arguments).len(),
                        callee,
                    )?
                    .unwrap_or_default();
                let mut args = Vec::new();
                for arg in inserted.iter().chain(arguments) {
                    args.push(self.expr(arg, locals)?);
                }
                Ok(format!("TautoErasedApply#r0({f}, [{}])", args.join(", ")))
            }
            TermKind::Pi { .. } => Ok(ERASED.into()),
            TermKind::Borrow { mutable, term, .. } => {
                let inner = self.expr(term, locals)?;
                Ok(format!("&{}{inner}", if *mutable { "mut " } else { "" }))
            }
            TermKind::Ascribe { term, .. } => {
                let value = self.expr(term, locals)?;
                self.ascribed(t.id(), value)
            }
            TermKind::Tagged { term, .. } => self.expr(term, locals),
            TermKind::BorrowLam { lam, .. } => self.expr(lam, locals),
            TermKind::Lam { params, body, .. } => {
                let keep = params.clone();
                let mut inner = locals.clone();
                inner.extend(keep.iter().cloned());
                let b = self.expr(body, &inner)?;
                self.closure_in(&keep, &b, &inner)
            }
            TermKind::Block(stmts) => {
                let mut inner = locals.clone();
                let mut out = Vec::new();
                let mut ends_in_assign = false;
                for s in stmts {
                    match s {
                        Stmt::Var { name, value, .. } => {
                            let v = self.expr(value, &inner)?;
                            out.push(format!("var {}: {VALUE} := {v}", self.symbol(name)));
                            inner.insert(name.clone());
                        }
                        Stmt::Let {
                            name, ty, value, ..
                        } => {
                            if ty.as_ref().is_some_and(|t| self.prop(t)) {
                                inner.erase(name.clone());
                                continue;
                            }
                            let v = self.expr(value, &inner)?;
                            out.push(format!("let {}: {VALUE} := {v}", self.symbol(name)));
                            inner.insert(name.clone());
                        }
                        Stmt::Expr(e) => out.push(self.expr(e, &inner)?),
                        // `*v := e` of a borrowed parameter, kept as written.
                        Stmt::Assign {
                            name,
                            place: None,
                            value,
                            deref,
                        } if inner.contains(name) => {
                            let v = self.expr(value, &inner)?;
                            let star = if deref.is_some() { "*" } else { "" };
                            out.push(format!("{star}{} := {v}", self.symbol(name)));
                            ends_in_assign = true;
                            continue;
                        }
                        _ => return Err("dependent extraction: unsupported block statement".into()),
                    }
                    ends_in_assign = false;
                }
                // The block's value is `Star` when it ends in an assignment.
                if ends_in_assign {
                    out.push(self.global(
                        &crate::bindings::library_name("Star"),
                        &[],
                        &inner,
                        t,
                        false,
                    )?);
                }
                Ok(format!("{{\n{}\n}}", out.join("\n")))
            }
            TermKind::Match {
                scrutinee, arms, ..
            } => self.matching(scrutinee, arms, locals),
            TermKind::If {
                condition,
                then,
                otherwise: Some(otherwise),
            } => {
                let c = self.expr(condition, locals)?;
                let a = self.expr(then, locals)?;
                let b = self.expr(otherwise, locals)?;
                Ok(format!(
                    "if TautoErasedGetBool#r0({c}) {{ {a} }} else {{ {b} }}"
                ))
            }
            TermKind::Field { base, name } => {
                let mut owners: Vec<_> = self
                    .checked
                    .records
                    .iter()
                    .filter(|(_, (_, ns))| ns.iter().any(|field| field.as_str() == name))
                    .map(|(f, (c, ns))| (f.clone(), c.clone(), ns.clone()))
                    .collect();
                owners.sort();
                let mut arms = Vec::new();
                let value = self.expr(base, locals)?;
                for (family, ctor, names) in owners {
                    if self.checked.families[&family].prop {
                        continue;
                    }
                    if self.std.of(&family) == Some("SInt") && name == "val" {
                        let (_, pack, _) = self.integer_bridge()?;
                        arms.push(format!(
                            "TautoErasedI64#r0(selected) => {}",
                            pack.replace("$v", "extract_i64_int(selected)")
                        ));
                        continue;
                    }
                    if self.std.of(&family) == Some("SInt") {
                        arms.push(format!("TautoErasedI64#r0(_) => {ERASED}"));
                        continue;
                    }
                    let sig = &self.checked.signatures[&ctor];
                    let skip = self.checked.families[&family].params;
                    let fields: Vec<_> = names
                        .iter()
                        .zip(&sig.params[skip..])
                        .filter(|(_, r)| **r == Role::Value)
                        .map(|(n, _)| if n.as_str() == name { "selected" } else { "_" })
                        .collect();
                    let result = if fields.contains(&"selected") {
                        "selected"
                    } else {
                        ERASED
                    };
                    let c = self.ctor(&ctor)?;
                    let pattern = if fields.is_empty() {
                        c
                    } else {
                        format!("{c}({})", fields.join(", "))
                    };
                    arms.push(format!("{pattern} => {result}"));
                }
                arms.push(format!("{ERASED} => {ERASED}"));
                arms.push("_ => extract_unreachable()".into());
                Ok(format!("match ({value}) {{\n{}\n}}", arms.join("\n")))
            }
            _ => Err(msg!(
                "tauto-extract-dependent-unsupported-term",
                term = unsupported_term(t)
            )),
        }
    }
}

impl Eraser<'_> {
    /// `(e: T)` with `e` lowered to `value`: the members the checker took out
    /// of `e`'s product (`Checked::ascription_sites`), put together in the
    /// order `T` writes them. Labels are not values here, so an ascription
    /// the checker left without a site is the value as it is.
    fn ascribed(
        &mut self,
        occurrence: crate::surface::TermId,
        value: String,
    ) -> Result<String, Message> {
        let Some(site) = self
            .checked
            .ascription_sites
            .iter()
            .find(|site| site.occurrence == occurrence)
        else {
            return Ok(value);
        };
        let (members, taken) = (site.members, site.taken.clone());
        if members < 2 && taken.iter().all(|i| *i == 0) && taken.len() == 1 {
            return Ok(value);
        }
        let pair = self.ctor(&crate::bindings::library_name("Pair::Mk"))?;
        let held = self.fresh("Ascribed");
        let half = |of: &str, first: bool| {
            let pattern = if first { "selected, _" } else { "_, selected" };
            format!(
                "match ({of}) {{\n{pair}({pattern}) => selected\n{ERASED} => {ERASED}\n_ => extract_unreachable()\n}}"
            )
        };
        let member = |i: usize| {
            let mut at = held.clone();
            for _ in 0..i {
                at = half(&at, false);
            }
            if i + 1 < members { half(&at, true) } else { at }
        };
        let mut parts: Vec<String> = taken.iter().map(|i| member(*i)).collect();
        let mut built = parts.pop().expect("one or more members");
        while let Some(first) = parts.pop() {
            built = format!("{pair}({first}, {built})");
        }
        Ok(format!("{{\nlet {held}: {VALUE} := {value}\n{built}\n}}"))
    }
}

/// The term an extraction cannot lower, named by its kind (`describe` shows
/// only the kinds it can print as `…`), with the printed form when it has one.
fn unsupported_term(t: &SurfaceTerm) -> String {
    let debug = format!("{:?}", t.kind);
    let kind = debug
        .split(|c: char| !c.is_alphanumeric())
        .next()
        .unwrap_or("");
    let shown = show(t);
    if shown == "…" {
        format!("({kind})")
    } else {
        format!("{shown} ({kind})")
    }
}

/// A type argument that is only a name: `T`, or the implicit arguments written by name
/// (`f(<T: T>, …)`) when each value is a name. A call of a function from itself that passes its own
/// type parameters on does not change the instantiation.
fn passes_type_unchanged(a: &SurfaceTerm) -> bool {
    match &*a.kind {
        TermKind::Var(_) => true,
        TermKind::Record { fields, .. } if is_named_implicits(a) => fields
            .iter()
            .all(|(_, v)| matches!(&*v.kind, TermKind::Var(_))),
        _ => false,
    }
}
