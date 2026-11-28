//! What extraction (`tauto::extract`, `docs/design/self-host.md`「Extraction」) needs from the
//! kernel: for every declaration that checked, which of its parameters are
//! types, which are proofs and which are values, and for every inductive
//! family whether it is a proposition. Extraction keeps the values only.
//!
//! Nothing here decides what is accepted: it reads the types the kernel has
//! already checked.

use crate::surface::Name;
use std::collections::{HashMap, HashSet};
use std::path::PathBuf;

use super::{Ctx, FileEntry, Kernel, Sort, T, Verdict, sort_of};
use crate::surface::TermKind;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Role {
    /// A type, or a function that returns one: a generic in Nib.
    Type,
    /// A proof: erased.
    Proof,
    /// Data: kept.
    Value,
}

/// The flattened telescope of a declaration's type and its implicit prefix.
/// `Checked::arities` separates declared parameters from a returned function's
/// parameters.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Signature {
    pub params: Vec<Role>,
    pub implicit: usize,
    /// The names the parameters are written under in `f(<x: v>)`, one for
    /// each parameter of the telescope.
    pub names: Vec<String>,
    pub result: Role,
}

impl Signature {
    /// Roles in the source generic telescope. Effect elaboration removes an
    /// active row binder and puts its operation/answer pair after the remaining
    /// generics, so source positions are not core telescope positions.
    pub fn source_generic_roles(&self, function: &crate::surface::FnDecl) -> Vec<Role> {
        let active_rows: HashSet<_> = function
            .effects
            .iter()
            .flatten()
            .filter_map(|entry| entry.row_variable())
            .collect();
        let mut slot = 0;
        function
            .generics
            .iter()
            .map(|name| {
                if active_rows.contains(name) {
                    Role::Type
                } else {
                    let role = self
                        .params
                        .get(slot)
                        .copied()
                        .expect("checked generic telescope slot");
                    slot += 1;
                    role
                }
            })
            .collect()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Family {
    pub prop: bool,
    /// A field is a proposition or a predicate (`R: (A, A) -> Prop`), a type
    /// and no value: the family carries proofs and is not extracted.
    pub predicate: bool,
    pub params: usize,
    pub indices: usize,
    pub ctors: Vec<Name>,
}

/// A selected constructor at an expression head or an arm pattern. A pattern
/// uses its body occurrence; an expression uses its head occurrence. Cloned
/// occurrences retain the selection even when their positions change.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CtorSite {
    pub expression: bool,
    pub occurrence: crate::surface::TermId,
    pub span: tauto_parol::Span,
    pub written: Name,
    pub resolved: Name,
}

/// The record family selected by checking a source field projection.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FieldSite {
    pub occurrence: crate::surface::TermId,
    pub span: tauto_parol::Span,
    pub family: Name,
}

/// The members a source ascription `(e: T)` takes out of a product: `e`'s type
/// is a product of `members` members (`Pair` nested to the right), and the
/// value is the members at `taken`, in that order, put together as a product.
/// An ascription that leaves the value as it is has no site.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AscriptionSite {
    pub occurrence: crate::surface::TermId,
    pub span: tauto_parol::Span,
    pub members: usize,
    pub taken: Vec<usize>,
}

/// Implicit slots inserted into a source application by elaboration.
#[derive(Debug, Clone, PartialEq)]
pub struct ApplicationSite {
    pub occurrence: crate::surface::TermId,
    pub span: tauto_parol::Span,
    pub callee: Name,
    pub written: usize,
    pub omitted: usize,
    /// Elaborated values of the inserted prefix, before the call is lowered.
    pub arguments: Vec<T>,
}

/// A closed value type at an executable boundary. Equal identities were
/// compared by the core's conversion, not by the spelling of source types.
#[derive(Debug, Clone)]
pub struct BoundaryType {
    pub id: usize,
    pub ty: T,
    pub arguments: Vec<BoundaryType>,
}

pub struct Checked {
    /// Declared parameter counts, excluding parameters of a returned function.
    pub arities: HashMap<Name, usize>,
    /// Declared parameters followed by the entire result type. Open and erased
    /// types have no executable boundary.
    pub boundary_types: HashMap<Name, Vec<Option<BoundaryType>>>,
    /// Checked operation parameters followed by their result.
    pub effect_types: HashMap<Name, Vec<Option<BoundaryType>>>,
    pub effect_resumes: HashMap<Name, Option<String>>,
    pub local_types: HashMap<Name, BoundaryType>,
    /// Executable declarations excluded from the proof environment.
    pub runtime: HashSet<Name>,
    /// The `ghost fn`s: read by the kernel, never extracted, and refused where executable code
    /// reaches them.
    pub ghosts: HashSet<Name>,
    pub files: Vec<PathBuf>,
    pub entries: Vec<FileEntry>,
    pub signatures: HashMap<Name, Signature>,
    /// Core-only operation/answer slots inserted for an active effect row.
    pub row_parameter_slots: HashMap<Name, std::ops::Range<usize>>,
    pub families: HashMap<Name, Family>,
    /// The declarations whose type ends in `Prop`: propositions and the
    /// families and definitions that make them.
    pub props: HashSet<Name>,
    pub records: super::sugar::Records,
    /// The classes (`check/classes.rs`): a `where` on one of them is a
    /// parameter of the function, not written in the extracted program.
    pub classes: HashSet<Name>,
    pub class_members: HashMap<Name, Name>,
    /// Dictionary declarations before erasure, with the source declaration they replace.
    pub class_expansions: Vec<(crate::surface::Stmt, Vec<crate::surface::Stmt>)>,
    /// Instance implementations indexed by class, type head, and member label.
    pub instance_methods: HashMap<(Name, Name, String), Name>,
    /// The declarations a decidable equality generated, by the family that lists them.
    pub derived: Vec<(Name, Vec<crate::surface::Stmt>)>,
    pub ctor_sites: Vec<CtorSite>,
    pub field_sites: Vec<FieldSite>,
    pub ascription_sites: Vec<AscriptionSite>,
    pub application_sites: Vec<ApplicationSite>,
    /// For each global, the positions of its kernel signature that the reading of
    /// `&` added (`tauto::read::lend`), which [`Checked::signatures`] leaves out.
    pub lent_positions: HashMap<Name, Vec<usize>>,
    /// `application_sites` by occurrence, built on first use (see [`Checked::sites_at`]).
    site_index: std::sync::OnceLock<HashMap<crate::surface::TermId, Vec<usize>>>,
    /// Each constructor with the family that lists it, built on first use
    /// (see [`Checked::family_of_ctor`]).
    ctor_index: std::sync::OnceLock<HashMap<Name, Name>>,
    /// Each record constructor with its record family, built on first use
    /// (see [`Checked::record_of_ctor`]).
    record_index: std::sync::OnceLock<HashMap<Name, Name>>,
}

impl Checked {
    /// The application sites of `occurrence`, in the order they were recorded.
    /// Extraction asks for the sites of each call it writes, so they are found
    /// by occurrence instead of by a scan of every site of the program.
    pub fn sites_at(
        &self,
        occurrence: crate::surface::TermId,
    ) -> impl Iterator<Item = &ApplicationSite> {
        let index = self.site_index.get_or_init(|| {
            let mut index: HashMap<crate::surface::TermId, Vec<usize>> = HashMap::new();
            for (i, site) in self.application_sites.iter().enumerate() {
                index.entry(site.occurrence).or_default().push(i);
            }
            index
        });
        index
            .get(&occurrence)
            .into_iter()
            .flatten()
            .map(|&i| &self.application_sites[i])
    }

    /// The family that lists `ctor` as a constructor, with its name.
    pub fn family_of_ctor(&self, ctor: &Name) -> Option<(&Name, &Family)> {
        let index = self.ctor_index.get_or_init(|| {
            let mut index = HashMap::new();
            for (name, family) in &self.families {
                for c in &family.ctors {
                    index.entry(c.clone()).or_insert_with(|| name.clone());
                }
            }
            index
        });
        let name = index.get(ctor)?;
        self.families.get_key_value(name)
    }

    /// The record family whose constructor is `ctor`, with the constructor and the field names
    /// `records` holds for it.
    pub fn record_of_ctor(&self, ctor: &Name) -> Option<(&Name, &(Name, Vec<Name>))> {
        let index = self.record_index.get_or_init(|| {
            let mut index = HashMap::new();
            for (family, (c, _)) in &self.records {
                index.entry(c.clone()).or_insert_with(|| family.clone());
            }
            index
        });
        self.records.get_key_value(index.get(ctor)?)
    }

    /// Whether `name` is a constructor of some family.
    pub fn is_ctor(&self, name: &Name) -> bool {
        self.family_of_ctor(name).is_some()
    }

    /// The role telescope of a source call, without compiler-inserted row
    /// evidence. Core elaborated calls continue to use `signatures` directly.
    pub fn source_call_signature(&self, name: &Name) -> Option<Signature> {
        let mut signature = self.signatures.get(name)?.clone();
        if let Some(slots) = self.row_parameter_slots.get(name) {
            signature.params.drain(slots.clone());
            if slots.end <= signature.names.len() {
                signature.names.drain(slots.clone());
            }
            signature.implicit = signature.implicit.saturating_sub(slots.len());
        }
        Some(signature)
    }
}

pub fn checked_entries(
    mut kernel: Kernel,
    files: Vec<PathBuf>,
    out: Vec<FileEntry>,
    prelude_names: Vec<Name>,
) -> Checked {
    let mut signatures = HashMap::new();
    let mut row_parameter_slots = HashMap::new();
    let mut lent_removed: HashMap<Name, Vec<usize>> = HashMap::new();
    let mut families = HashMap::new();
    let mut props = HashSet::new();
    // What a decidable equality generated checked when it was made.
    let derived: Vec<Name> = kernel
        .derived
        .iter()
        .flat_map(|(_, stmts)| stmts.iter().filter_map(super::declared_name))
        .collect();
    let names = prelude_names
        .iter()
        .cloned()
        .chain(derived.iter().cloned())
        .chain(out.iter().map(|e| e.entry.name.clone()))
        .collect::<Vec<_>>();
    let checked: HashSet<&Name> = prelude_names
        .iter()
        .chain(&derived)
        .chain(
            out.iter()
                .filter(|e| matches!(e.entry.verdict, Verdict::Checked { .. }))
                .map(|e| &e.entry.name),
        )
        .collect();
    for name in names {
        if !checked.contains(&name) {
            continue;
        }
        if let Some(ty) = kernel.globals.get(&name).map(|g| g.ty.clone())
            && kernel.final_sort(&ty) == Some(Sort::Prop)
        {
            props.insert(name.clone());
        }
        if let Some(ind) = kernel.inds.get(&name).cloned() {
            let Some(ty) = kernel.globals.get(&name).map(|g| g.ty.clone()) else {
                continue;
            };
            let prop = kernel.final_sort(&ty) == Some(Sort::Prop);
            let mut predicate = false;
            for c in &ind.ctors {
                if let Some(cty) = kernel.globals.get(&c.name).map(|g| g.ty.clone()) {
                    predicate |= kernel.has_predicate_field(&cty, ind.params.len());
                    let mut sig = kernel.signature_of(&cty);
                    sig.implicit = ind.params.len() + c.implicit;
                    signatures.insert(c.name.clone(), sig);
                }
            }
            families.insert(
                name.clone(),
                Family {
                    prop,
                    predicate,
                    params: ind.params.len(),
                    indices: ind.indices,
                    ctors: ind.ctors.iter().map(|c| c.name.clone()).collect(),
                },
            );
            continue;
        }
        if let Some(g) = kernel.globals.get(&name) {
            let (ty, implicit) = (g.ty.clone(), g.implicit);
            let mut sig = kernel.signature_of(&ty);
            sig.implicit = implicit + super::implicit::dict_count(&ty, implicit);
            // The parameters a row variable is read as are not written.
            let row_params = kernel.effects.row_params(&name);
            sig.implicit += row_params;
            let removed = without_lent(&mut sig);
            if row_params > 0 {
                // After the generics and the records of a `where`
                // (`effects.rs`), less the lent ones before them.
                let at = implicit + super::implicit::dict_count(&ty, implicit);
                let at = at - removed.iter().filter(|p| **p < at).count();
                row_parameter_slots.insert(name.clone(), at..at + row_params);
            }
            if !removed.is_empty() {
                lent_removed.insert(name.clone(), removed);
            }
            signatures.insert(name, sig);
        }
    }
    let mut boundary_types = HashMap::new();
    let mut effect_types = HashMap::new();
    {
        let mut identities = Vec::new();
        let mut names: Vec<_> = signatures.keys().cloned().collect();
        names.sort_by(|a, b| a.as_str().cmp(b.as_str()).then(a.cmp(b)));
        for name in names {
            if kernel.ctors.contains_key(&name) || kernel.recs.contains_key(&name) {
                continue;
            }
            if let Some(g) = kernel.globals.get(&name)
                && g.value.is_some()
            {
                let mut ty = g.ty.clone();
                let arity = g.params;
                if kernel.effects.fns.contains_key(&name) {
                    // Effect checking uses Comp in the result. The executable
                    // boundary carries the value produced by that computation.
                    fn result_value(ty: &mut T) {
                        match std::sync::Arc::make_mut(&mut ty.kind) {
                            TermKind::Pi { result, .. } => result_value(result),
                            TermKind::App {
                                function,
                                arguments,
                            } if matches!(&*function.kind, TermKind::Var(n) if tauto_surface::bindings::is_library(n, "Comp"))
                                && arguments.len() == 3 =>
                            {
                                *ty = arguments[2].clone()
                            }
                            _ => {}
                        }
                    }
                    result_value(&mut ty);
                }
                boundary_types.insert(name, kernel.boundary_types_of(&ty, arity, &mut identities));
            }
        }
        let mut effects: Vec<_> = kernel.effects.sigs.keys().cloned().collect();
        effects.sort_by(|a, b| a.as_str().cmp(b.as_str()).then(a.cmp(b)));
        for name in effects {
            if kernel.effects.has_type_params(&name) {
                continue;
            }
            let Some(g) = kernel.globals.get(&super::effects::args_name(&name)) else {
                continue;
            };
            let mut ty = g.ty.clone();
            let arity = kernel.effects.sigs[&name];
            let Some(result) = kernel.effects.results.get(&name).cloned() else {
                continue;
            };
            let mut end = &mut ty;
            loop {
                if matches!(&*end.kind, TermKind::Pi { .. }) {
                    let TermKind::Pi { result, .. } = std::sync::Arc::make_mut(&mut end.kind)
                    else {
                        unreachable!()
                    };
                    end = result;
                } else {
                    *end = result;
                    break;
                }
            }
            effect_types.insert(
                name,
                kernel.boundary_types_of(&ty, Some(arity), &mut identities),
            );
        }
    }
    let arities = signatures
        .keys()
        .filter_map(|name| {
            kernel
                .globals
                .get(name)
                .and_then(|g| g.params)
                .map(|arity| (name.clone(), arity - lent_removed.get(name).map_or(0, Vec::len)))
        })
        .collect();
    let local_types = kernel
        .effects
        .locals
        .iter()
        .filter_map(|(name, operation)| {
            effect_types
                .get(operation)
                .and_then(|types| types.last())
                .and_then(|ty| ty.clone())
                .map(|ty| (name.clone(), ty))
        })
        .collect();
    // Each global whose signature the reading of `&` grew: its length then, and the
    // positions it added.
    let mut lent_full: HashMap<Name, (usize, Vec<usize>)> = lent_removed
        .iter()
        .filter_map(|(n, p)| Some((n.clone(), (signatures.get(n)?.params.len() + p.len(), p.clone()))))
        .collect();
    let mut class_expansions = std::mem::take(&mut kernel.class_expansions);
    // The record of a lending class takes its lent type and holds its `lend@K`:
    // a call of its constructor written out passes both.
    for (source, expansion) in &class_expansions {
        for s in std::iter::once(source).chain(expansion.iter()) {
            lent_record_fields(s, &mut lent_full);
        }
    }
    for (source, expansion) in &mut class_expansions {
        kernel.resolve_statements(std::slice::from_mut(source));
        kernel.resolve_statements(expansion);
        unlent_statements(source, &lent_full);
        expansion.iter_mut().for_each(|s| unlent_statements(s, &lent_full));
        // The projection of a `lend@K` the record does not hold.
        expansion.retain(|s| {
            !matches!(s, crate::surface::Stmt::Fn(f)
                if f.name.as_str().rsplit("::").next().is_some_and(|m| m.starts_with("lend@") && m.matches('@').count() == 1))
        });
    }
    Checked {
        class_expansions,
        local_types,
        arities,
        boundary_types,
        effect_types,
        effect_resumes: (*kernel.effects.resumes).clone(),
        runtime: HashSet::new(),
        ghosts: HashSet::new(),
        files,
        entries: out,
        signatures,
        row_parameter_slots,
        families,
        props,
        records: kernel.records(),
        derived: std::mem::take(&mut kernel.derived),
        classes: kernel.classes.class_names(),
        ctor_sites: std::mem::take(&mut kernel.ctor_sites),
        field_sites: std::mem::take(&mut kernel.field_sites),
        ascription_sites: std::mem::take(&mut kernel.ascription_sites),
        class_members: (*kernel.classes.member_owners).clone(),
        instance_methods: kernel
            .classes
            .direct_members
            .iter()
            .filter_map(|((member, head), target)| {
                Some((
                    (
                        kernel.classes.member_owners.get(member)?.clone(),
                        head.clone(),
                        kernel.classes.member_labels.get(member)?.clone(),
                    ),
                    target.clone(),
                ))
            })
            .collect(),
        lent_positions: lent_removed.clone(),
        application_sites: std::mem::take(&mut kernel.application_sites)
            .into_iter()
            .map(|mut site| {
                // The arguments the reading of `&` added are not written in the source.
                if let Some(removed) = lent_removed.get(&site.callee) {
                    let before = site.arguments.len();
                    site.arguments = std::mem::take(&mut site.arguments)
                        .into_iter()
                        .enumerate()
                        .filter(|(i, _)| !removed.contains(i))
                        .map(|(_, a)| a)
                        .collect();
                    site.omitted = site.omitted.saturating_sub(before - site.arguments.len());
                    // A call the kernel wrote out (a class expansion) wrote them too.
                    let written = removed
                        .iter()
                        .filter(|i| **i >= before && **i < before + site.written)
                        .count();
                    site.written -= written;
                }
                site
            })
            .collect(),
        site_index: std::sync::OnceLock::new(),
        ctor_index: std::sync::OnceLock::new(),
        record_index: std::sync::OnceLock::new(),
    }
}

impl Kernel {
    fn boundary_types_of(
        &mut self,
        ty: &T,
        arity: Option<usize>,
        identities: &mut Vec<T>,
    ) -> Vec<Option<BoundaryType>> {
        let mut ctx: Ctx = Vec::new();
        let mut out = Vec::new();
        let mut t = ty.clone();
        loop {
            let w = self.whnf(&ctx, &t);
            if arity == Some(out.len()) {
                out.push(self.closed_boundary_type(&ctx, &w, identities));
                return out;
            }
            let TermKind::Pi { params, result, .. } = &*w.kind else {
                out.push(self.closed_boundary_type(&ctx, &w, identities));
                return out;
            };
            let (name, domain) = &params[0];
            out.push(self.closed_boundary_type(&ctx, domain, identities));
            ctx.push((name.clone().unwrap_or_else(|| "_".into()), domain.clone()));
            t = if params.len() == 1 {
                (**result).clone()
            } else {
                T::new(
                    TermKind::Pi {
                        params: params[1..].to_vec(),
                        result: result.clone(),
                        effects: None,
                        unused: Vec::new(),
                    },
                    w.span,
                )
            };
        }
    }

    fn closed_boundary_type(
        &mut self,
        ctx: &Ctx,
        ty: &T,
        identities: &mut Vec<T>,
    ) -> Option<BoundaryType> {
        if ctx.iter().any(|(n, _)| super::occurs(ty, n)) || self.role(ctx, ty) != Role::Value {
            return None;
        }
        // The types met so far are pairwise not convertible (a type is added only when none is),
        // so at most one is convertible to `ty`: a type that is the same term is that one, found
        // without asking the checker about each of them. Only a type that is not is compared with
        // each (`TAUTO_VERIFY_IDENTITIES` makes the two ways meet).
        let verify = std::env::var_os("TAUTO_VERIFY_IDENTITIES").is_some();
        let same = identities
            .iter()
            .position(|other| crate::surface::same_term_structure(ty, other));
        let found = match same {
            Some(_) if !verify => same,
            _ => {
                let found = identities
                    .iter()
                    .position(|other| self.conv(&Vec::new(), ty, other));
                if verify && same.is_some() {
                    assert_eq!(
                        found, same,
                        "a boundary type convertible to an earlier one that is not the same term"
                    );
                }
                found
            }
        };
        let id = match found {
            Some(id) => id,
            None => {
                let id = identities.len();
                identities.push(ty.clone());
                id
            }
        };
        let ty = self.whnf(&Vec::new(), ty);
        let mut arguments = Vec::new();
        if let TermKind::App {
            arguments: args, ..
        } = &*ty.kind
        {
            for arg in args {
                if self.expect_type(&Vec::new(), arg).is_ok()
                    && let Some(arg) = self.closed_boundary_type(&Vec::new(), arg, identities)
                {
                    arguments.push(arg);
                }
            }
        }
        Some(BoundaryType { id, ty, arguments })
    }

    /// Parameter roles of an already checked global, for executable adapters.
    pub fn checked_signature(&mut self, name: &Name) -> Option<Signature> {
        let global = self.globals.get(name)?;
        let ty = global.ty.clone();
        let implicit = global.implicit;
        let mut signature = self.signature_of(&ty);
        signature.implicit = implicit;
        Some(signature)
    }

    fn signature_of(&mut self, ty: &T) -> Signature {
        let mut ctx: Ctx = Vec::new();
        let mut params = Vec::new();
        let mut names = Vec::new();
        let mut t = ty.clone();
        loop {
            let w = self.whnf(&ctx, &t);
            let TermKind::Pi {
                params: ps, result, ..
            } = &*w.kind
            else {
                break;
            };
            let (n, d) = &ps[0];
            // A renamed binder reads `R'12`: the name written is before the `'`.
            let shown = n.as_ref().map(|n| n.to_string()).unwrap_or_default();
            names.push(match shown.rsplit_once('\'') {
                Some((base, k)) if k.chars().all(|c| c.is_ascii_digit()) => base.to_string(),
                _ => shown,
            });
            // The record of a class (`check/classes.rs`) is the `where` of
            // the extracted function, not a parameter.
            if n.as_ref().is_some_and(super::classes::is_dict) {
                params.push(Role::Proof);
            } else {
                params.push(self.role(&ctx, d));
            }
            let n = n.clone().unwrap_or_else(|| "_".into());
            ctx.push((n, d.clone()));
            t = if ps.len() > 1 {
                T::new(
                    TermKind::Pi {
                        params: ps[1..].to_vec(),
                        result: result.clone(),
                        effects: None,
                        unused: Vec::new(),
                    },
                    w.span,
                )
            } else {
                (**result).clone()
            };
        }
        let result = self.role(&ctx, &t);
        Signature {
            params,
            implicit: 0,
            names,
            result,
        }
    }

    /// Whether a constructor of type `ty`, after `skip` parameters, has a field
    /// that is a proposition or a predicate.
    fn has_predicate_field(&mut self, ty: &T, skip: usize) -> bool {
        let mut ctx: Ctx = Vec::new();
        let mut t = ty.clone();
        let mut at = 0;
        loop {
            let w = self.whnf(&ctx, &t);
            let TermKind::Pi { params, result, .. } = &*w.kind else {
                return false;
            };
            let (n, d) = &params[0];
            if at >= skip && self.final_sort_in(&ctx, d) == Some(Sort::Prop) {
                return true;
            }
            ctx.push((n.clone().unwrap_or_else(|| "_".into()), d.clone()));
            t = if params.len() > 1 {
                T::new(
                    TermKind::Pi {
                        params: params[1..].to_vec(),
                        result: result.clone(),
                        effects: None,
                        unused: Vec::new(),
                    },
                    w.span,
                )
            } else {
                (**result).clone()
            };
            at += 1;
        }
    }

    /// Whether a term of type `d` is a type, a proof or a value.
    fn role(&mut self, ctx: &Ctx, d: &T) -> Role {
        match self.final_sort_in(ctx, d) {
            // A proposition, or a predicate: nothing to keep.
            Some(Sort::Prop) => return Role::Proof,
            Some(_) => return Role::Type,
            None => {}
        }
        match self.expect_type(ctx, d) {
            Ok(Sort::Prop) => Role::Proof,
            _ => Role::Value,
        }
    }

    fn final_sort(&mut self, ty: &T) -> Option<Sort> {
        self.final_sort_in(&Vec::new(), ty)
    }

    /// The sort `ty` ends in when it is `(x⃗: A⃗) -> s` for a sort `s`.
    fn final_sort_in(&mut self, ctx: &Ctx, ty: &T) -> Option<Sort> {
        let mut ctx = ctx.clone();
        let mut t = ty.clone();
        loop {
            let w = self.whnf(&ctx, &t);
            if let Some(s) = sort_of(&w) {
                return Some(s);
            }
            let TermKind::Pi { params, result, .. } = &*w.kind else {
                return None;
            };
            for (n, d) in params {
                ctx.push((n.clone().unwrap_or_else(|| "_".into()), d.clone()));
            }
            t = (**result).clone();
        }
    }
}

/// `sig` without the parameters the kernel's reading of borrows adds
/// (`tauto::read::lend`): the lent types `A@lent` and the records of `Lent`, which
/// the source does not write. How many there were.
fn without_lent(sig: &mut Signature) -> Vec<usize> {
    let lent = |n: &str| n.ends_with("@lent") || n.starts_with("inst@Lent");
    let mut removed = Vec::new();
    let mut implicit = sig.implicit;
    let mut params = Vec::new();
    let mut names = Vec::new();
    for (i, (role, name)) in sig.params.iter().zip(&sig.names).enumerate() {
        if lent(name) {
            removed.push(i);
            if i < sig.implicit {
                implicit -= 1;
            }
            continue;
        }
        params.push(*role);
        names.push(name.clone());
    }
    params.extend(sig.params.iter().skip(sig.names.len()).copied());
    sig.params = params;
    sig.names = names;
    sig.implicit = implicit;
    removed
}

/// The field of a lending class's record that holds its `lend@K`.
fn lend_field(n: &str) -> bool {
    n.rsplit("::").next().is_some_and(|m| m.starts_with("lend@"))
}

/// Each constructor of a record in `s` with lent parameters or a `lend@K`
/// field: its full length and those positions.
fn lent_record_fields(s: &crate::surface::Stmt, out: &mut HashMap<Name, (usize, Vec<usize>)>) {
    use crate::surface::Stmt;
    match s {
        Stmt::Inductive(i) => {
            let params: Vec<usize> = (0..i.params.len()).filter(|k| lent_added(i.params[*k].0.as_str())).collect();
            if !params.is_empty() {
                out.insert(i.name.clone(), (i.params.len(), params.clone()));
            }
            for c in &i.constructors {
                let mut positions = params.clone();
                positions.extend(
                    c.params
                        .iter()
                        .enumerate()
                        .filter(|(_, (p, _))| lent_added(p.as_str()) || lend_field(p.as_str()))
                        .map(|(k, _)| i.params.len() + k),
                );
                if positions.iter().any(|p| *p >= i.params.len()) {
                    out.insert(c.name.clone(), (i.params.len() + c.params.len(), positions));
                }
            }
        }
        Stmt::Mutual { items, .. } | Stmt::Module { items, .. } => {
            items.iter().for_each(|s| lent_record_fields(s, out))
        }
        _ => {}
    }
}

/// Whether `n` is a name the reading of `&` adds (`tauto::read::lend`): a lent
/// type `G@lent`, or a record of `Lent`.
fn lent_added(n: &str) -> bool {
    n.ends_with("@lent") || n.starts_with("inst@Lent")
}

/// An argument the reading of `&` adds: a lent type, or a record of `Lent`
/// (a variable, an instance of it, or the identity record built in place).
fn lent_argument(a: &crate::surface::SurfaceTerm) -> bool {
    use crate::surface::TermKind;
    let head = match &*a.kind {
        TermKind::App { function, .. } => function,
        _ => a,
    };
    match &*head.kind {
        TermKind::Var(n) => {
            let s = n.as_str();
            lent_added(s)
                || tauto_surface::bindings::is_library(n, "Lent::Mk")
                || s.starts_with("Lent::inst@")
                || s.contains("::Lent::inst@")
        }
        _ => false,
    }
}

/// `s` as written, without what the reading of `&` added: extraction reads the
/// class expansions the kernel made of the rewritten files.
fn unlent_statements(s: &mut crate::surface::Stmt, full: &HashMap<Name, (usize, Vec<usize>)>) {
    use crate::surface::{Stmt, TermKind};
    fn term(t: &mut crate::surface::SurfaceTerm, full: &HashMap<Name, (usize, Vec<usize>)>) {
        crate::surface::walk::children(t, &mut |c| term(c, full));
        // A call written out whole passes them at the positions they were added at.
        if let TermKind::App { function, arguments } = &*t.kind
            && let TermKind::Var(f) = &*function.kind
            && let Some((len, positions)) = full.get(f)
            && arguments.len() >= *len
            && let TermKind::App { arguments, .. } = std::sync::Arc::make_mut(&mut t.kind)
        {
            let mut i = 0;
            arguments.retain(|_| { i += 1; !positions.contains(&(i - 1)) });
        }
        // `Lent::lend(&e)` is the borrow `&e` as written.
        if let TermKind::App { function, arguments } = &*t.kind
            && let TermKind::Var(f) = &*function.kind
            && tauto_surface::bindings::is_library(f, "Lent::lend")
            && let [inner] = arguments.as_slice()
        {
            *t = inner.clone();
            return;
        }
        if let TermKind::App { arguments, .. } = &*t.kind
            && arguments.iter().any(lent_argument)
            && let TermKind::App { arguments, .. } = std::sync::Arc::make_mut(&mut t.kind)
        {
            arguments.retain(|a| !lent_argument(a));
        }
        // A λ of the kernel's (an instance's record) takes them too.
        if let TermKind::Lam { params, .. } = &*t.kind
            && params.iter().any(|p| lent_added(p.as_str()))
            && let TermKind::Lam { params, unused_params, types, .. } = std::sync::Arc::make_mut(&mut t.kind)
        {
            let keep: Vec<bool> = params.iter().map(|p| !lent_added(p.as_str())).collect();
            let mut i = 0;
            params.retain(|_| { i += 1; keep[i - 1] });
            let mut i = 0;
            unused_params.retain(|_| { i += 1; keep.get(i - 1).copied().unwrap_or(true) });
            let mut i = 0;
            types.retain(|_| { i += 1; keep.get(i - 1).copied().unwrap_or(true) });
        }
    }
    let fn_decl = |f: &mut crate::surface::FnDecl| {
        let keep: Vec<bool> = f.generics.iter().map(|g| !lent_added(g.as_str())).collect();
        let mut i = 0;
        f.generics.retain(|_| { i += 1; keep[i - 1] });
        for v in [&mut f.rows] {
            let mut i = 0;
            v.retain(|_| { i += 1; keep.get(i - 1).copied().unwrap_or(true) });
        }
        let mut i = 0;
        f.bounds.retain(|_| { i += 1; keep.get(i - 1).copied().unwrap_or(true) });
        let mut i = 0;
        f.generic_types.retain(|_| { i += 1; keep.get(i - 1).copied().unwrap_or(true) });
        let mut i = 0;
        f.unused_generics.retain(|_| { i += 1; keep.get(i - 1).copied().unwrap_or(true) });
        let mut i = 0;
        f.bound_spans.retain(|_| { i += 1; keep.get(i - 1).copied().unwrap_or(true) });
        let keep_p: Vec<bool> = f.params.iter().map(|p| !lent_added(p.as_str())).collect();
        let mut i = 0;
        f.params.retain(|_| { i += 1; keep_p[i - 1] });
        let mut i = 0;
        f.param_types.retain(|_| { i += 1; keep_p.get(i - 1).copied().unwrap_or(true) });
        let mut i = 0;
        f.borrows.retain(|_| { i += 1; keep_p.get(i - 1).copied().unwrap_or(true) });
        f.where_.retain(|c| !tauto_surface::bindings::is_library(&c.class, "Lent"));
    };
    match s {
        Stmt::Fn(f) => fn_decl(f),
        Stmt::Inductive(i) => {
            let owners: HashMap<String, Name> = i.params.iter().map(|(g, _)| (g.as_str().to_string(), g.clone())).collect();
            for c in &mut i.constructors {
                for (_, t) in c.params.iter_mut() {
                    crate::surface::walk::term(t, &mut |t| {
                        if let TermKind::Var(n) = &*t.kind
                            && let Some(owner) = n.as_str().strip_suffix("@lent").and_then(|o| owners.get(o))
                        {
                            *t = crate::surface::SurfaceTerm::var(owner, t.span);
                        }
                    });
                }
            }
            i.params.retain(|(p, _)| !lent_added(p.as_str()));
            for c in &mut i.constructors {
                let before = c.params.len();
                c.params.retain(|(p, _)| !lent_added(p.as_str()) && !lend_field(p.as_str()));
                c.implicit = c.implicit.saturating_sub(before - c.params.len()).min(c.params.len());
            }
        }
        Stmt::Mutual { items, .. } | Stmt::Module { items, .. } => {
            items.iter_mut().for_each(|s| unlent_statements(s, full))
        }
        _ => {}
    }
    crate::surface::walk::roots(s, &mut |t| term(t, full));
    // `&A` the kernel read as `A@lent`, as written: after the lent arguments
    // are gone, so that none of them is read as its owner.
    if let Stmt::Fn(f) = s {
        let owners: HashMap<String, Name> = f.generics.iter().map(|g| (g.as_str().to_string(), g.clone())).collect();
        let mut owned = |t: &mut crate::surface::SurfaceTerm| {
            crate::surface::walk::term(t, &mut |t| {
                if let TermKind::Var(n) = &*t.kind
                    && let Some(owner) = n.as_str().strip_suffix("@lent").and_then(|o| owners.get(o))
                {
                    *t = crate::surface::SurfaceTerm::var(owner, t.span);
                }
            });
        };
        for t in f.param_types.iter_mut().flatten().chain(f.result.iter_mut()) {
            owned(t);
        }
        owned(&mut f.body);
    }
}
