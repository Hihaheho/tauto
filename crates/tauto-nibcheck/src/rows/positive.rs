//! A `struct`, `enum` or effect that reaches itself through the parameter of
//! a function type without `div`.
//!
//! `halts` in `lean/Proto/Nib/Halt.lean` (a row without `div` stops) holds
//! for declarations that are `Strat` (`lean/Proto/Nib/Good.lean`): their
//! parts can be put in levels where what a part uses through a function's
//! parameter is strictly below it. `struct W { f: (W) -> i64 }` is not: with
//! `fn app(w: W): i64 { (w.f)(w) }`, `app(W { f: app })` calls itself
//! forever, and no function in it is recursive by name.
//!
//! This pass builds the graph of `Strat.of_names` (`Good.lean`) over the
//! declarations: an edge from each declaration to each declaration its
//! fields, parameters or answer name, with a polarity, and from a function
//! type to the effects of its row (taken as an operation's arguments the
//! same way, its answer the other way). A function type whose row has
//! `div` is not followed. A type argument is followed with the polarity its
//! parameter has in the declaration (found by a fixed point); a type the
//! pass does not know passes its arguments on the same way. A negative edge
//! inside a strongly connected component is reported: the levels of the
//! components in their order are then the levels `Strat.of_names` asks for.

use std::collections::{BTreeMap, HashMap};

use tauto_message::msg;
use tauto_parol::Span;

use crate::surface::{DataDecl, EffectDecl, Name, SurfaceTerm, TermKind};

use super::RowDiagnostic;

/// A node: a declaration, or the arguments or the answer of an operation.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Node<'a> {
    Data(&'a Name),
    Args(&'a Name),
    Ans(&'a Name),
}

/// Polarity in which a generic occurs: (positively, negatively).
type Variance = (bool, bool);

struct Graph<'a, 'd> {
    datas: &'d HashMap<&'a Name, &'a DataDecl>,
    ops: &'d HashMap<&'a Name, &'a EffectDecl>,
    div: &'d Name,
    variance: &'d BTreeMap<&'a Name, Vec<Variance>>,
}

impl<'a> Graph<'a, '_> {
    fn data(&self, t: &SurfaceTerm) -> Option<&'a Name> {
        match &*t.kind {
            TermKind::Var(n) => self.datas.get_key_value(n).map(|(k, _)| *k),
            _ => None,
        }
    }

    fn op(&self, n: &Name) -> Option<&'a Name> {
        let n = n.as_str().strip_prefix('|').map_or(n.clone(), Name::from);
        self.ops.get_key_value(&n).map(|(k, _)| *k)
    }

    /// Walks the type `t` occurring with polarity `pos` (`true`: same way).
    /// `out` gets each node it reaches; `generic` gets each generic of
    /// `generics` it reaches, by position.
    fn walk(
        &self,
        t: &SurfaceTerm,
        pos: bool,
        generics: &[Name],
        out: &mut Vec<(Node<'a>, bool)>,
        generic: &mut Vec<(usize, bool)>,
    ) {
        match &*t.kind {
            TermKind::Var(n) => {
                if let Some(i) = generics.iter().position(|g| g == n) {
                    generic.push((i, pos));
                } else if let Some(d) = self.data(t) {
                    out.push((Node::Data(d), pos));
                }
            }
            TermKind::App {
                function,
                arguments,
            } => {
                let known = self.data(function);
                if let Some(d) = known {
                    out.push((Node::Data(d), pos));
                }
                for (i, a) in arguments.iter().enumerate() {
                    let v = known
                        .and_then(|d| self.variance.get(d))
                        .and_then(|v| v.get(i).copied())
                        .unwrap_or((true, false));
                    if v.0 {
                        self.walk(a, pos, generics, out, generic);
                    }
                    if v.1 {
                        self.walk(a, !pos, generics, out, generic);
                    }
                }
            }
            TermKind::Pi {
                params,
                result,
                effects,
                ..
            } => {
                let effects = effects.as_deref().unwrap_or(&[]);
                if effects.iter().any(|e| e == self.div) {
                    return;
                }
                for (_, p) in params {
                    self.walk(p, !pos, generics, out, generic);
                }
                self.walk(result, pos, generics, out, generic);
                for e in effects {
                    if let Some(e) = self.op(e) {
                        out.push((Node::Args(e), pos));
                        out.push((Node::Ans(e), !pos));
                    }
                }
            }
            TermKind::FnKind { ty, .. } => self.walk(ty, pos, generics, out, generic),
            TermKind::Borrow { term, .. } => self.walk(term, pos, generics, out, generic),
            TermKind::Tagged { .. } | TermKind::Union(_) | TermKind::Ascribe { .. } => {
                crate::surface::walk::visit_children(t, &mut |c| {
                    self.walk(c, pos, generics, out, generic)
                });
            }
            _ => {}
        }
    }
}

fn fields(d: &DataDecl) -> impl Iterator<Item = &SurfaceTerm> {
    d.constructors
        .iter()
        .flat_map(|c| c.fields.iter().map(|(_, t)| t))
}

/// The negative edges inside a strongly connected component, as diagnostics
/// at the declarations of `checked` that start one.
pub(super) fn check<'a>(
    datas: &HashMap<&'a Name, &'a DataDecl>,
    ops: &HashMap<&'a Name, &'a EffectDecl>,
    div: &Name,
    checked: &[&'a DataDecl],
    checked_ops: &[&'a EffectDecl],
) -> Vec<RowDiagnostic> {
    // The variance of each generic of each data type: a fixed point, from
    // no occurrence up.
    let mut variance: BTreeMap<&'a Name, Vec<Variance>> = datas
        .iter()
        .map(|(n, d)| (*n, vec![(false, false); d.generics.len()]))
        .collect();
    loop {
        let mut changed = false;
        for (n, d) in datas {
            let g = Graph {
                datas,
                ops,
                div,
                variance: &variance,
            };
            let mut found = Vec::new();
            for t in fields(d) {
                g.walk(t, true, &d.generics, &mut Vec::new(), &mut found);
            }
            let mut v = variance[n].clone();
            for (i, p) in found {
                let slot = if p { &mut v[i].0 } else { &mut v[i].1 };
                changed |= !*slot;
                *slot = true;
            }
            variance.insert(n, v);
        }
        if !changed {
            break;
        }
    }
    let g = Graph {
        datas,
        ops,
        div,
        variance: &variance,
    };
    let mut edges: BTreeMap<Node<'a>, Vec<(Node<'a>, bool)>> = BTreeMap::new();
    for (n, d) in datas {
        let out = edges.entry(Node::Data(n)).or_default();
        for t in fields(d) {
            g.walk(t, true, &d.generics, out, &mut Vec::new());
        }
    }
    for (n, e) in ops {
        let out = edges.entry(Node::Args(n)).or_default();
        for p in e.params.iter().flatten() {
            g.walk(p, true, &e.generics, out, &mut Vec::new());
        }
        let out = edges.entry(Node::Ans(n)).or_default();
        if let Some(r) = &e.result {
            g.walk(r, true, &e.generics, out, &mut Vec::new());
        }
    }
    let component = components(&edges);
    let mut found = Vec::new();
    let mut report = |node: Node<'a>, name: &Name, span: Span| {
        let bad = edges[&node]
            .iter()
            .any(|(m, p)| !*p && component.get(m) == component.get(&node));
        if bad {
            found.push(RowDiagnostic {
                message: msg!("rows-negative-recursion", name = name.to_string()),
                span,
                missing: None,
            });
        }
    };
    for d in checked {
        if let Some((n, _)) = datas.get_key_value(&d.name) {
            report(Node::Data(n), &d.name, d.span);
        }
    }
    for e in checked_ops {
        if let Some((n, _)) = ops.get_key_value(&e.name) {
            report(Node::Args(n), &e.name, e.span);
            report(Node::Ans(n), &e.name, e.span);
        }
    }
    found
}

/// Tarjan's strongly connected components: the component of each node.
fn components<'a>(edges: &BTreeMap<Node<'a>, Vec<(Node<'a>, bool)>>) -> BTreeMap<Node<'a>, usize> {
    struct St<'a, 'e> {
        edges: &'e BTreeMap<Node<'a>, Vec<(Node<'a>, bool)>>,
        index: BTreeMap<Node<'a>, usize>,
        low: BTreeMap<Node<'a>, usize>,
        stack: Vec<Node<'a>>,
        on: BTreeMap<Node<'a>, bool>,
        comp: BTreeMap<Node<'a>, usize>,
        next: usize,
        count: usize,
    }
    fn go<'a>(s: &mut St<'a, '_>, v: Node<'a>) {
        s.index.insert(v, s.next);
        s.low.insert(v, s.next);
        s.next += 1;
        s.stack.push(v);
        s.on.insert(v, true);
        let succ: Vec<Node<'a>> = s
            .edges
            .get(&v)
            .map(|e| e.iter().map(|(m, _)| *m).collect())
            .unwrap_or_default();
        for w in succ {
            if !s.index.contains_key(&w) {
                go(s, w);
                let l = s.low[&v].min(s.low[&w]);
                s.low.insert(v, l);
            } else if s.on.get(&w).copied().unwrap_or(false) {
                let l = s.low[&v].min(s.index[&w]);
                s.low.insert(v, l);
            }
        }
        if s.low[&v] == s.index[&v] {
            while let Some(w) = s.stack.pop() {
                s.on.insert(w, false);
                s.comp.insert(w, s.count);
                if w == v {
                    break;
                }
            }
            s.count += 1;
        }
    }
    let mut s = St {
        edges,
        index: BTreeMap::new(),
        low: BTreeMap::new(),
        stack: Vec::new(),
        on: BTreeMap::new(),
        comp: BTreeMap::new(),
        next: 0,
        count: 0,
    };
    let nodes: Vec<Node<'a>> = edges.keys().copied().collect();
    for v in nodes {
        if !s.index.contains_key(&v) {
            go(&mut s, v);
        }
    }
    s.comp
}
