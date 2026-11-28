//! Where each standard effect that reaches the top level comes from: the set
//! of functions outside the standard library that perform it
//! (`docs/design/host-effects.md`「Origins」).
//!
//! The origin of one `perform` is the function that holds it as written: a
//! lambda's is the named function around it. A `perform` in the standard
//! library is the origin of none: the function outside it that calls into it
//! is. So the origin of each `perform` is fixed where it is written, and a
//! callback passed through a row variable keeps the origin of the function
//! that wrote it. A call to a function of the program adds that function's
//! origins; an arm that answers an effect completely takes away what its
//! body brings of that effect, and what an arm performs is the origin of the
//! function that holds the arm.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use tauto_parol::Span;

use super::{RowReport, label_host_member};
use crate::surface::{
    FnDecl, Handler, Name, PRELUDE_BASE, Program, Stmt, SurfaceTerm, TermKind, walk,
};

/// A function that performs a standard effect, or the top level.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Origin {
    /// The declaration's name as the program spells it; `None` for the top
    /// level.
    pub name: Option<String>,
    /// Where the declaration is written: the driver reads the module from it.
    pub span: Span,
    /// Whether it is performed in a task's body (`spawn(() -> A ! e)`),
    /// which the host answers: a handler around the spawn does not.
    pub task: bool,
}

type Origins = BTreeMap<String, BTreeSet<Origin>>;

/// The standard effect a row's member asks of the host, as `host_effects`
/// spells it.
fn host_member(e: &Name) -> Option<String> {
    if let Some(member) = label_host_member(e) {
        return Some(member.to_string());
    }
    crate::host::HOST_EFFECTS
        .iter()
        .any(|n| tauto_surface::bindings::is_library(e, n))
        .then(|| e.to_string())
}

fn in_std(span: Span) -> bool {
    span.start >= PRELUDE_BASE
}

struct Walk<'a> {
    report: &'a RowReport,
    fns: HashMap<&'a Name, &'a FnDecl>,
    summaries: HashMap<&'a Name, Origins>,
    callers: HashMap<&'a Name, BTreeSet<&'a Name>>,
    pending: BTreeSet<&'a Name>,
    current: Option<&'a Name>,
}

impl<'a> Walk<'a> {
    fn function(&mut self, f: &'a FnDecl) -> Origins {
        if let Some(caller) = self.current {
            self.callers.entry(&f.name).or_default().insert(caller);
        }
        self.summaries
            .entry(&f.name)
            .or_insert_with(|| {
                self.pending.insert(&f.name);
                Origins::new()
            })
            .clone()
    }

    // Every transfer only unions origins, filters fixed effects, or marks a
    // task. Summaries grow within the finite set of (effect, origin, task)
    // triples. Revisit callers until even recursive calls see the full set.
    fn solve(&mut self) {
        while let Some(name) = self.pending.pop_first() {
            let f = self.fns[name];
            self.current = Some(name);
            let me = Origin {
                name: Some(name.to_string()),
                span: f.span,
                task: false,
            };
            let found = self.term(&f.body, &me);
            if found != self.summaries[name] {
                self.summaries.insert(name, found);
                if let Some(callers) = self.callers.get(name) {
                    self.pending.extend(callers);
                }
            }
        }
        self.current = None;
    }

    fn callee(&self, t: &SurfaceTerm) -> Option<&'a FnDecl> {
        let TermKind::App { function, .. } = &*t.kind else {
            return None;
        };
        match &*function.kind {
            TermKind::Var(n) => self.fns.get(n).copied(),
            _ => None,
        }
    }

    fn term(&mut self, t: &'a SurfaceTerm, me: &Origin) -> Origins {
        let mut out = Origins::new();
        if let TermKind::Handle { body, handlers } = &*t.kind {
            let handled: BTreeSet<String> = handlers
                .iter()
                .filter_map(|h| match h {
                    Handler::Operation {
                        effect,
                        patterns,
                        guard: None,
                        ..
                    } if patterns.iter().all(super::irrefutable) => Some(effect.to_string()),
                    _ => None,
                })
                .collect();
            let bo = self.term(body, me);
            for (e, o) in bo {
                if !handled.contains(&e) {
                    out.entry(e).or_default().extend(o);
                } else {
                    // A task's body is answered by the host, not by the
                    // handler around the spawn.
                    let tasks: BTreeSet<Origin> = o.into_iter().filter(|o| o.task).collect();
                    if !tasks.is_empty() {
                        out.entry(e).or_default().extend(tasks);
                    }
                }
            }
            for h in handlers {
                match h {
                    Handler::Operation { body, guard, .. } => {
                        if let Some(g) = guard {
                            merge(&mut out, self.term(g, me));
                        }
                        merge(&mut out, self.term(body, me));
                    }
                    Handler::Return { body, .. } => merge(&mut out, self.term(body, me)),
                }
            }
            return out;
        }
        // A function of the program, called or passed on: what it performs
        // comes from it.
        if let TermKind::Var(n) = &*t.kind
            && let Some(f) = self.fns.get(n).copied()
            && !in_std(f.span)
        {
            return self.function(f);
        }
        // A `perform`, or a call of the standard library (a callback it is
        // given is followed where it is written, below).
        if let Some(row) = self.report.calls.get(&t.id())
            && self.callee(t).is_none_or(|f| in_std(f.span))
        {
            for e in row.iter() {
                if let Some(member) = host_member(e) {
                    let task = label_host_member(e).is_some();
                    out.entry(member)
                        .or_default()
                        .insert(Origin { task, ..me.clone() });
                }
            }
        }
        // A function written as an argument runs where the callee calls it:
        // what it brings reaches here only as far as the call's row says,
        // since the callee may answer it (`quiet(() => perform stdout(…))`).
        if let TermKind::App {
            function,
            arguments,
        } = &*t.kind
            && let Some(row) = self.report.calls.get(&t.id())
        {
            let asked: BTreeSet<String> = row.iter().filter_map(host_member).collect();
            let tasks = task_members(row);
            merge(&mut out, self.term(function, me));
            for a in arguments {
                let mut theirs = self.term(a, me);
                if tasks.is_some()
                    && matches!(&*a.kind, TermKind::Lam { .. } | TermKind::BorrowLam { .. })
                {
                    theirs.retain(|e, _| asked.contains(e));
                }
                as_tasks(&mut theirs, &tasks);
                merge(&mut out, theirs);
            }
            return out;
        }
        let mut inner = Origins::new();
        walk::visit_children(t, &mut |c| merge(&mut inner, self.term(c, me)));
        if let Some(row) = self.report.calls.get(&t.id()) {
            as_tasks(&mut inner, &task_members(row));
        }
        merge(&mut out, inner);
        out
    }
}

/// The origins of `members` in `origins`, as a task's.
fn as_tasks(origins: &mut Origins, members: &Option<BTreeSet<String>>) {
    for (e, set) in origins.iter_mut() {
        if members.as_ref().is_none_or(|m| m.contains(e)) {
            *set = std::mem::take(set)
                .into_iter()
                .map(|o| Origin { task: true, ..o })
                .collect();
        }
    }
}

/// What `row` carries as a task's body (`spawn(() -> A ! {env})`): the host
/// answers it where the task runs.
fn task_members(row: &super::Row) -> Option<BTreeSet<String>> {
    // A `spawn` hands what its argument performs to the host: all of it.
    // Otherwise the row names it by label.
    if row
        .iter()
        .any(|e| tauto_surface::bindings::is_library(e, "spawn"))
    {
        return None;
    }
    Some(
        row.iter()
            .filter(|e| label_host_member(e).is_some())
            .filter_map(host_member)
            .collect(),
    )
}

fn merge(into: &mut Origins, from: Origins) {
    for (e, o) in from {
        into.entry(e).or_default().extend(o);
    }
}

/// The origins of each of `report.host_effects`, from the top level of
/// `program`. `top` is where the top level is said to be.
pub fn host_origins(program: &Program, report: &RowReport, top: Span) -> Origins {
    let mut fns = HashMap::new();
    for s in &program.stmts {
        if let Stmt::Fn(f) = s {
            fns.insert(&f.name, f);
        }
    }
    let mut w = Walk {
        report,
        fns,
        summaries: HashMap::new(),
        callers: HashMap::new(),
        pending: BTreeSet::new(),
        current: None,
    };
    let me = Origin {
        name: None,
        span: top,
        task: false,
    };
    let mut roots = Vec::new();
    for s in &program.stmts {
        match s {
            Stmt::Let { value, .. } | Stmt::Var { value, .. } | Stmt::Assign { value, .. } => {
                roots.push(value);
            }
            Stmt::Expr(e) => roots.push(e),
            Stmt::While { condition, body } => {
                roots.push(condition);
                roots.push(body);
            }
            _ => {}
        }
    }
    let mut out = Origins::new();
    for root in &roots {
        merge(&mut out, w.term(root, &me));
    }
    if !w.pending.is_empty() {
        w.solve();
        for root in roots {
            merge(&mut out, w.term(root, &me));
        }
    }
    out.retain(|e, _| report.host_effects.contains(e));
    out
}
