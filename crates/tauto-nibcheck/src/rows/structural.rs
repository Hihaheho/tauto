//! Structural recursion: a function that calls itself only on a part of one
//! of its parameters, taken apart by `match`, ends. Such a function does not
//! perform `div` for its recursion, as the kernel accepts the same recursion
//! without a termination proof.
//!
//! A `Nat` taken apart by `match` is extracted as an unsigned integer:
//! `Succ(k) => …` becomes `if n == 0 { … } else { let k = n - 1 … }`. On an
//! unsigned parameter, `n - c` with `c ≥ 1` in the branch where `n` is not
//! zero is a strict part too, so the extracted recursion keeps the row the
//! proof side gave it. A signed parameter gets no such rule: `n - 1` of a
//! negative `n` does not end.

use crate::surface::Name;
use std::collections::HashMap;

use crate::surface::{FnDecl, Handler, Pattern, Stmt, SurfaceTerm, TermKind};

/// Whether every reference the functions of `group` make to one another (a
/// function to itself, when the group is one function) is a call, and each
/// member has a parameter that shrinks: the argument a call passes at the
/// callee's position is a strict part of the caller's, or that parameter itself,
/// and every cycle of the calls has a strict one. A part of a value is smaller
/// than it whatever its type, so the position shrinks along every cycle of
/// mutually recursive functions, whatever positions the members take it at.
pub(super) fn decreases(group: &[&FnDecl]) -> bool {
    if group.is_empty() {
        return false;
    }
    if group.iter().any(|f| f.param_types.len() != f.params.len()) {
        return false;
    }
    // The positions of each member that may be the one that shrinks: a typed
    // parameter. The members need not take the same position (`count(xs)`
    // calling `one(x, rest)`, which calls `count(rest)`); the choice is tried
    // for every member, the uniform ones first, up to a bound.
    let candidates: Vec<Vec<usize>> = group
        .iter()
        .map(|f| {
            (0..f.params.len())
                .filter(|&i| f.param_types[i].is_some())
                .collect()
        })
        .collect();
    if candidates.iter().any(Vec::is_empty) {
        return false;
    }
    let mut choice = vec![0usize; group.len()];
    let mut tried = 0usize;
    loop {
        let at: Vec<usize> = choice
            .iter()
            .zip(&candidates)
            .map(|(&c, cs)| cs[c])
            .collect();
        if shrinks(group, &at) {
            return true;
        }
        tried += 1;
        if tried >= MAX_CHOICES {
            return false;
        }
        // The next choice, the first member varying fastest.
        let mut k = 0;
        loop {
            if k == choice.len() {
                return false;
            }
            choice[k] += 1;
            if choice[k] < candidates[k].len() {
                break;
            }
            choice[k] = 0;
            k += 1;
        }
    }
}

/// How many choices of the positions `decreases` tries for one group.
const MAX_CHOICES: usize = 256;

/// Whether, with `at[k]` the position of `group[k]` that shrinks, every call
/// a member makes to a member passes a part of its own position (strictly
/// smaller) or that position itself (not larger) at the position of the
/// callee, and no cycle of the calls passing it unchanged is left: the
/// position shrinks along every cycle of mutually recursive functions.
fn shrinks(group: &[&FnDecl], at: &[usize]) -> bool {
    let members: Vec<&Name> = group.iter().map(|f| &f.name).collect();
    let unsigned_at = |k: usize| group[k].param_types[at[k]].as_ref().is_some_and(unsigned);
    if (1..group.len()).any(|k| unsigned_at(k) != unsigned_at(0)) {
        return false;
    }
    // The calls that keep the position as it is: `edges[k]` are the members
    // `group[k]` calls with its own position.
    let mut edges: Vec<Vec<usize>> = vec![Vec::new(); group.len()];
    for (k, f) in group.iter().enumerate() {
        let mut names = HashMap::new();
        for (j, p) in f.params.iter().enumerate() {
            names.insert(
                p.clone(),
                if j == at[k] { Size::Whole } else { Size::Other },
            );
        }
        let mut scan = Scan {
            members: &members,
            at,
            unsigned: unsigned_at(k),
            ok: true,
            unchanged: Vec::new(),
        };
        scan.term(&f.body, &mut names);
        if !scan.ok {
            return false;
        }
        edges[k] = scan.unchanged;
    }
    // A cycle of the unchanged calls is a recursion that does not shrink.
    let mut state = vec![0u8; group.len()];
    fn cyclic(k: usize, edges: &[Vec<usize>], state: &mut [u8]) -> bool {
        match state[k] {
            1 => return true,
            2 => return false,
            _ => {}
        }
        state[k] = 1;
        let found = edges[k].iter().any(|&n| cyclic(n, edges, state));
        state[k] = 2;
        found
    }
    !(0..group.len()).any(|k| cyclic(k, &edges, &mut state))
}

/// The unsigned integer types, whose `n - c` stays at or above zero. `nat`,
/// the type a `Nat` is extracted as, is one of them.
fn unsigned(t: &SurfaceTerm) -> bool {
    matches!(&*t.kind, TermKind::Var(n) if matches!(n.as_str(), "nat" | "u8" | "u16" | "u32" | "u64" | "usize"))
}

#[derive(Clone, Copy, PartialEq)]
enum Size {
    Whole,
    Part,
    /// The parameter itself (`part: false`) or a strict part of it, known
    /// not to be zero.
    NonZero {
        part: bool,
    },
    /// Anything else, or a name that shadows one of the above.
    Other,
}

type Names = HashMap<Name, Size>;

struct Scan<'a> {
    members: &'a [&'a Name],
    /// The position that shrinks, of each member.
    at: &'a [usize],
    unsigned: bool,
    ok: bool,
    /// The members this one calls with its own shrinking position as it is.
    unchanged: Vec<usize>,
}

impl Scan<'_> {
    fn size(&self, t: &SurfaceTerm, names: &Names) -> Size {
        match &*t.kind {
            TermKind::Var(n) => names.get(n).copied().unwrap_or(Size::Other),
            TermKind::Borrow { term, .. } | TermKind::Ascribe { term, .. } => {
                self.size(term, names)
            }
            // A field of the parameter, or of a strict part of it, is a strict part of
            // the parameter too:
            // `Placed(T)` holds its `value`, and a coerced field reads as
            // `l.value`.
            TermKind::Field { base, .. }
                if matches!(self.size(base, names), Size::Whole | Size::Part) =>
            {
                Size::Part
            }
            TermKind::App {
                function,
                arguments,
            } if self.unsigned
                && matches!(&*function.kind, TermKind::Var(op) if tauto_surface::bindings::is_library(&op, "-") && !names.contains_key(op))
                && arguments.len() == 2
                && matches!(self.size(&arguments[0], names), Size::NonZero { .. })
                && matches!(&*arguments[1].kind, TermKind::Nat(c) if c.parse::<u128>().is_ok_and(|c| c >= 1)) =>
            {
                Size::Part
            }
            _ => Size::Other,
        }
    }

    /// The name `n` of the parameter or a part of it that `n == 0` (or
    /// `0 == n`) tests, so that it is not zero in the `else` branch.
    fn zero_test(&self, t: &SurfaceTerm, names: &Names) -> Option<(Name, Size)> {
        let TermKind::App {
            function,
            arguments,
        } = &*t.kind
        else {
            return None;
        };
        if !self.unsigned
            || !matches!(&*function.kind, TermKind::Var(op) if tauto_surface::bindings::is_library(&op, "==") && !names.contains_key(op))
        {
            return None;
        }
        let zero =
            |t: &SurfaceTerm| matches!(&*t.kind, TermKind::Nat(c) if c.parse::<u128>() == Ok(0));
        let tested = match arguments.as_slice() {
            [a, b] if zero(b) => a,
            [b, a] if zero(b) => a,
            _ => return None,
        };
        match (&*tested.kind, self.size(tested, names)) {
            (_, Size::Other) => None,
            (TermKind::Var(n), size) => Some((n.clone(), size)),
            _ => None,
        }
    }

    fn shadow(names: &mut Names, n: &Name) {
        names.insert(n.clone(), Size::Other);
    }

    /// The member `t` names, when it is one and no local name hides it.
    fn member(&self, t: &SurfaceTerm, names: &Names) -> Option<usize> {
        match &*t.kind {
            TermKind::Var(n) if !names.contains_key(n) => self.members.iter().position(|m| *m == n),
            _ => None,
        }
    }

    fn is_self(&self, t: &SurfaceTerm, names: &Names) -> bool {
        self.member(t, names).is_some()
    }

    fn term(&mut self, t: &SurfaceTerm, names: &mut Names) {
        if !self.ok {
            return;
        }
        match &*t.kind {
            // A reference that is not a call: the recursion is not followed.
            TermKind::Var(_) if self.is_self(t, names) => self.ok = false,
            TermKind::App {
                function,
                arguments,
            } => {
                if let Some(callee) = self.member(function, names) {
                    match arguments.get(self.at[callee]).map(|a| self.size(a, names)) {
                        Some(Size::Part | Size::NonZero { part: true }) => {}
                        Some(Size::Whole | Size::NonZero { part: false }) => {
                            self.unchanged.push(callee)
                        }
                        _ => {
                            self.ok = false;
                            return;
                        }
                    }
                } else {
                    self.term(function, names);
                }
                for a in arguments {
                    self.term(a, names);
                }
            }
            TermKind::Match {
                scrutinee, arms, ..
            } => {
                self.term(scrutinee, names);
                let parts = self.size(scrutinee, names) != Size::Other;
                for arm in arms {
                    let mut inner = names.clone();
                    bind(&arm.pattern, parts, true, &mut inner);
                    if let Some(g) = &arm.guard {
                        self.term(g, &mut inner);
                    }
                    self.term(&arm.body, &mut inner);
                }
            }
            TermKind::Lam { params, body, .. } => {
                let mut inner = names.clone();
                for p in params {
                    Self::shadow(&mut inner, p);
                }
                self.term(body, &mut inner);
            }
            TermKind::BorrowLam { lam, .. } => self.term(lam, names),
            TermKind::Block(stmts) => {
                let mut inner = names.clone();
                for s in stmts {
                    self.stmt(s, &mut inner);
                }
            }
            TermKind::Handle { body, handlers } => {
                self.term(body, names);
                for h in handlers {
                    let mut inner = names.clone();
                    match h {
                        Handler::Return { pattern, body } => {
                            bind(pattern, false, true, &mut inner);
                            self.term(body, &mut inner);
                        }
                        Handler::Operation {
                            patterns,
                            cont,
                            guard,
                            body,
                            ..
                        } => {
                            for p in patterns {
                                bind(p, false, true, &mut inner);
                            }
                            if let Some(k) = cont {
                                Self::shadow(&mut inner, k);
                            }
                            if let Some(g) = guard {
                                self.term(g, &mut inner);
                            }
                            self.term(body, &mut inner);
                        }
                    }
                }
            }
            TermKind::If {
                condition,
                then,
                otherwise,
            } => {
                self.term(condition, names);
                self.term(then, names);
                if let Some(o) = otherwise {
                    let mut inner = names.clone();
                    if let Some((n, size)) = self.zero_test(condition, names) {
                        let part = matches!(size, Size::Part | Size::NonZero { part: true });
                        inner.insert(n, Size::NonZero { part });
                    }
                    self.term(o, &mut inner);
                }
            }
            // `(e: T)` runs `e`; the type is not run.
            TermKind::Field { base, .. }
            | TermKind::Ascribe { term: base, .. }
            | TermKind::Tagged { term: base, .. }
            | TermKind::Borrow { term: base, .. } => self.term(base, names),
            TermKind::Perform { args, .. } | TermKind::Union(args) => {
                for a in args {
                    self.term(a, names);
                }
            }
            TermKind::Budget { steps, body, .. } => {
                self.term(steps, names);
                self.term(body, names);
            }
            TermKind::Record { fields, .. } => {
                for (_, v) in fields {
                    self.term(v, names);
                }
            }
            TermKind::Var(_)
            | TermKind::Nat(_)
            | TermKind::Float(_)
            | TermKind::Text(_)
            | TermKind::Bool(_)
            | TermKind::Pi { .. }
            | TermKind::Declaration(_)
            | TermKind::Row(_)
            | TermKind::Exists { .. }
            | TermKind::FnKind { .. } => {}
            // Anything else is not read: the recursion is not known to end.
            _ => self.ok = false,
        }
    }

    fn stmt(&mut self, s: &Stmt, names: &mut Names) {
        match s {
            // An immutable `let` keeps the size of its value: the extracted
            // `Succ(k)` arm binds `let k = n - 1`.
            Stmt::Let { name, value, .. } => {
                self.term(value, names);
                let size = self.size(value, names);
                names.insert(name.clone(), size);
            }
            Stmt::Var { name, value, .. } => {
                self.term(value, names);
                Self::shadow(names, name);
            }
            Stmt::Assign { name, value, .. } => {
                self.term(value, names);
                Self::shadow(names, name);
            }
            Stmt::Expr(e) | Stmt::Return(Some(e)) => self.term(e, names),
            Stmt::Return(None) => {}
            // A loop is `div` of its own.
            Stmt::While { condition, body } => {
                self.term(condition, names);
                self.term(body, names);
            }
            // A local function that takes the name hides it.
            Stmt::Fn(f) if self.members.contains(&&f.name) => Self::shadow(names, &f.name),
            Stmt::Fn(f) => {
                let mut inner = names.clone();
                for p in &f.params {
                    Self::shadow(&mut inner, p);
                }
                self.term(&f.body, &mut inner);
            }
            // `lower_fors` / `lower_loops` expand them where the program is read.
            Stmt::For { .. } | Stmt::Loop { .. } | Stmt::Break(_) | Stmt::Continue => {
                self.ok = false
            }
            _ => self.ok = false,
        }
    }
}

/// The names a pattern binds: a strict part when it is under a constructor
/// of a value that is the parameter or a part of it.
fn bind(p: &Pattern, parts: bool, top: bool, names: &mut Names) {
    match p {
        Pattern::Ctor { .. } if let Some(items) = p.product_members() => {
            for a in items {
                bind(a, parts, false, names);
            }
        }
        // The value itself, narrowed: no smaller than it.
        Pattern::Typed { name: n, .. } => {
            names.insert(n.clone(), Size::Other);
        }
        Pattern::Bind { name: n, .. } => {
            let size = if parts && !top {
                Size::Part
            } else {
                Size::Other
            };
            names.insert(n.clone(), size);
        }
        Pattern::Ctor { args, .. } => {
            for a in args {
                bind(a, parts, false, names);
            }
        }
        Pattern::Record { fields, .. } => {
            for (_, a) in fields {
                bind(a, parts, false, names);
            }
        }
        Pattern::Wild
        | Pattern::Int(_)
        | Pattern::Bool(_)
        | Pattern::Text(_)
        | Pattern::Other(_) => {}
    }
}
