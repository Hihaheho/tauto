//! A program as Nib source, for what a macro made (`tauto macro expand`,
//! `docs/design/macro.md`). Terms are written with only the
//! parentheses their operators need; a name that a hygiene rename made is
//! written with `@`, like `tmp@1`.

use super::{
    DataConstructor, DataDecl, EffectDecl, FnDecl, Handler, InductiveDecl, InferCondition,
    Instance, MatchArm, Pattern, Stmt, SurfaceTerm, TermKind, TheoremDecl,
};
use crate::macros::scope::SEP;
use crate::span::Span;

pub fn print_stmts(stmts: &[Stmt]) -> String {
    let mut p = Printer::default();
    let stmts: Vec<Stmt> = written(stmts).cloned().collect();
    let items: Vec<&Stmt> = stmts.iter().collect();
    p.stmts(0, &items);
    p.out
}

/// The text of a declaration of `name`: a name with a path (`a::b::T`) is written as it is, so
/// `decl` already names it in full.
pub fn in_modules_text(_name: &str, decl: &str) -> String {
    decl.to_string()
}

/// The statements as written: types of an `extern` block are printed in
/// the block, not as the injected decls the checkers see.
fn written(stmts: &[Stmt]) -> impl Iterator<Item = &Stmt> {
    stmts.iter().filter(move |s| match s {
        Stmt::Struct(d) if d.host => false,
        Stmt::Struct(d) | Stmt::Enum(d) => !stmts.iter().any(|e| {
            matches!(
                e,
                Stmt::Extern {
                    structs,
                    enums,
                    ..
                } if structs.iter().any(|x| x.name == d.name)
                    || enums.iter().any(|x| x.name == d.name)
            )
        }),
        _ => true,
    })
}

pub fn print_term(t: &SurfaceTerm) -> String {
    print_term_with(t, &|_| None)
}

/// Prints a term, allowing a caller to supply an atomic spelling for selected
/// occurrences. The callback does not change the term being printed.
pub fn print_term_with(
    t: &SurfaceTerm,
    spelling: &dyn Fn(&SurfaceTerm) -> Option<String>,
) -> String {
    let mut p = Printer {
        spelling: Some(spelling),
        ..Printer::default()
    };
    p.term(0, t, 0);
    p.out
}

/// How tightly an operator binds: a larger number binds tighter.
fn binary(op: &str) -> Option<u8> {
    Some(match op {
        "=" => 1,
        "||" => 2,
        "&&" => 3,
        "==" | "!=" | "<" | ">" | "<=" | ">=" => 4,
        "+" | "-" => 5,
        "*" | "/" | "%" => 6,
        _ => return None,
    })
}

/// Whether the operators chain: `=` and the comparisons do not.
fn chains(op: &str) -> bool {
    !matches!(op, "=" | "==" | "!=" | "<" | ">" | "<=" | ">=")
}

/// Whether `t` is `a && b` under `||` or `a || b` under `&&`, which is written in parentheses.
fn mixes(op: &str, t: &SurfaceTerm) -> bool {
    let other = match op {
        "&&" => "||",
        "||" => "&&",
        _ => return false,
    };
    matches!(&*t.kind, TermKind::App { function, arguments }
        if arguments.len() == 2
            && matches!(&*function.kind, TermKind::Var(n) if n.split(SEP).next() == Some(other)))
}

const UNARY: u8 = 7;
const POSTFIX: u8 = 8;

#[derive(Default)]
struct Printer<'a> {
    spelling: Option<&'a dyn Fn(&SurfaceTerm) -> Option<String>>,
    out: String,
    /// The next function is also a macro: `macro fn m(…)`.
    macro_next: bool,
}

/// The words a name cannot be spelled as unless it is written `r#name`.
pub const RESERVED: &[&str] = &[
    "theorem",
    "def",
    "import",
    "mutual",
    "axiom",
    "inductive",
    "from",
    "decreasing_by",
    "opaque",
    "ghost",
    "eqn",
    "by",
    "let",
    "var",
    "fn",
    "return",
    "while",
    "for",
    "in",
    "loop",
    "break",
    "continue",
    "if",
    "else",
    "match",
    "struct",
    "enum",
    "effect",
    "handle",
    "with",
    "perform",
    "copy",
    "shared",
    "borrow",
    "borrows",
    "affine",
    "linear",
    "resume",
    "direct",
    "mut",
    "coerce",
    "pub",
    "module",
    "where",
    "class",
    "instance",
    "infer",
    "extern",
    "type",
    "true",
    "false",
    "macro",
    "quote",
];

/// A name where it is declared or used: `r#match` for a name spelled like a reserved word. A path
/// is written as it is (`match::Expr`): the lexer reads `match::Expr` as one name, so no segment of
/// it is taken for a reserved word, and `r#` stands only before a name on its own.
pub fn raw(n: &str) -> String {
    if !n.contains("::") && RESERVED.contains(&n) {
        format!("r#{n}")
    } else {
        n.to_string()
    }
}

/// An effect row as a set expression: `{A, B}`, a row variable `e`, or `{A} ∪ e`.
fn row_set(row: &[super::Name]) -> String {
    let labels: Vec<&str> = row
        .iter()
        .filter(|e| e.row_variable().is_none())
        .map(|n| n.as_str())
        .collect();
    let vars: Vec<String> = row
        .iter()
        .filter_map(|e| e.row_variable().map(|n| n.to_string()))
        .collect();
    let mut out = String::new();
    if !labels.is_empty() || vars.is_empty() {
        out.push_str(&format!("{{{}}}", labels.join(", ")));
    }
    for v in vars {
        if !out.is_empty() {
            out.push_str(" ∪ ");
        }
        out.push_str(&v);
    }
    out
}

fn name(n: &str) -> String {
    match n.split_once(SEP) {
        Some((base, marks)) => format!("{}@{marks}", raw(base)),
        None => raw(n),
    }
}

/// A text as a literal that reads back as it.
/// An arm's operation with its instance: `ask<Text, i64>`, `∀ A. show<A>`.
pub fn arm_head(effect: &str, instance: &Instance) -> String {
    let mut out = String::new();
    if !instance.forall.is_empty() {
        out.push_str(&format!(
            "∀ {}. ",
            instance
                .forall
                .iter()
                .map(|n| n.as_str())
                .collect::<Vec<_>>()
                .join(", ")
        ));
    }
    out.push_str(effect);
    if !instance.args.is_empty() {
        let args: Vec<String> = instance.args.iter().map(print_term).collect();
        out.push_str(&format!("<{}>", args.join(", ")));
    }
    out
}

pub fn quoted(t: &str) -> String {
    let mut s = String::from("\"");
    for c in t.chars() {
        match c {
            '"' => s.push_str("\\\""),
            '\\' => s.push_str("\\\\"),
            '\n' => s.push_str("\\n"),
            '\t' => s.push_str("\\t"),
            '\r' => s.push_str("\\r"),
            '\0' => s.push_str("\\0"),
            c => s.push(c),
        }
    }
    s.push('"');
    s
}

impl Printer<'_> {
    fn w(&mut self, s: &str) {
        self.out.push_str(s);
    }

    fn indent(&mut self, level: usize) {
        for _ in 0..level {
            self.out.push_str("  ");
        }
    }

    fn list<T>(&mut self, items: &[T], mut each: impl FnMut(&mut Self, &T)) {
        for (i, x) in items.iter().enumerate() {
            if i > 0 {
                self.w(", ");
            }
            each(self, x);
        }
    }

    /// `level` is the indent of the line the term starts on; `outer` the
    /// binding power the context asks of it.
    fn term(&mut self, level: usize, t: &SurfaceTerm, outer: u8) {
        if let Some(text) = self.spelling.and_then(|spell| spell(t)) {
            self.w(&text);
            return;
        }
        match &*t.kind {
            TermKind::Declaration(_) => self.w("<declaration reference>"),
            TermKind::Var(n) if prelude_is(n, "Star") || t.is_unit() => self.w("#()"),
            // `A × B × C`: the members of the `Pair`s nested to the right. A member that is
            // itself a product is in parentheses, `(A × B) × C`.
            TermKind::App { .. } if let Some(ts) = t.product_type_members() => {
                self.paren_if(outer > 0, |p| {
                    for (i, x) in ts.iter().enumerate() {
                        if i > 0 {
                            p.w(" × ");
                        }
                        p.term(level, x, 1);
                    }
                })
            }
            // `#(a, b, c)`: the members of the `Pair::Mk`s nested to the right.
            TermKind::App { .. } if let Some(items) = t.product_value_members() => {
                self.w("#(");
                self.list(&items, |p, x| p.term(level, x, 0));
                self.w(")");
            }
            TermKind::Var(n) => self.w(&name(n)),
            TermKind::Nat(n) | TermKind::Float(n) => self.w(n),
            TermKind::Text(s) => self.w(&quoted(s)),
            TermKind::Row(row) => {
                self.w("!");
                self.w(&row_set(row));
            }
            TermKind::Bool(b) => self.w(if *b { "true" } else { "false" }),
            TermKind::App {
                function,
                arguments,
            } => self.app(level, function, arguments, outer),
            // `(P) -> False` is written `¬P`, which reads back to it.
            TermKind::Pi {
                params,
                result,
                effects: None,
                ..
            } if params.len() == 1
                && params[0].0.as_ref().is_none_or(|n| n.starts_with("_'"))
                && matches!(&*result.kind, TermKind::Var(n) if crate::bindings::is_library(n, "False") || prelude_is(n, "False")) =>
            {
                self.paren_if(outer > 0 && outer != UNARY, |p| {
                    p.w("¬");
                    p.term(level, &params[0].1, UNARY);
                });
            }
            TermKind::Pi {
                params,
                unused,
                result,
                effects,
            } => {
                self.paren_if(outer > 0, |p| {
                    p.w("(");
                    for (i, (n, ty)) in params.iter().enumerate() {
                        if i > 0 {
                            p.w(", ");
                        }
                        // `_'2581` is the name the checker gave a `_`, which
                        // binds nothing: it is left out like `_` written as
                        // `(Nat) -> Prop`.
                        if let Some(n) = n.as_ref().filter(|n| !n.starts_with("_'")) {
                            if unused.get(i).is_some_and(|u| u.is_some()) {
                                p.w("^");
                            }
                            p.w(&name(n));
                            p.w(": ");
                        }
                        p.term(level, ty, 0);
                    }
                    p.w(") -> ");
                    p.term(level, result, 0);
                    if let Some(e) = effects {
                        p.w(" ! ");
                        p.w(&row_set(e));
                    }
                });
            }
            TermKind::Exists {
                binder,
                unused,
                domain,
                body,
            } => self.paren_if(outer > 0, |p| {
                p.w("∃ ");
                if unused.is_some() {
                    p.w("^");
                }
                p.w(&format!("{}: ", name(binder)));
                p.term(level, domain, 0);
                p.w(". ");
                p.term(level, body, 0);
            }),
            TermKind::Lam {
                params,
                unused_params,
                body,
                types,
            } => self.paren_if(outer > 0, |p| {
                match params.as_slice() {
                    [one] if types.is_empty() => {
                        if unused_params.first().is_some_and(|u| u.is_some()) {
                            p.w("^");
                        }
                        p.w(&name(one));
                    }
                    many => {
                        p.w("(");
                        for (i, n) in many.iter().enumerate() {
                            if i > 0 {
                                p.w(", ");
                            }
                            if unused_params.get(i).is_some_and(|u| u.is_some()) {
                                p.w("^");
                            }
                            p.w(&name(n));
                            if let Some(Some(ty)) = types.get(i) {
                                p.w(": ");
                                p.term(level, ty, 0);
                            }
                        }
                        p.w(")");
                    }
                }
                p.w(" => ");
                p.term(level, body, 0);
            }),
            TermKind::BorrowLam { borrows, lam } => {
                if let TermKind::Lam {
                    params,
                    body,
                    types,
                ..
            } = &*lam.kind
                {
                    self.paren_if(outer > 0, |p| {
                        p.w("(");
                        for (i, n) in params.iter().enumerate() {
                            if i > 0 {
                                p.w(", ");
                            }
                            // `(&x) => e` is not a closure parameter: an untyped
                            // one is written `x`, and the type says it borrows.
                            let typed = matches!(types.get(i), Some(Some(_)));
                            let borrow = borrows.get(i).copied().flatten().filter(|_| typed);
                            p.param(level, n, borrow, types.get(i));
                        }
                        p.w(") => ");
                        p.term(level, body, 0);
                    });
                } else {
                    self.term(level, lam, outer);
                }
            }
            TermKind::Union(ts) => self.paren_if(outer > 0, |p| {
                for (i, x) in ts.iter().enumerate() {
                    if i > 0 {
                        p.w(" | ");
                    }
                    p.term(level, x, 1);
                }
            }),
            TermKind::Tagged { tag, term } => {
                self.w(&format!("@{tag} "));
                self.term(level, term, UNARY);
            }
            TermKind::If {
                condition,
                then,
                otherwise,
            } => {
                self.w("if ");
                self.cond(level, condition);
                self.w(" ");
                self.braced(level, then);
                if let Some(e) = otherwise {
                    self.w(" else ");
                    match &*e.kind {
                        TermKind::If { .. } => self.term(level, e, 0),
                        _ => self.braced(level, e),
                    }
                }
            }
            TermKind::Field { base, name: field } => {
                self.term(level, base, POSTFIX);
                self.w(".");
                self.w(&raw(field));
            }
            TermKind::Ascribe { term, ty } => {
                self.w("(");
                self.term(level, term, 0);
                self.w(": ");
                self.term(level, ty, 0);
                self.w(")");
            }
            TermKind::Block(stmts) => self.block(level, stmts),
            TermKind::Perform { effect, args } => {
                self.w(&format!("perform {effect}("));
                self.list(args, |p, a| p.term(level, a, 0));
                self.w(")");
            }
            TermKind::Handle { body, handlers } => {
                self.w("handle ");
                self.braced(level, body);
                self.w(" with {\n");
                for h in handlers {
                    self.indent(level + 1);
                    self.handler(level + 1, h);
                    self.w("\n");
                }
                self.indent(level);
                self.w("}");
            }
            TermKind::Budget { limit, steps, body } => {
                self.w("perform ");
                self.w(limit.operation());
                self.w("(");
                self.term(level, steps, 0);
                self.w(", () => ");
                self.braced(level, body);
                self.w(")");
            }
            TermKind::Match {
                scrutinee,
                result,
                binder,
                binder_unused,
                arms,
            } => {
                // `⊢ G from match x { … }`: the result type is the goal written before it.
                if let Some(r) = result {
                    self.w("(⊢ ");
                    self.term(level, r, 0);
                    self.w(" from ");
                }
                self.w("match ");
                self.cond(level, scrutinee);
                if let Some(h) = binder {
                    self.w(" eqn ");
                    if binder_unused.is_some() {
                        self.w("^");
                    }
                    self.w(&format!("{h}"));
                }
                self.w(" {\n");
                for a in arms {
                    self.indent(level + 1);
                    self.arm(level + 1, a);
                    self.w("\n");
                }
                self.indent(level);
                self.w("}");
                if result.is_some() {
                    self.w(")");
                }
            }
            TermKind::Hole(h) => self.w(&format!("?{h}")),
            TermKind::Step(s) => {
                self.w(&format!("by {}!(", s.tactic));
                if !is_unit(&s.arg) {
                    self.term(level, &s.arg, 0);
                }
                self.w(")");
                if let Some(b) = &s.before {
                    self.w(": ");
                    self.term(level, b, 0);
                }
                if s.arms.is_empty() {
                    self.w(" {}");
                    return;
                }
                self.w(" {\n");
                for a in &s.arms {
                    self.indent(level + 1);
                    for (i, (n, t)) in a.binders.iter().enumerate() {
                        if i > 0 {
                            self.w(", ");
                        }
                        if a.unused_binders.get(i).is_some_and(|u| u.is_some()) {
                            self.w("^");
                        }
                        self.w(&format!("{n}: "));
                        self.term(level + 1, t, 0);
                    }
                    self.w(if a.binders.is_empty() {
                        "⊢ "
                    } else {
                        " ⊢ "
                    });
                    self.term(level + 1, &a.goal, 0);
                    self.w(" from ");
                    self.term(level + 1, &a.body, 0);
                    self.w("\n");
                }
                self.indent(level);
                self.w("}");
            }
            // `f(<x: v>, …)`: the implicit arguments named, carried first in a
            // call as a record of the internal name, are written as the source
            // writes them.
            TermKind::Record {
                name: n,
                fields,
                base: None,
            } if n.spelling() == Some(crate::IMPLICITS) => {
                self.w("<");
                self.list(fields, |p, (f, v)| {
                    p.w(&format!("{}: ", raw(f)));
                    p.term(level, v, 0);
                });
                self.w(">");
            }
            TermKind::Record {
                name: n,
                fields,
                base,
            } => {
                self.w(&format!("{} {{ ", name(n)));
                self.list(fields, |p, (f, v)| {
                    p.w(&format!("{}: ", raw(f)));
                    p.term(level, v, 0);
                });
                if let Some(b) = base {
                    self.w(", ..");
                    self.term(level, b, 0);
                }
                self.w(" }");
            }
            TermKind::Borrow {
                mutable,
                orig,
                rc,
                term,
            } => {
                self.w("&");
                if *rc {
                    self.w("rc ");
                } else if *mutable {
                    self.w("mut ");
                }
                if *orig {
                    self.w("orig ");
                }
                self.term(level, term, UNARY);
            }
            TermKind::FnKind { kind, ty } => {
                self.w(&format!("{kind} "));
                self.term(level, ty, 1);
            }
            TermKind::SyntaxLit(lit) => {
                let n = lit.name.clone().unwrap_or_default();
                if lit.text.contains('\n') {
                    self.w(&format!("```{n}\n{}```", lit.text));
                } else if lit.text.contains('`') {
                    self.w(&format!("{n}<`{}`>", lit.text));
                } else {
                    self.w(&format!("{n}`{}`", lit.text));
                }
            }
            TermKind::MacroCall { name: n, arg } => {
                self.w(&format!("{n}!("));
                if !is_unit(arg) {
                    self.term(level, arg, 0);
                }
                self.w(")");
            }
            TermKind::Quote { stmts, body } => {
                self.w(if *stmts { "quote stmts " } else { "quote " });
                self.block(level, body);
            }
            TermKind::Splice(e) => {
                self.w("$(");
                self.term(level, e, 0);
                self.w(")");
            }
            TermKind::Other(k) => self.w(&format!("<{k}>")),
        }
    }

    /// A parameter, `x: T`. A borrowed one is written `x: &T` or `x: &mut T`,
    /// the borrow on its type; without a type it is `&x`, as a pattern.
    fn unused_mark(&mut self, unused: Option<&Option<Span>>) {
        if unused.is_some_and(|u| u.is_some()) {
            self.w("^");
        }
    }

    fn param(
        &mut self,
        level: usize,
        n: &super::Name,
        borrow: Option<bool>,
        ty: Option<&Option<SurfaceTerm>>,
    ) {
        self.param_marked(level, n, borrow, ty, None);
    }

    fn param_marked(
        &mut self,
        level: usize,
        n: &super::Name,
        borrow: Option<bool>,
        ty: Option<&Option<SurfaceTerm>>,
        unused: Option<&Option<Span>>,
    ) {
        let mark = match borrow {
            Some(true) => "&mut ",
            Some(false) => "&",
            None => "",
        };
        match ty {
            Some(Some(ty)) => {
                self.unused_mark(unused);
                self.w(&name(n));
                self.w(": ");
                self.w(mark);
                self.term(level, ty, if mark.is_empty() { 0 } else { UNARY });
            }
            _ => {
                self.w(mark);
                self.unused_mark(unused);
                self.w(&name(n));
            }
        }
    }

    fn paren_if(&mut self, yes: bool, f: impl FnOnce(&mut Self)) {
        if yes {
            self.w("(");
        }
        f(self);
        if yes {
            self.w(")");
        }
    }

    fn app(&mut self, level: usize, function: &SurfaceTerm, args: &[SurfaceTerm], outer: u8) {
        // `Eq(T, a, b)` is written `a = b`, which reads back to it with `T` found from the sides.
        if let (TermKind::Var(n), [_, a, b]) = (&*function.kind, args) {
            if prelude_eq(n) && eq_readable(a, b) {
                let eq = SurfaceTerm::app("=", vec![a.clone(), b.clone()], function.span);
                if let TermKind::App {
                    function,
                    arguments,
                } = &*eq.kind
                {
                    return self.app(level, function, arguments, outer);
                }
            }
        }
        if let TermKind::Var(marked) = &*function.kind {
            let op: &str = marked.split(SEP).next().unwrap_or(marked.as_ref());
            if let (Some(prec), [a, b]) = (binary(op), args) {
                self.paren_if(outer > prec, |p| {
                    // Left associative: the right side asks for more. `=` and the comparisons do
                    // not chain, so their left side asks for more too. `&&` and `||` mixed are
                    // parenthesized.
                    let left = if mixes(op, a) {
                        POSTFIX
                    } else if chains(op) {
                        prec
                    } else {
                        prec + 1
                    };
                    let right = if mixes(op, b) { POSTFIX } else { prec + 1 };
                    p.term(level, a, left);
                    p.w(&format!(" {op} "));
                    p.term(level, b, right);
                });
                return;
            }
            if let (true, [a]) = (op == "-", args) {
                self.paren_if(outer > UNARY, |p| {
                    p.w(op);
                    p.term(level, a, UNARY);
                });
                return;
            }
        }
        self.term(level, function, POSTFIX);
        self.w("(");
        self.list(args, |p, a| p.term(level, a, 0));
        self.w(")");
    }

    /// `{ term }` for a branch or a body: a block is written as it is.
    fn braced(&mut self, level: usize, t: &SurfaceTerm) {
        match &*t.kind {
            TermKind::Block(stmts) => self.block(level, stmts),
            _ => {
                self.w("{ ");
                self.term(level, t, 0);
                self.w(" }");
            }
        }
    }

    /// An expression before a block (the condition of `if` and `while`, a `match`'s
    /// scrutinee): a struct literal there is written in parentheses.
    fn cond(&mut self, level: usize, t: &SurfaceTerm) {
        if ends_in_record(t) {
            self.w("(");
            self.term(level, t, 0);
            self.w(")");
        } else {
            self.term(level, t, 0);
        }
    }

    fn block(&mut self, level: usize, stmts: &[Stmt]) {
        // `loop { … }` is read as a block of this one statement.
        if let [Stmt::Loop { body }] = stmts {
            self.w("loop ");
            self.braced(level, body);
            return;
        }
        if stmts.is_empty() {
            self.w("{}");
            return;
        }
        self.w("{\n");
        for s in written(stmts) {
            self.stmt(level + 1, s);
        }
        self.indent(level);
        self.w("}");
    }

    fn arm(&mut self, level: usize, a: &MatchArm) {
        self.pattern(&a.pattern);
        if let Some(g) = &a.guard {
            self.w(" if ");
            self.term(level, g, 0);
        }
        self.w(" => ");
        if let Some(g) = &a.goal {
            self.w("⊢ ");
            self.term(level, g, 0);
            self.w(" from ");
        }
        self.term(level, &a.body, 0);
    }

    fn handler(&mut self, level: usize, h: &Handler) {
        match h {
            Handler::Return { pattern, body } => {
                self.w("return ");
                self.pattern(pattern);
                self.w(" => ");
                self.term(level, body, 0);
            }
            Handler::Operation {
                effect,
                instance,
                patterns,
                cont,
                cont_unused,
                guard,
                body,
            } => {
                self.w(&arm_head(effect, instance));
                self.w("(");
                self.list(patterns, |p, x| p.pattern(x));
                self.w(")");
                if let Some(k) = cont {
                    self.w(", ");
                    if cont_unused.is_some() {
                        self.w("^");
                    }
                    self.w(&name(k));
                }
                if let Some(g) = guard {
                    self.w(" if ");
                    self.term(level, g, 0);
                }
                self.w(" => ");
                self.term(level, body, 0);
            }
        }
    }

    fn pattern(&mut self, p: &Pattern) {
        match p {
            Pattern::Wild => self.w("_"),
            Pattern::Bind { name: n, unused } => {
                if unused.is_some() {
                    self.w("^");
                }
                self.w(&name(n));
            }
            Pattern::Int(i) => self.w(&i.to_string()),
            Pattern::Bool(b) => self.w(if *b { "true" } else { "false" }),
            Pattern::Text(t) => self.w(&quoted(t)),
            Pattern::Ctor { name: n, args } if args.is_empty() && prelude_is(n, "Star") => {
                self.w("#()")
            }
            Pattern::Ctor { .. } if let Some((tag, inner)) = p.label() => {
                self.w(&format!("@{tag} "));
                self.pattern(inner);
            }
            Pattern::Ctor { .. } if let Some(items) = p.product_members() => {
                self.w("#(");
                self.list(&items, |p, x| p.pattern(x));
                self.w(")");
            }
            Pattern::Ctor { name: n, args } => {
                self.w(&name(n));
                // `C<n: m>(…)`: the implicit arguments named come first, as a
                // record of the internal name.
                let args = match args.split_first() {
                    Some((Pattern::Record { name: r, fields }, rest))
                        if r.as_str() == crate::IMPLICITS =>
                    {
                        self.w("<");
                        self.list(fields, |p, (f, x)| {
                            p.w(&format!("{}: ", raw(f)));
                            p.pattern(x);
                        });
                        self.w(">");
                        rest
                    }
                    _ => args.as_slice(),
                };
                if !args.is_empty() {
                    self.w("(");
                    self.list(args, |p, a| p.pattern(a));
                    self.w(")");
                }
            }
            Pattern::Record { name: n, fields } => {
                self.w(&format!("{} {{ ", name(n)));
                self.list(fields, |p, (f, x)| {
                    p.w(&format!("{}: ", raw(f)));
                    p.pattern(x);
                });
                self.w(" }");
            }
            Pattern::Typed { name: n, ty, unused } => {
                if unused.is_some() {
                    self.w("^");
                }
                self.w(&format!("{}: ", name(n)));
                // A union is braced, as a bare `|` after the type would be read as
                // alternatives.
                if matches!(&*ty.kind, TermKind::Union(_)) {
                    self.w("{");
                    self.term(0, ty, 0);
                    self.w("}");
                } else {
                    self.term(0, ty, 0);
                }
            }
            Pattern::Other(k) => self.w(&format!("<{k}>")),
        }
    }

    /// The statements one after the other; a function followed by its registration as a macro is
    /// written `macro fn`.
    fn stmts(&mut self, level: usize, items: &[&Stmt]) {
        let mut i = 0;
        while i < items.len() {
            if let (
                Stmt::Fn(f),
                Some(Stmt::Macro {
                    name: m, function, ..
                }),
            ) = (items[i], items.get(i + 1).copied())
                && m == f.name.as_str()
                && function == f.name.as_str()
            {
                self.macro_next = true;
                self.stmt(level, items[i]);
                i += 2;
                continue;
            }
            self.stmt(level, items[i]);
            i += 1;
        }
    }

    fn infer_condition(&mut self, condition: &InferCondition, outer: u8) {
        let precedence = match condition {
            InferCondition::Parameter(_) => 3,
            InferCondition::And(_, _) => 2,
            InferCondition::Or(_, _) => 1,
        };
        if precedence < outer {
            self.w("(");
        }
        match condition {
            InferCondition::Parameter(parameter) => self.w(&name(parameter.as_str())),
            InferCondition::And(left, right) => {
                self.infer_condition(left, precedence);
                self.w(" ∧ ");
                self.infer_condition(right, precedence + 1);
            }
            InferCondition::Or(left, right) => {
                self.infer_condition(left, precedence);
                self.w(" ∨ ");
                self.infer_condition(right, precedence + 1);
            }
        }
        if precedence < outer {
            self.w(")");
        }
    }

    fn stmt(&mut self, level: usize, s: &Stmt) {
        self.indent(level);
        if !matches!(s, Stmt::Attributed { .. })
            && let Some(vis) = s.vis()
        {
            self.w(vis.written());
        }
        match s {
            Stmt::Let {
                name: n,
                ty,
                value,
                borrow,
                borrow_mut,
                stack,
                unused,
            } => {
                match stack {
                    Some(word) => self.w(&format!("let({word}) ")),
                    None => self.w("let "),
                }
                if *borrow {
                    self.w(if *borrow_mut { "&mut " } else { "&" });
                }
                if unused.is_some() {
                    self.w("^");
                }
                self.w(&name(n));
                if let Some(ty) = ty {
                    self.w(": ");
                    self.term(level, ty, 0);
                }
                self.w(" := ");
                self.term(level, value, 0);
            }
            Stmt::Var {
                name: n,
                ty,
                value,
                borrow,
                stack,
                unused,
            } => {
                match stack {
                    Some(word) => self.w(&format!("var({word}) ")),
                    None => self.w("var "),
                }
                if *borrow {
                    self.w("&");
                }
                if unused.is_some() {
                    self.w("^");
                }
                self.w(&name(n));
                if let Some(ty) = ty {
                    self.w(": ");
                    self.term(level, ty, 0);
                }
                self.w(" := ");
                self.term(level, value, 0);
            }
            Stmt::Assign {
                name: n,
                place,
                value,
                deref,
            } => {
                if deref.is_some() {
                    self.w("*");
                }
                match place {
                    Some(place) => self.term(level, place, 0),
                    None => self.w(&name(n)),
                }
                self.w(" := ");
                self.term(level, value, 0);
            }
            Stmt::Fn(f) => {
                if std::mem::take(&mut self.macro_next) {
                    self.w("macro ");
                }
                self.function(level, f, true)
            }
            Stmt::Theorem(t) => {
                self.w(if t.body.is_some() {
                    "theorem "
                } else {
                    "axiom "
                });
                self.theorem_head(level, t);
                if let Some(b) = &t.body {
                    self.w(" ");
                    self.braced(level, b);
                }
            }
            Stmt::Def(t) => {
                self.w("def ");
                self.theorem_head(level, t);
                if let Some(b) = &t.body {
                    self.w(" := ");
                    self.term(level, b, 0);
                }
            }
            Stmt::Called {
                call, generates, ..
            } => {
                self.term(level, call, 0);
                self.w(&format!(" {}", generates.shown()));
            }
            Stmt::Attributed {
                name,
                arg,
                generates,
                replace,
                stmt,
                ..
            } => {
                self.w(&format!("@{name}!("));
                self.term(level, arg, 0);
                self.w(")");
                let mut list: Vec<String> = replace
                    .iter()
                    .map(|r| format!("{} {} {}", r.word, r.kind, r.name))
                    .collect();
                list.extend(generates.items.iter().map(|(k, n)| format!("{k} {n}")));
                if !list.is_empty() {
                    self.w(&format!(" => {}", list.join(", ")));
                }
                self.w("\n");
                self.stmt(level, stmt);
            }
            Stmt::Mutual { items, .. } => {
                self.w("mutual {\n");
                for i in items {
                    self.stmt(level + 1, i);
                }
                self.indent(level);
                self.w("}");
            }
            Stmt::Import {
                path,
                module,
                names,
                ..
            } => {
                let target = if *module { path.clone() } else { quoted(path) };
                let list = match names {
                    Some(names) => format!(
                        " {{ {} }}",
                        names
                            .iter()
                            .map(|(n, _)| raw(n))
                            .collect::<Vec<_>>()
                            .join(", ")
                    ),
                    None => String::new(),
                };
                self.w(&format!("import {target}{list}"))
            }
            Stmt::Reexport { module, names, .. } => {
                let names = names.iter().map(|(n, _)| raw(n)).collect::<Vec<_>>();
                self.w(&format!(
                    "pub import {} {{ {} }}",
                    raw(module),
                    names.join(", ")
                ));
            }
            Stmt::Inductive(i) => self.inductive(level, i),
            Stmt::Module {
                name: n,
                vis,
                items,
                ..
            } => {
                self.w(&format!("{}module {} {{\n", vis.written(), raw(n)));
                let items: Vec<&Stmt> = items.iter().collect();
                self.stmts(level + 1, &items);
                self.indent(level);
                self.w("}");
            }
            Stmt::Effect(e) => self.effect(level, e),
            Stmt::Struct(d) => self.data(level, "struct", d),
            Stmt::Enum(d) => self.data(level, "enum", d),
            Stmt::Class(c) => {
                self.w(&format!("class {}(", c.name));
                for (index, (name, ty)) in c.parameters.iter().enumerate() {
                    if index > 0 {
                        self.w(", ");
                    }
                    if c.unused_parameters.get(index).is_some_and(|u| u.is_some()) {
                        self.w("^");
                    }
                    self.w(&format!("{name}: "));
                    if index == 0
                        && let Some(bound) = &c.bound
                    {
                        self.w(bound);
                    } else {
                        self.term(level, ty, 0);
                    }
                }
                self.w(")");
                if !c.parents.is_empty() {
                    self.w(" where ");
                    self.list(&c.parents, |p, parent| {
                        p.w(&format!("{}(", parent.class));
                        p.term(level, &parent.ty, 0);
                        for argument in &parent.arguments {
                            p.w(", ");
                            p.term(level, argument, 0);
                        }
                        p.w(")");
                    });
                }
                self.w(" {\n");
                for m in &c.methods {
                    self.indent(level + 1);
                    self.function(level + 1, m, false);
                    self.w("\n");
                }
                self.indent(level);
                self.w("}");
            }
            Stmt::Instance(i) => {
                self.w("instance");
                if !i.generics.is_empty() {
                    self.w("<");
                    for (index, name) in i.generics.iter().enumerate() {
                        if index > 0 {
                            self.w(", ");
                        }
                        if i.unused_generics.get(index).is_some_and(|u| u.is_some()) {
                            self.w("^");
                        }
                        self.w(&name.to_string());
                        if let Some(bound) = i.bounds.get(index).and_then(Option::as_ref) {
                            self.w(&format!(": {bound}"));
                        } else if let Some(ty) = i.generic_types.get(index)
                            && !matches!(&*ty.kind, TermKind::Var(n) if n.as_str() == "Type")
                        {
                            self.w(": ");
                            self.term(level, ty, 0);
                        }
                    }
                    self.w(">");
                }
                self.w(&format!(" {}(", i.class));
                self.term(level, &i.head, 0);
                for arg in &i.arguments {
                    self.w(", ");
                    self.term(level, arg, 0);
                }
                self.w(")");
                if let Some(condition) = &i.infer_from {
                    self.w(" infer from ");
                    self.infer_condition(condition, 0);
                }
                if !i.where_.is_empty() {
                    self.w(" where ");
                    self.list(&i.where_, |p, c| {
                        p.w(&format!("{}(", c.class));
                        p.term(level, &c.ty, 0);
                        for arg in &c.arguments {
                            p.w(", ");
                            p.term(level, arg, 0);
                        }
                        p.w(")");
                    });
                }
                self.w(" {\n");
                for m in &i.methods {
                    self.indent(level + 1);
                    self.function(level + 1, m, true);
                    self.w("\n");
                }
                self.indent(level);
                self.w("}");
            }
            Stmt::Extern {
                fns,
                instances,
                types,
                structs,
                enums,
                ..
            } => {
                self.w("extern {\n");
                for t in types {
                    self.indent(level + 1);
                    self.w(t.vis.written());
                    match t.kind.as_deref() {
                        Some(k) => self.w(&format!("type({k}) ")),
                        None => self.w("type "),
                    }
                    self.w(&format!("{}\n", t.name));
                }
                for d in structs {
                    self.indent(level + 1);
                    self.data(level + 1, "struct", d);
                    self.w("\n");
                }
                for d in enums {
                    self.indent(level + 1);
                    self.data(level + 1, "enum", d);
                    self.w("\n");
                }
                for i in instances {
                    self.indent(level + 1);
                    self.w(&format!("instance {}(", i.class));
                    self.term(level + 1, &i.ty, 0);
                    self.w(")\n");
                }
                for f in fns {
                    self.indent(level + 1);
                    self.w(f.vis.written());
                    let with_body = !matches!(&*f.body.kind, TermKind::Other(_));
                    self.function(level + 1, f, with_body);
                    self.w("\n");
                }
                self.indent(level);
                self.w("}");
            }
            Stmt::While { condition, body } => {
                self.w("while ");
                self.cond(level, condition);
                self.w(" ");
                self.braced(level, body);
            }
            Stmt::For {
                pattern,
                source,
                body,
            } => {
                self.w("for ");
                self.pattern(pattern);
                self.w(" in ");
                self.cond(level, source);
                self.w(" ");
                self.braced(level, body);
            }
            Stmt::Loop { body } => {
                self.w("loop ");
                self.braced(level, body);
            }
            Stmt::Break(v) => {
                self.w("break");
                if let Some(v) = v {
                    self.w(" ");
                    self.term(level, v, 0);
                }
            }
            Stmt::Continue => self.w("continue"),
            Stmt::Return(v) => {
                self.w("return");
                if let Some(v) = v {
                    self.w(" ");
                    self.term(level, v, 0);
                }
            }
            Stmt::Expr(t) => self.term(level, t, 0),
            Stmt::Syntax {
                name: n,
                grammar,
                inductive,
                generates,
                uses,
                ..
            } => {
                let macro_name = if *inductive {
                    "inductive_syntax!"
                } else {
                    "syntax!"
                };
                self.w(&format!("{macro_name}({n}, ```par\n{}```", grammar.text));
                if !uses.is_empty() {
                    let with: Vec<String> = uses
                        .iter()
                        .map(|u| format!("{}: {}", u.role, u.function))
                        .collect();
                    self.w(&format!(", with({})", with.join(", ")));
                }
                self.w(")");
                if generates.written {
                    self.w(&format!(" {}", generates.shown()));
                }
            }
            // The registration of a function written `macro fn` is printed with the function.
            Stmt::Macro { name: n, .. } => self.w(&format!("<macro {n}>")),
            Stmt::Other(k, _) => self.w(&format!("<{k}>")),
        }
        self.w("\n");
    }

    /// `(A: Type, B: Type)`: the parameters of a type declaration.
    fn type_params(
        &mut self,
        params: &[super::Name],
        rows: &[bool],
        unused: &[Option<Span>],
    ) {
        if params.is_empty() {
            return;
        }
        self.w("(");
        for (i, g) in params.iter().enumerate() {
            if i > 0 {
                self.w(", ");
            }
            if unused.get(i).is_some_and(|u| u.is_some()) {
                self.w("^");
            }
            let row = rows.get(i).copied().unwrap_or(false);
            if row {
                self.w(&format!("!{g}"));
            } else {
                self.w(&format!("{g}: Type"));
            }
        }
        self.w(")");
    }

    fn function(&mut self, level: usize, f: &FnDecl, with_body: bool) {
        if f.opaque {
            self.w("opaque ");
        }
        if f.ghost {
            self.w("ghost ");
        }
        self.w("fn ");
        if f.unused.is_some() {
            self.w("^");
        }
        self.w(&raw(&f.name));
        if !f.generics.is_empty() {
            self.w("<");
            for (i, g) in f.generics.iter().enumerate() {
                if i > 0 {
                    self.w(", ");
                }
                if f.unused_generics.get(i).is_some_and(|u| u.is_some()) {
                    self.w("^");
                }
                let bound = f.bounds.get(i).and_then(|b| b.as_deref());
                let row = f.rows.get(i).copied().unwrap_or(false);
                let typed = f.generic_types.get(i).filter(|ty| {
                    fn kind(t: &SurfaceTerm) -> bool {
                        match &*t.kind {
                            TermKind::Var(n) => {
                                n.as_str() == "Type"
                                    || n.sort_symbol().is_some_and(|s| {
                                        matches!(s, crate::identity::SortSymbol::Type(_))
                                    })
                            }
                            TermKind::Pi { params, result, .. } => {
                                params.iter().all(|(_, t)| kind(t)) && kind(result)
                            }
                            _ => false,
                        }
                    }
                    !row && !kind(ty)
                });
                if let Some(ty) = typed {
                    self.w(&raw(g));
                    self.w(": ");
                    self.term(level, ty, 0);
                } else {
                    self.w(&written_generic(g, bound, row));
                }
            }
            self.w(">");
        }
        self.w("(");
        for (i, p) in f.params.iter().enumerate() {
            if i > 0 {
                self.w(", ");
            }
            self.param_marked(
                level,
                p,
                f.borrows.get(i).copied().flatten(),
                f.param_types.get(i),
                f.unused_params.get(i),
            );
        }
        self.w(")");
        if let Some(r) = &f.result {
            self.w(": ");
            self.term(level, r, 0);
        }
        if let Some(e) = &f.effects {
            self.w(&format!(" ! {}", row_set(e)));
        }
        if !f.where_.is_empty() {
            self.w(" where ");
            self.list(&f.where_, |p, c| {
                p.w(&format!("{}(", c.class));
                p.term(level, &c.ty, 0);
                for arg in &c.arguments {
                    p.w(", ");
                    p.term(level, arg, 0);
                }
                p.w(")");
            });
        }
        if let Some(steps) = f.budget {
            self.w(&format!(" budget {steps}"));
        }
        if with_body {
            self.w(" ");
            self.braced(level, &f.body);
        }
    }

    fn theorem_head(&mut self, level: usize, t: &TheoremDecl) {
        if t.unused.is_some() {
            self.w("^");
        }
        self.w(&raw(&t.name));
        let (generics, params) = t.params.split_at(t.implicit.min(t.params.len()));
        // The parameters a `where` made are written as the `where`.
        let n_wheres = params
            .iter()
            .take_while(|(n, _)| n.starts_with(crate::surface::DICT))
            .count();
        let (wheres, params) = params.split_at(n_wheres);
        if !generics.is_empty() {
            self.w("<");
            for (i, (n, ty)) in generics.iter().enumerate() {
                if i > 0 {
                    self.w(", ");
                }
                if t.unused_params.get(i).is_some_and(|u| u.is_some()) {
                    self.w("^");
                }
                self.w(&name(n));
                if !matches!(&*ty.kind, TermKind::Var(v) if v.as_str() == "Type") {
                    self.w(": ");
                    self.term(level, ty, 0);
                }
            }
            self.w(">");
        }
        self.w("(");
        let param_start = t.implicit.min(t.params.len()) + n_wheres;
        for (i, (n, ty)) in params.iter().enumerate() {
            if i > 0 {
                self.w(", ");
            }
            if t.unused_params
                .get(param_start + i)
                .is_some_and(|u| u.is_some())
            {
                self.w("^");
            }
            self.w(&format!("{}: ", name(n)));
            self.term(level, ty, 0);
        }
        self.w("): ");
        self.term(level, &t.ty, 0);
        if !wheres.is_empty() {
            self.w(" where ");
            self.list(wheres, |p, (_, ty)| p.term(level, ty, 0));
        }
        if let Some(steps) = t.budget {
            self.w(&format!(" budget {steps}"));
        }
    }

    fn inductive(&mut self, level: usize, i: &InductiveDecl) {
        // A family or a constructor without parameters is written without
        // parentheses.
        self.w(&format!("inductive {}", raw(&i.name)));
        if !i.params.is_empty() {
            self.w("(");
            self.list(&i.params, |p, (n, ty)| {
                p.w(&format!("{}: ", name(n)));
                p.term(level, ty, 0);
            });
            self.w(")");
        }
        self.w(": ");
        self.term(level, &i.sort, 0);
        self.w(" {\n");
        for c in &i.constructors {
            self.indent(level + 1);
            self.w(&raw(c.name.rsplit("::").next().unwrap()));
            if !c.params.is_empty() {
                self.w("(");
                self.list(&c.params, |p, (n, ty)| {
                    p.w(&format!("{}: ", name(n)));
                    p.term(level + 1, ty, 0);
                });
                self.w(")");
            }
            self.w(": ");
            self.term(level + 1, &c.result, 0);
            self.w("\n");
        }
        self.indent(level);
        self.w("}");
    }

    fn effect(&mut self, level: usize, e: &EffectDecl) {
        self.w(&format!("effect {}", raw(&e.name)));
        if let Some(set) = &e.set {
            self.type_params(&e.generics, &e.rows, &e.unused_generics);
            let set: Vec<&str> = set.iter().map(|n| n.as_str()).collect();
            self.w(&format!(" {{ {} }}", set.join(", ")));
            return;
        }
        if !e.generics.is_empty() {
            self.w("<");
            for (i, g) in e.generics.iter().enumerate() {
                if i > 0 {
                    self.w(", ");
                }
                if e.unused_generics.get(i).is_some_and(|u| u.is_some()) {
                    self.w("^");
                }
                let row = e.rows.get(i).copied().unwrap_or(false);
                self.w(&written_generic(g, None, row));
            }
            self.w(">");
        }
        self.w("(");
        let params: Vec<_> = e.params.iter().enumerate().collect();
        self.list(&params, |p, (i, t)| {
            if let Some(n) = e.param_names.get(*i).filter(|n| !n.is_empty()) {
                p.w(&format!("{n}: "));
            }
            match t {
                Some(t) => p.term(level, t, 0),
                None => p.w("_"),
            }
        });
        self.w("): ");
        match &e.result {
            Some(r) => self.term(level, r, 0),
            None => self.w("Unit"),
        }
        if let Some(r) = &e.resume {
            self.w(&format!(" resume {r}"));
        }
    }

    fn data(&mut self, level: usize, keyword: &str, d: &DataDecl) {
        if crate::inductive_data::is_inductive(d) {
            self.w("inductive ");
        }
        match crate::inductive_data::written_kind(d) {
            Some(k) => self.w(&format!("{keyword}({k}) ")),
            None => self.w(&format!("{keyword} ")),
        }
        self.w(&raw(&d.name));
        self.type_params(&d.generics, &d.rows, &d.unused_generics);
        self.w(" {\n");
        for c in &d.constructors {
            self.indent(level + 1);
            let coerce = d.coerce.as_ref().map(|c| (c.field, c.level));
            self.constructor(level + 1, keyword == "struct", coerce, &d.unused_fields, c);
            self.w("\n");
        }
        self.indent(level);
        self.w("}");
    }

    fn constructor(
        &mut self,
        level: usize,
        is_struct: bool,
        coerce: Option<(usize, crate::surface::CoerceLevel)>,
        unused: &[Option<Span>],
        c: &DataConstructor,
    ) {
        let named = !c.fields.is_empty() && c.fields.iter().all(|(n, _)| n.is_some());
        if is_struct {
            // A struct's one constructor is its fields.
            let fields: Vec<_> = c.fields.iter().enumerate().collect();
            self.list(&fields, |p, (i, (n, ty))| {
                if let Some((_, level)) = coerce.filter(|(at, _)| at == i) {
                    p.w(level.written());
                    p.w(" ");
                }
                if unused.get(*i).is_some_and(|u| u.is_some()) {
                    p.w("^");
                }
                if let Some(n) = n {
                    p.w(&format!("{}: ", raw(n)));
                }
                p.term(level, ty, 0);
            });
            return;
        }
        self.w(&raw(c.name.rsplit("::").next().unwrap()));
        if c.fields.is_empty() {
            return;
        }
        self.w(if named { " { " } else { "(" });
        self.list(&c.fields, |p, (n, ty)| {
            if let Some(n) = n {
                p.w(&format!("{}: ", raw(n)));
            }
            p.term(level, ty, 0);
        });
        self.w(if named { " }" } else { ")" });
    }
}

/// A generic as it is written: `A`, `A: Shared`,
/// `F: (Shared) -> Shared`, `!e`, `!e: <=1`. `row` says it is a row
/// variable; a bound `<=1` or `direct` is one only a row has.
pub fn written_generic(name: &str, bound: Option<&str>, row: bool) -> String {
    let row = row || matches!(bound, Some("<=1" | "direct"));
    let head = if row {
        format!("!{name}")
    } else {
        name.to_string()
    };
    match bound {
        None => head,
        Some(b) => format!("{head}: {}", written_bound(b)),
    }
}

/// A checker bound in the form it is written: `shared` is `Shared`, `affine`
/// is `Type`, `(shared)->shared` is `(Shared) -> Shared`.
fn written_bound(bound: &str) -> String {
    let kind = |k: &str| match k {
        "copy" => Some("Copy"),
        "shared" => Some("Shared"),
        "affine" => Some("Type"),
        "linear" => Some("Linear"),
        _ => None,
    };
    if let Some(k) = kind(bound) {
        return k.to_string();
    }
    if let Some((arg, result)) = bound.strip_prefix('(').and_then(|r| r.split_once(")->"))
        && let (Some(a), Some(r)) = (kind(arg), kind(result))
    {
        return format!("({a}) -> {r}");
    }
    bound.to_string()
}

/// Whether a struct literal stands in `t` outside brackets, where a block after `t` would be read as
/// its fields.
fn ends_in_record(t: &SurfaceTerm) -> bool {
    match &*t.kind {
        TermKind::Record { .. } => true,
        TermKind::App {
            function,
            arguments,
        } => match &*function.kind {
            TermKind::Var(op) if binary(op).is_some() || op.as_str() == "-" => {
                arguments.iter().any(ends_in_record)
            }
            _ => ends_in_record(function),
        },
        TermKind::Tagged { term, .. } | TermKind::Borrow { term, .. } => ends_in_record(term),
        _ => false,
    }
}

/// Whether `n` names the prelude's declaration `base`, by its full name or as the literal reads it.
fn prelude_is(n: &crate::identity::Name, base: &str) -> bool {
    match n {
        crate::identity::Name::Spelled(text) => {
            text.strip_prefix(super::qualify::PRELUDE_MODULE)
                .and_then(|r| r.strip_prefix(super::qualify::SEPARATOR))
                == Some(base)
        }
        _ => crate::bindings::is_library(n, base),
    }
}

fn prelude_eq(n: &crate::identity::Name) -> bool {
    crate::bindings::is_library(n, "Eq") || prelude_is(n, "Eq")
}

/// Whether `Eq(T, a, b)` reads back from `a = b`: `T` is found from a side that has a type of its
/// own, and the left side does not start with a bracket or an operator.
fn eq_readable(a: &SurfaceTerm, b: &SurfaceTerm) -> bool {
    fn untyped(t: &SurfaceTerm) -> bool {
        match &*t.kind {
            TermKind::Nat(_) | TermKind::Hole(_) | TermKind::Lam { .. } => true,
            TermKind::Var(n) => matches!(
                n.rsplit(super::qualify::SEPARATOR).next(),
                Some("Nil" | "None")
            ),
            _ => false,
        }
    }
    fn opens(t: &SurfaceTerm) -> bool {
        match &*t.kind {
            _ if t.product_type_members().is_some() || t.product_value_members().is_some() => true,
            TermKind::Union(_)
            | TermKind::Ascribe { .. }
            | TermKind::Block(_)
            | TermKind::Record { .. }
            | TermKind::Pi { .. }
            | TermKind::Exists { .. }
            | TermKind::Lam { .. }
            | TermKind::Tagged { .. }
            | TermKind::Borrow { .. } => true,
            TermKind::Field { base, .. } => opens(base),
            TermKind::App {
                function,
                arguments,
            } => match &*function.kind {
                TermKind::Var(op) if op.as_str() == "-" && arguments.len() == 1 => true,
                TermKind::Var(op) if binary(op).is_some() && arguments.len() == 2 => {
                    opens(&arguments[0])
                }
                _ => opens(function),
            },
            _ => false,
        }
    }
    !(untyped(a) && untyped(b)) && !opens(a)
}

/// The unit `#()`, which a macro or a tactic called without an argument is given.
fn is_unit(t: &SurfaceTerm) -> bool {
    t.is_unit()
}

#[cfg(test)]
mod tests {
    use super::raw;

    #[test]
    fn atomic_spellings_apply_to_selected_occurrences() {
        let a = super::SurfaceTerm::var("a", Default::default());
        let other = super::SurfaceTerm::var("a", Default::default());
        let t = super::SurfaceTerm::app("f", vec![a.clone(), other], Default::default());
        let original = t.clone();
        assert_eq!(
            super::print_term_with(&t, &|term| {
                (term.id() == a.id()).then(|| "dsl!(`a`)".to_string())
            }),
            "f(dsl!(`a`), a)"
        );
        assert_eq!(t, original);
    }

    /// `r#` stands before a reserved word alone; a path is one name to the lexer, so it is
    /// written as it is (`view::Expr` would not read back).
    #[test]
    fn raw_names() {
        assert_eq!(raw("borrow"), "r#borrow");
        assert_eq!(raw("view::Expr"), "view::Expr");
        assert_eq!(raw("m::type"), "m::type");
        assert_eq!(raw("x"), "x");
    }
}
