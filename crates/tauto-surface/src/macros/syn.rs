//! The surface syntax as a macro's values and back: [`Lift`] reads a term, a statement or a pattern as the `Syn…` values
//! of `std/builtin/macro.taut` (what `quote` and `${…}` make), [`Lower`] writes
//! the values a macro returns as the surface syntax again.

use crate::span::Span;
use tauto_message::msg;

use super::node::Node;
use super::scope::{self, flip, mark};
use crate::surface::{
    BudgetLimit, ClassDecl, Constraint, Constructor, DataConstructor, DataDecl, EffectDecl, FnDecl,
    Handler, InductiveDecl, InferCondition, Instance, InstanceDecl, LawDecl, MatchArm, Name,
    Pattern, Stmt, SurfaceTerm, SyntaxLit, TermKind, TheoremDecl,
};

type R<T> = Result<T, String>;

fn st(name: &str, fields: Vec<(&str, Node)>) -> Node {
    Node::Ctor(
        name.into(),
        fields
            .into_iter()
            .map(|(n, f)| (Some(n.to_string()), f))
            .collect(),
    )
}

fn ex(ctor: &str, fields: Vec<Node>) -> Node {
    Node::ctor(&format!("SynExpr::{ctor}"), fields)
}

fn stm(ctor: &str, fields: Vec<Node>) -> Node {
    Node::ctor(&format!("SynStmt::{ctor}"), fields)
}

fn pt(ctor: &str, fields: Vec<Node>) -> Node {
    Node::ctor(&format!("SynPattern::{ctor}"), fields)
}

fn param(name: Node, ty: Node) -> Node {
    Node::product(vec![ty, name])
}

/// The two members of `p`, which is the product `a × b`.
fn members<'n>(p: &'n Node, a: &str, b: &str) -> Result<(&'n Node, &'n Node), String> {
    p.pair().ok_or_else(|| format!("expected {a} × {b}"))
}

fn list(items: Vec<Node>) -> Node {
    Node::List(items)
}

/// The generics as a macro sees them: a row variable keeps its `!`, `!e`.
fn generic_texts(names: &[crate::identity::Name], rows: &[bool]) -> Node {
    let written: Vec<String> = names
        .iter()
        .enumerate()
        .map(|(i, n)| {
            if rows.get(i).copied().unwrap_or(false) {
                format!("!{n}")
            } else {
                n.to_string()
            }
        })
        .collect();
    texts(&written)
}

/// The names and the row flags of generics read back from `generic_texts`.
fn split_generics(items: Vec<String>) -> (Vec<crate::identity::Name>, Vec<bool>) {
    items
        .into_iter()
        .map(|g| match g.strip_prefix('!') {
            Some(name) => (name.into(), true),
            None => (g.into(), false),
        })
        .unzip()
}

fn texts<N: AsRef<str>>(items: &[N]) -> Node {
    list(items.iter().map(|t| Node::text(t.as_ref())).collect())
}

fn span_node(at: u32) -> Node {
    st("SynSpan", vec![("id", Node::Int(i64::from(at)))])
}

/// `f(x)` in the surface syntax, at `span`.
/// `xs` of a `$xs...`: a list whose values a `quote` puts in where a list goes.
fn spread(name: &str) -> Option<&str> {
    name.strip_prefix('$')?.strip_suffix("...")
}

fn call(f: &str, args: Vec<SurfaceTerm>, span: Span) -> SurfaceTerm {
    SurfaceTerm::new(
        TermKind::App {
            function: Box::new(SurfaceTerm::var(f, span)),
            arguments: args,
        },
        span,
    )
}

/// Reads the surface syntax as values. With `quote`, a name that starts
/// with `$` and `$(e)` are filled in with what they name.
pub struct Lift<'a> {
    /// The scopes every name carries: none for a `quote` (its own tote's, which
    /// the names do not need), the call's for the text of a macro's input.
    pub scopes: &'a [u64],
    pub quote: bool,
    /// Variables of a typed macro's context, by name: written as their atom.
    pub atoms: Option<&'a std::collections::HashMap<crate::identity::Name, u64>>,
    /// When given, every node gets a span of its own, found again by the
    /// number: the position, and in the high bits which of the nodes that start there.
    pub spans: Option<&'a std::cell::RefCell<SpanTable>>,
    /// Names already carry the scopes of a `Lower` that flipped this expansion's
    /// scope; flip it back (`syn_expand`).
    pub reflip: Option<u64>,
}

#[derive(Default)]
pub struct SpanTable {
    seen: std::collections::HashMap<u32, u32>,
    pub issued: Vec<(u64, Span)>,
    pub terms: Vec<(u64, crate::surface::TermId)>,
}

impl Lift<'_> {
    fn infer_condition(condition: &InferCondition) -> Node {
        match condition {
            InferCondition::Parameter(name) => Node::ctor(
                "SynInferCondition::InferParameter",
                vec![Node::text(name.as_str())],
            ),
            InferCondition::And(left, right) => Node::ctor(
                "SynInferCondition::InferAnd",
                vec![Self::infer_condition(left), Self::infer_condition(right)],
            ),
            InferCondition::Or(left, right) => Node::ctor(
                "SynInferCondition::InferOr",
                vec![Self::infer_condition(left), Self::infer_condition(right)],
            ),
        }
    }
    fn ctx(&self) -> Node {
        self.ctx_of(self.scopes)
    }

    fn ctx_of(&self, scopes: &[u64]) -> Node {
        st(
            "SynCtx",
            vec![(
                "scopes",
                list(scopes.iter().map(|s| Node::Int(*s as i64)).collect()),
            )],
        )
    }

    fn span(&self, span: Span) -> Node {
        self.span_for(span, None)
    }

    fn span_for(&self, span: Span, occurrence: Option<crate::surface::TermId>) -> Node {
        match self.spans {
            None => span_node(span.start),
            Some(table) => {
                let mut table = table.borrow_mut();
                let k = table.seen.entry(span.start).or_insert(0);
                let id = u64::from(span.start) | (u64::from(*k) << 32);
                *k += 1;
                table.issued.push((id, span));
                if let Some(occurrence) = occurrence {
                    table.terms.push((id, occurrence));
                }
                st("SynSpan", vec![("id", Node::Int(id as i64))])
            }
        }
    }

    /// A name: the value of the name after `$`, when it is one.
    fn ident(&self, name: &Name, span: Span) -> Node {
        self.ident_at(name, span, self.span(span))
    }

    fn ident_at(&self, name: &Name, span: Span, syntax_span: Node) -> Node {
        // A quote hole is `$` plus one identifier (`$name`, `$r#name`, `${name}`),
        // not a path: `$name::Ctor` is never a splice.
        if self.quote
            && let Some(var) = name.strip_prefix('$')
            && !var.contains("::")
        {
            return Node::Splice(Box::new(SurfaceTerm::var(var, span)));
        }
        let reference = name.as_global().cloned().map(Node::Declaration);
        // A declaration's full name (`app::src::user::Marker`) is written in
        // place of its spelling only when what else was read makes the short
        // one ambiguous (another file's `Marker`), so the macro is given the
        // source spelling of the syntax it reads and finds the declaration in
        // `declaration`: the name a macro reads does not change with the files
        // a check reads.
        let display = match name.as_global() {
            Some(reference)
                if matches!(
                    reference.generation(),
                    Some(crate::identity::Generation::Constructor(_))
                ) =>
            {
                name.rsplit("::").next().unwrap()
            }
            // A quote's own names keep the full name: it is how the code a
            // macro makes names the declarations of the macro's file.
            _ if self.quote => name.as_str(),
            _ => crate::surface::qualify::short(name),
        };
        let (name, ctx) = match self.reflip {
            Some(scope) => {
                let (base, _) = scope::split(display);
                (base, self.ctx_of(&flip(&scope::scopes_of(name), scope)))
            }
            None => (display, self.ctx()),
        };
        st(
            "SynIdent",
            vec![
                ("name", Node::text(name)),
                ("ctx", ctx),
                ("span", syntax_span),
                ("declaration", Node::opt(reference)),
            ],
        )
    }

    fn ident_text(&self, name: &str) -> Node {
        // A name written as text (a field, a tag): no scopes.
        Node::text(name)
    }

    fn opt_expr(&self, t: &Option<SurfaceTerm>) -> R<Node> {
        Ok(Node::opt(match t {
            Some(t) => Some(self.expr(t)?),
            None => None,
        }))
    }

    fn exprs(&self, items: &[SurfaceTerm]) -> R<Node> {
        let mut out = Vec::new();
        for i in items {
            match self.spread_of(i) {
                Some(xs) => out.push(xs),
                None => out.push(self.expr(i)?),
            }
        }
        Ok(list(out))
    }

    /// A `$xs...` of a `quote`, as the list it puts in.
    fn spread_of(&self, t: &SurfaceTerm) -> Option<Node> {
        let TermKind::Var(n) = &*t.kind else {
            return None;
        };
        self.spread_name(n, t.span)
    }

    fn spread_name(&self, n: &str, span: Span) -> Option<Node> {
        let xs = spread(n).filter(|_| self.quote)?;
        Some(Node::SpliceList(Box::new(SurfaceTerm::var(xs, span))))
    }

    fn binder(
        &self,
        name: &Name,
        ty: Option<Node>,
        unused: Option<Span>,
        span: Span,
    ) -> Node {
        Node::ctor(
            "SynBinder::BName",
            vec![
                self.ident(name, span),
                Node::opt(ty),
                Node::opt(unused.map(|u| self.span(u))),
            ],
        )
    }

    /// A row as a macro sees it: each entry a `SynRowEntry`, an effect or a row
    /// variable by its name, or an effect applied to its type arguments as
    /// expressions. `marks` is where `^` is written before each entry, aligned
    /// with `row` (a row that keeps no marks passes none).
    fn row(&self, row: &[Name], marks: &[Option<Span>]) -> R<Node> {
        row.iter()
            .enumerate()
            .map(|(i, entry)| {
                let unused = Node::opt(marks.get(i).copied().flatten().map(|u| self.span(u)));
                Ok(match entry {
                    Name::Written(w) => Node::ctor(
                        "SynRowEntry::EffApplied",
                        vec![
                            Node::text(w.head()),
                            list(
                                w.arguments()
                                    .iter()
                                    .map(|a| self.expr(a))
                                    .collect::<R<Vec<_>>>()?,
                            ),
                            Node::Bool(w.is_universal()),
                            texts(w.parameters()),
                            unused,
                        ],
                    ),
                    Name::Effect(e) => Node::ctor(
                        "SynRowEntry::EffApplied",
                        vec![
                            Node::text(e.effect().display()),
                            list(
                                e.arguments()
                                    .iter()
                                    .map(|a| self.expr(a))
                                    .collect::<R<Vec<_>>>()?,
                            ),
                            Node::Bool(e.is_universal()),
                            texts(
                                &e.parameters()
                                    .iter()
                                    .map(|p| p.display().to_string())
                                    .collect::<Vec<_>>(),
                            ),
                            unused,
                        ],
                    ),
                    _ => Node::ctor(
                        "SynRowEntry::EffName",
                        vec![Node::text(entry.as_str()), unused],
                    ),
                })
            })
            .collect::<R<Vec<_>>>()
            .map(list)
    }

    pub fn expr(&self, t: &SurfaceTerm) -> R<Node> {
        let span = self.span_for(t.span, Some(t.id()));
        Ok(match &*t.kind {
            TermKind::Declaration(_) => {
                return Err("a declaration capability has no quoted source expression".into());
            }
            // `#()`, the unit, is a node of its own, though it is read as the variable `Star`.
            TermKind::Var(_) if t.is_unit() => ex("ExUnit", vec![span]),
            TermKind::Var(n) => {
                if self.quote && spread(n).is_some() {
                    return Err(msg!("surface-quote-spread-expr", name = n.as_str()).to_string());
                } else if self.quote
                    && let Some(var) = n.strip_prefix('$')
                    && !var.contains("::")
                {
                    // A name or an expression: `syn_expr_of` takes either.
                    let inner = SurfaceTerm::var(var, t.span);
                    Node::Splice(Box::new(call("Syn::expr_of", vec![inner], t.span)))
                } else if let Some(atom) = self.atoms.and_then(|a| a.get(n)) {
                    ex("ExAtom", vec![Node::Int(*atom as i64), span])
                } else {
                    ex("ExVar", vec![self.ident_at(n, t.span, span)])
                }
            }
            TermKind::Splice(inner) => {
                if !self.quote {
                    return Err(msg!("surface-quote-splice-outside").to_string());
                }
                Node::Splice(Box::new(call(
                    "Syn::expr_of",
                    vec![(**inner).clone()],
                    t.span,
                )))
            }
            TermKind::Nat(s) => ex("ExNat", vec![Node::text(s), span]),
            TermKind::Float(s) => ex("ExFloat", vec![Node::text(s), span]),
            TermKind::Text(s) => ex("ExText", vec![Node::text(s), span]),
            TermKind::Bool(b) => ex("ExBool", vec![Node::Bool(*b), span]),
            // `A × B × C` is a node of its own, its members in order.
            TermKind::App { .. } if let Some(items) = t.product_type_members() => {
                let items: Vec<SurfaceTerm> = items.into_iter().cloned().collect();
                ex("ExProduct", vec![self.exprs(&items)?, span])
            }
            // `#(a, b)` is quoted as the record of the prelude's `Pair` it is, and read back
            // from syntax as `#(a, b)` again.
            TermKind::App { .. } if let Some((fst, snd)) = t.as_pair_value() => {
                let record = SurfaceTerm::new(
                    TermKind::Record {
                        name: quoted_pair().into(),
                        fields: vec![("fst".into(), fst.clone()), ("snd".into(), snd.clone())],
                        base: None,
                    },
                    t.span,
                );
                return self.expr(&record);
            }
            TermKind::App {
                function,
                arguments,
            } => ex(
                "ExApp",
                vec![self.expr(function)?, self.exprs(arguments)?, span],
            ),
            TermKind::Pi {
                params,
                unused,
                result,
                effects,
            } => {
                let mut ps = Vec::new();
                for (i, (name, ty)) in params.iter().enumerate() {
                    let mark = unused.get(i).copied().flatten();
                    ps.push(st(
                        "SynParam",
                        vec![
                            (
                                "name",
                                Node::opt(name.as_ref().map(|n| self.ident(n, t.span))),
                            ),
                            ("ty", self.expr(ty)?),
                            ("unused", Node::opt(mark.map(|u| self.span(u)))),
                        ],
                    ));
                }
                ex(
                    "ExPi",
                    vec![
                        list(ps),
                        self.expr(result)?,
                        Node::opt(effects.as_ref().map(|e| self.row(e, &[])).transpose()?),
                        span,
                    ],
                )
            }
            TermKind::Exists {
                binder,
                domain,
                body,
                unused,
            } => ex(
                "ExExists",
                vec![
                    self.binder(binder, None, *unused, t.span),
                    self.expr(domain)?,
                    self.expr(body)?,
                    span,
                ],
            ),
            TermKind::Lam {
                params,
                body,
                types,
                unused_params,
            } => ex(
                "ExLam",
                vec![
                    list(
                        params
                            .iter()
                            .enumerate()
                            .map(|(i, p)| {
                                let ty = match types.get(i) {
                                    Some(Some(ty)) => Some(self.expr(ty)?),
                                    _ => None,
                                };
                                let unused = unused_params.get(i).copied().flatten();
                                Ok(self.spread_name(p, t.span).unwrap_or_else(|| {
                                    self.binder(p, ty, unused, t.span)
                                }))
                            })
                            .collect::<R<Vec<_>>>()?,
                    ),
                    self.expr(body)?,
                    span,
                ],
            ),
            TermKind::Union(items) => ex("ExUnion", vec![self.exprs(items)?, span]),
            TermKind::Tagged { tag, term } => ex(
                "ExTagged",
                vec![self.ident_text(tag), self.expr(term)?, span],
            ),
            TermKind::If {
                condition,
                then,
                otherwise,
            } => ex(
                "ExIf",
                vec![
                    self.expr(condition)?,
                    self.expr(then)?,
                    Node::opt(match otherwise {
                        Some(o) => Some(self.expr(o)?),
                        None => None,
                    }),
                    span,
                ],
            ),
            TermKind::Field { base, name } => ex(
                "ExField",
                vec![self.expr(base)?, self.ident_text(name), span],
            ),
            TermKind::Block(stmts) => ex("ExBlock", vec![self.stmts(stmts)?, span]),
            TermKind::Perform { effect, args } => ex(
                "ExPerform",
                vec![self.ident(effect, t.span), self.exprs(args)?, span],
            ),
            TermKind::Handle { body, handlers } => {
                let mut hs = Vec::new();
                for h in handlers {
                    hs.push(self.handler(h, t.span)?);
                }
                ex("ExHandle", vec![self.expr(body)?, list(hs), span])
            }
            TermKind::Budget { limit, steps, body } => {
                let ctor = match limit {
                    BudgetLimit::Steps => "ExBudget",
                    BudgetLimit::Memory => "ExBudgetMemory",
                };
                ex(ctor, vec![self.expr(steps)?, self.expr(body)?, span])
            }
            TermKind::Match {
                scrutinee,
                result,
                binder,
                binder_unused,
                arms,
            } => {
                let mut as_ = Vec::new();
                for a in arms {
                    as_.push(self.arm(a, t.span)?);
                }
                ex(
                    "ExMatch",
                    vec![
                        self.expr(scrutinee)?,
                        Node::opt(match result {
                            Some(r) => Some(self.expr(r)?),
                            None => None,
                        }),
                        list(as_),
                        Node::opt(binder.as_ref().map(|h| self.ident(h, t.span))),
                        Node::opt(binder_unused.map(|u| self.span(u))),
                        span,
                    ],
                )
            }
            TermKind::Record { base: Some(_), .. } => {
                return Err(
                    "a struct literal with `..` is written out before macros see it".into(),
                );
            }
            TermKind::Record { name, fields, .. } => {
                let mut fs = Vec::new();
                for (n, v) in fields {
                    fs.push(Node::product(vec![self.expr(v)?, self.ident_text(n)]));
                }
                ex(
                    "ExRecord",
                    vec![self.ident(&name.clone().into(), t.span), list(fs), span],
                )
            }
            TermKind::Borrow { mutable, term, .. } => ex(
                "ExBorrow",
                vec![Node::Bool(*mutable), self.expr(term)?, span],
            ),
            TermKind::FnKind { kind, ty } => ex(
                "ExFnKind",
                vec![self.ident_text(kind), self.expr(ty)?, span],
            ),
            TermKind::BorrowLam { borrows, lam } => ex(
                "ExBorrowLam",
                vec![
                    list(
                        borrows
                            .iter()
                            .map(|b| Node::opt(b.map(Node::Bool)))
                            .collect(),
                    ),
                    self.expr(lam)?,
                    span,
                ],
            ),
            // A literal stays text; an expression is the argument of an untyped or a
            // typed macro, and is passed on as syntax.
            TermKind::MacroCall { name, arg } => match &*arg.kind {
                TermKind::SyntaxLit(lit) => ex(
                    "ExMacroCall",
                    vec![
                        self.ident(&name.clone().into(), t.span),
                        Node::text(&lit.text),
                        span_node(lit.start),
                    ],
                ),
                _ => ex(
                    "ExMacroExpr",
                    vec![
                        self.ident(&name.clone().into(), t.span),
                        self.expr(arg)?,
                        span,
                    ],
                ),
            },
            TermKind::Quote { .. } => return Err(msg!("surface-quote-in-quote").to_string()),
            TermKind::SyntaxLit(_) => {
                return Err(msg!("surface-quote-syntax-literal").to_string());
            }
            TermKind::Hole(name) => ex("ExHole", vec![Node::text(name), span]),
            // A step is passed on as syntax; the expander runs its tactic where
            // the output is put (`docs/design/macro-steps.md`).
            TermKind::Step(step) => {
                let mut arms = Vec::new();
                for arm in &step.arms {
                    let mut binders = Vec::new();
                    for (i, (name, ty)) in arm.binders.iter().enumerate() {
                        let unused = arm.unused_binders.get(i).copied().flatten();
                        binders.push(self.binder(name, Some(self.expr(ty)?), unused, arm.span));
                    }
                    arms.push(st(
                        "SynStepArm",
                        vec![
                            ("binders", list(binders)),
                            ("goal", self.expr(&arm.goal)?),
                            ("body", self.expr(&arm.body)?),
                        ],
                    ));
                }
                ex(
                    "ExStep",
                    vec![
                        self.ident(&step.tactic.clone().into(), step.call),
                        self.expr(&step.arg)?,
                        self.opt_expr(&step.before)?,
                        list(arms),
                        span,
                    ],
                )
            }
            TermKind::Row(_) => {
                return Err(msg!("surface-quote-row").to_string());
            }
            TermKind::Ascribe { .. } => {
                return Err(msg!("surface-quote-ascribe").to_string());
            }
            TermKind::Other(n) => return Err(msg!("surface-quote-other", what = n).to_string()),
        })
    }

    pub fn stmts(&self, stmts: &[Stmt]) -> R<Node> {
        Ok(list(self.stmt_list(stmts)?))
    }

    /// The statements of a `quote stmts { … }`: a lone `$name` is a list of
    /// statements to put in, and `$(e)` an expression to run.
    pub fn stmt_list(&self, stmts: &[Stmt]) -> R<Vec<Node>> {
        let mut out = Vec::new();
        for s in stmts {
            if self.quote
                && let Stmt::Expr(t) = s
                && let TermKind::Var(n) = &*t.kind
                && let Some(var) = n.strip_prefix('$')
            {
                let var = var.strip_suffix("...").unwrap_or(var);
                out.push(Node::SpliceList(Box::new(SurfaceTerm::var(var, t.span))));
                continue;
            }
            out.push(self.stmt(s)?);
        }
        Ok(out)
    }

    pub fn stmt(&self, s: &Stmt) -> R<Node> {
        Ok(match s {
            Stmt::Let {
                name,
                ty,
                value,
                borrow,
                borrow_mut,
                unused,
                ..
            } => stm(
                "StLet",
                vec![
                    self.ident(name, value.span),
                    self.opt_expr(ty)?,
                    self.expr(value)?,
                    Node::Bool(*borrow),
                    Node::Bool(*borrow_mut),
                    Node::opt(unused.map(|u| self.span(u))),
                    self.span(value.span),
                ],
            ),
            Stmt::Var {
                name,
                ty,
                value,
                borrow,
                unused,
                ..
            } => stm(
                "StVar",
                vec![
                    self.ident(name, value.span),
                    self.opt_expr(ty)?,
                    self.expr(value)?,
                    Node::Bool(*borrow),
                    Node::opt(unused.map(|u| self.span(u))),
                    self.span(value.span),
                ],
            ),
            Stmt::Assign { place: Some(_), .. } => {
                return Err(msg!("surface-quote-field-assign").to_string());
            }
            Stmt::Assign { deref: Some(_), .. } => {
                return Err(msg!("surface-quote-deref-assign").to_string());
            }
            Stmt::Assign { name, value, .. } => stm(
                "StAssign",
                vec![
                    self.ident(name, value.span),
                    self.expr(value)?,
                    self.span(value.span),
                ],
            ),
            Stmt::Fn(f) => stm("StFn", vec![self.fn_decl(f)?]),
            Stmt::Expr(t) => match &*t.kind {
                TermKind::MacroCall { name, arg }
                    if matches!(&*arg.kind, TermKind::SyntaxLit(_)) =>
                {
                    let TermKind::SyntaxLit(lit) = &*arg.kind else {
                        unreachable!("matched above")
                    };
                    stm(
                        "StMacroCall",
                        vec![
                            self.ident(&name.clone().into(), t.span),
                            Node::text(&lit.text),
                            span_node(lit.start),
                        ],
                    )
                }
                _ => stm("StExpr", vec![self.expr(t)?]),
            },
            Stmt::While { condition, body } => {
                stm("StWhile", vec![self.expr(condition)?, self.expr(body)?])
            }
            Stmt::For { .. } | Stmt::Loop { .. } | Stmt::Break(_) | Stmt::Continue => {
                return Err("`for`, `loop`, `break` and `continue` cannot be quoted yet".into());
            }
            Stmt::Return(e) => stm("StReturn", vec![self.opt_expr(&e.clone())?]),
            Stmt::Theorem(d) => stm("StTheorem", vec![self.theorem(d)?]),
            Stmt::Def(d) => stm("StDef", vec![self.theorem(d)?]),
            Stmt::Struct(d) => stm("StStruct", vec![self.data(d)?]),
            Stmt::Enum(d) => stm("StEnum", vec![self.data(d)?]),
            Stmt::Inductive(d) => stm("StInductive", vec![self.inductive(d)?]),
            Stmt::Effect(e) => stm("StEffect", vec![self.effect(e)?]),
            Stmt::Mutual { items, span } => {
                stm("StMutual", vec![self.stmts(items)?, self.span(*span)])
            }
            Stmt::Class(d) => stm("StClass", vec![self.class(d)?]),
            Stmt::Instance(d) => stm("StInstance", vec![self.instance(d)?]),
            Stmt::Module {
                name,
                vis,
                items,
                span,
            } => stm(
                "StModule",
                vec![
                    self.ident(&name.as_str().into(), *span),
                    Node::Bool(*vis != crate::surface::Vis::Private),
                    self.stmts(items)?,
                    list(
                        items
                            .iter()
                            .map(|s| Node::text(s.vis().unwrap_or_default().written()))
                            .collect(),
                    ),
                    self.span(*span),
                ],
            ),
            Stmt::Reexport {
                module,
                names,
                span,
                ..
            } => stm(
                "StReexport",
                vec![
                    self.ident(&module.as_str().into(), *span),
                    list(
                        names
                            .iter()
                            .map(|(n, at)| self.ident(&n.as_str().into(), *at))
                            .collect(),
                    ),
                    self.span(*span),
                ],
            ),
            Stmt::Import { .. }
            | Stmt::Extern { .. }
            | Stmt::Syntax { .. }
            | Stmt::Macro { .. }
            | Stmt::Attributed { .. }
            | Stmt::Called { .. }
            | Stmt::Other(..) => return Err(msg!("surface-quote-statement").to_string()),
        })
    }

    fn fn_decl(&self, f: &FnDecl) -> R<Node> {
        // A method of a class has no body: the parser gives it an `Other`
        // term, which a macro sees as `()`.
        let body = match &*f.body.kind {
            TermKind::Other(_) => ex("ExUnit", vec![self.span(f.span)]),
            _ => self.expr(&f.body)?,
        };
        let mut types = Vec::new();
        for t in &f.param_types {
            types.push(self.opt_expr(t)?);
        }
        Ok(st(
            "SynFn",
            vec![
                ("name", self.ident(&f.name, f.span)),
                ("generics", generic_texts(&f.generics, &f.rows)),
                (
                    "generic_types",
                    list(
                        f.generic_types
                            .iter()
                            .map(|ty| self.expr(ty))
                            .collect::<R<Vec<_>>>()?,
                    ),
                ),
                (
                    "bounds",
                    list(
                        f.bounds
                            .iter()
                            .map(|b| Node::opt(b.as_ref().map(|b| Node::text(b))))
                            .collect(),
                    ),
                ),
                (
                    "params",
                    list(f.params.iter().map(|p| self.ident(p, f.span)).collect()),
                ),
                (
                    "borrows",
                    list(
                        f.borrows
                            .iter()
                            .map(|b| Node::opt(b.map(Node::Bool)))
                            .collect(),
                    ),
                ),
                ("param_types", list(types)),
                ("result", self.opt_expr(&f.result)?),
                (
                    "effects",
                    Node::opt(
                        f.effects
                            .as_ref()
                            .map(|e| {
                                // The marks of the row as written; they line up with
                                // the entries while the row is still the one written.
                                let marks: Vec<Option<Span>> = match &f.written_effects {
                                    Some(w) if w.len() == e.len() => {
                                        w.iter().map(|w| w.unused).collect()
                                    }
                                    _ => Vec::new(),
                                };
                                self.row(e, &marks)
                            })
                            .transpose()?,
                    ),
                ),
                ("where_", self.constraints(&f.where_)?),
                ("body", body),
                ("span", self.span(f.span)),
                ("unused", Node::opt(f.unused.map(|u| self.span(u)))),
                ("unused_generics", self.unused_spans(&f.unused_generics)),
                ("unused_params", self.unused_spans(&f.unused_params)),
            ],
        ))
    }

    fn laws(&self, laws: &[LawDecl]) -> R<Node> {
        Ok(list(
            laws.iter()
                .map(|l| self.theorem(&l.theorem))
                .collect::<R<Vec<_>>>()?,
        ))
    }

    /// `unused_generics` / `unused_parameters` / `unused_params` as a Syn list.
    fn unused_spans(&self, marks: &[Option<Span>]) -> Node {
        list(
            marks
                .iter()
                .map(|u| Node::opt(u.map(|s| self.span(s))))
                .collect(),
        )
    }

    fn class(&self, c: &ClassDecl) -> R<Node> {
        Ok(st(
            "SynClass",
            vec![
                ("name", self.ident(&c.name, c.span)),
                ("params", self.params(&c.parameters, c.span)?),
                ("bound", Node::opt(c.bound.as_ref().map(|b| Node::text(b)))),
                (
                    "methods",
                    list(
                        c.methods
                            .iter()
                            .map(|m| self.fn_decl(m))
                            .collect::<R<Vec<_>>>()?,
                    ),
                ),
                ("laws", self.laws(&c.laws)?),
                ("is_inductive", Node::Bool(c.inductive)),
                ("span", self.span(c.span)),
                ("parents", self.constraints(&c.parents)?),
                ("unused_parameters", self.unused_spans(&c.unused_parameters)),
            ],
        ))
    }

    fn constraints(&self, cs: &[Constraint]) -> R<Node> {
        let mut out = Vec::new();
        for c in cs {
            let mut arguments = Vec::new();
            for a in &c.arguments {
                arguments.push(self.expr(a)?);
            }
            out.push(st(
                "SynConstraint",
                vec![
                    ("class_name", self.ident(&c.class, c.span)),
                    ("ty", self.expr(&c.ty)?),
                    ("arguments", list(arguments)),
                ],
            ));
        }
        Ok(list(out))
    }

    fn instance(&self, i: &InstanceDecl) -> R<Node> {
        let exprs = |ts: &[SurfaceTerm]| -> R<Node> {
            Ok(list(
                ts.iter().map(|t| self.expr(t)).collect::<R<Vec<_>>>()?,
            ))
        };
        let where_ = self.constraints(&i.where_)?;
        Ok(st(
            "SynInstance",
            vec![
                ("class_name", self.ident(&i.class, i.span)),
                ("generic_types", exprs(&i.generic_types)?),
                ("generics", texts(&i.generics)),
                (
                    "bounds",
                    list(
                        i.bounds
                            .iter()
                            .map(|b| Node::opt(b.as_ref().map(|b| Node::text(b))))
                            .collect(),
                    ),
                ),
                ("arguments", exprs(&i.arguments)?),
                ("head", self.expr(&i.head)?),
                (
                    "infer_from",
                    Node::opt(i.infer_from.as_ref().map(Self::infer_condition)),
                ),
                ("where_", where_),
                (
                    "methods",
                    list(
                        i.methods
                            .iter()
                            .map(|m| self.fn_decl(m))
                            .collect::<R<Vec<_>>>()?,
                    ),
                ),
                ("laws", self.laws(&i.laws)?),
                ("span", self.span(i.span)),
                ("unused_generics", self.unused_spans(&i.unused_generics)),
            ],
        ))
    }

    fn theorem(&self, d: &TheoremDecl) -> R<Node> {
        let mut params = Vec::new();
        for (n, t) in &d.params {
            params.push(param(self.ident(n, d.span), self.expr(t)?));
        }
        Ok(st(
            "SynTheorem",
            vec![
                ("name", self.ident(&d.name, d.span)),
                ("implicit", Node::Int(d.implicit as i64)),
                ("params", list(params)),
                ("ty", self.expr(&d.ty)?),
                ("body", self.opt_expr(&d.body)?),
                ("span", self.span(d.span)),
                ("unused", Node::opt(d.unused.map(|u| self.span(u)))),
                (
                    "unused_params",
                    list(
                        d.unused_params
                            .iter()
                            .map(|u| Node::opt(u.map(|s| self.span(s))))
                            .collect(),
                    ),
                ),
            ],
        ))
    }

    fn data(&self, d: &DataDecl) -> R<Node> {
        let mut ctors = Vec::new();
        for c in &d.constructors {
            ctors.push(self.ctor(c, d.span)?);
        }
        Ok(st(
            "SynData",
            vec![
                ("kind", Node::opt(d.kind.as_ref().map(|k| Node::text(k)))),
                ("name", self.ident(&d.name, d.span)),
                ("generics", generic_texts(&d.generics, &d.rows)),
                ("ctors", list(ctors)),
                ("span", self.span(d.span)),
                ("unused_generics", self.unused_spans(&d.unused_generics)),
            ],
        ))
    }

    fn params(&self, params: &[(crate::identity::Name, SurfaceTerm)], span: Span) -> R<Node> {
        let mut out = Vec::new();
        for (n, t) in params {
            out.push(param(self.ident(n, span), self.expr(t)?));
        }
        Ok(list(out))
    }

    fn inductive(&self, d: &InductiveDecl) -> R<Node> {
        let mut ctors = Vec::new();
        for c in &d.constructors {
            ctors.push(st(
                "SynIndCtor",
                vec![
                    ("name", self.ident(&c.name, d.span)),
                    ("implicit", Node::Int(c.implicit as i64)),
                    ("params", self.params(&c.params, d.span)?),
                    ("result", self.expr(&c.result)?),
                ],
            ));
        }
        Ok(st(
            "SynInductive",
            vec![
                ("name", self.ident(&d.name, d.span)),
                ("params", self.params(&d.params, d.span)?),
                ("sort", self.expr(&d.sort)?),
                ("ctors", list(ctors)),
                ("span", self.span(d.span)),
            ],
        ))
    }

    fn ctor(&self, c: &DataConstructor, span: Span) -> R<Node> {
        let mut fields = Vec::new();
        for (n, t) in &c.fields {
            fields.push(Node::product(vec![
                Node::opt(n.as_ref().map(|n| self.ident(&n.clone().into(), span))),
                self.expr(t)?,
            ]));
        }
        Ok(st(
            "SynCtor",
            vec![
                ("name", self.ident(&c.name, span)),
                ("fields", list(fields)),
            ],
        ))
    }

    fn effect(&self, e: &EffectDecl) -> R<Node> {
        let mut params = Vec::new();
        for p in &e.params {
            params.push(self.opt_expr(p)?);
        }
        Ok(st(
            "SynEffect",
            vec![
                ("name", self.ident(&e.name, e.span)),
                ("generics", texts(&e.generics)),
                ("params", list(params)),
                ("result", self.opt_expr(&e.result)?),
                (
                    "resume",
                    Node::opt(e.resume.as_ref().map(|r| Node::text(r))),
                ),
                ("span", self.span(e.span)),
                ("unused_generics", self.unused_spans(&e.unused_generics)),
            ],
        ))
    }

    fn pattern(&self, p: &Pattern, span: Span) -> R<Node> {
        // `#(p, q)` is quoted as the record of the prelude's `Pair` it is.
        if let Some((fst, snd)) = p.as_pair() {
            let record = Pattern::Record {
                name: quoted_pair().into(),
                fields: vec![("fst".into(), fst.clone()), ("snd".into(), snd.clone())],
            };
            return self.pattern(&record, span);
        }
        Ok(match p {
            Pattern::Wild => pt("PtWild", vec![]),
            Pattern::Bind { name: n, .. } if self.quote && spread(n).is_some() => {
                return Err(msg!("surface-quote-spread-pattern", name = n.as_str()).to_string());
            }
            Pattern::Bind { name: n, unused } => pt(
                "PtBind",
                vec![
                    self.ident(n, span),
                    Node::opt(unused.map(|u| self.span(u))),
                ],
            ),
            Pattern::Int(i) => pt("PtInt", vec![Node::Int(*i)]),
            Pattern::Bool(b) => pt("PtBool", vec![Node::Bool(*b)]),
            Pattern::Text(t) => pt("PtText", vec![Node::text(t)]),
            Pattern::Ctor { name, args } => {
                let mut a = Vec::new();
                for x in args {
                    match x {
                        Pattern::Bind { name: n, .. } if let Some(xs) = self.spread_name(n, span) => a.push(xs),
                        _ => a.push(self.pattern(x, span)?),
                    }
                }
                pt("PtCtor", vec![self.ident(name, span), list(a)])
            }
            Pattern::Record { name, fields } => {
                let mut a = Vec::new();
                for (n, x) in fields {
                    a.push(Node::product(vec![self.pattern(x, span)?, Node::text(n)]));
                }
                pt("PtRecord", vec![self.ident(name, span), list(a)])
            }
            Pattern::Typed { .. } => {
                return Err(msg!("surface-quote-pattern", what = "a typed arm").to_string());
            }
            Pattern::Other(n) => return Err(msg!("surface-quote-pattern", what = n).to_string()),
        })
    }

    fn arm(&self, a: &MatchArm, span: Span) -> R<Node> {
        Ok(st(
            "SynArm",
            vec![
                ("pattern", self.pattern(&a.pattern, span)?),
                (
                    "guard",
                    Node::opt(match &a.guard {
                        Some(g) => Some(self.expr(g)?),
                        None => None,
                    }),
                ),
                (
                    "goal",
                    Node::opt(match &a.goal {
                        Some(g) => Some(self.expr(g)?),
                        None => None,
                    }),
                ),
                ("body", self.expr(&a.body)?),
            ],
        ))
    }

    fn handler(&self, h: &Handler, span: Span) -> R<Node> {
        Ok(match h {
            Handler::Return { pattern, body } => Node::ctor(
                "SynHandler::HReturn",
                vec![self.pattern(pattern, span)?, self.expr(body)?],
            ),
            Handler::Operation {
                effect,
                instance,
                patterns,
                cont,
                cont_unused,
                guard,
                body,
            } => {
                let mut types = Vec::new();
                for t in &instance.args {
                    types.push(self.expr(t)?);
                }
                let mut ps = Vec::new();
                for p in patterns {
                    ps.push(self.pattern(p, span)?);
                }
                Node::ctor(
                    "SynHandler::HOp",
                    vec![
                        self.ident(effect, span),
                        list(ps),
                        Node::opt(cont.as_ref().map(|c| self.ident(c, span))),
                        Node::opt(cont_unused.map(|u| self.span(u))),
                        Node::opt(match guard {
                            Some(g) => Some(self.expr(g)?),
                            None => None,
                        }),
                        self.expr(body)?,
                        texts(&instance.forall),
                        list(types),
                    ],
                )
            }
        })
    }
}

/// Writes the values of a macro's output as the surface syntax. Every node
/// gets a span of its own (`origin.rs`), and a name the scopes of the
/// expansion `scope` flipped (`docs/design/macro.md`「Hygiene (scope sets)」, 5).
pub struct Lower<'a> {
    pub scope: u64,
    pub fresh: &'a mut dyn FnMut(u32) -> Span,
    /// The names made with `syn_ident_like`, for the trace.
    pub captures: Vec<String>,
    /// The atoms of the call's `Judgement`, and the names they stand for.
    pub atoms: &'a std::collections::HashMap<u64, crate::identity::Name>,
    /// The atoms of binders `Judgement::open` opened, bound by the binder of the output
    /// that uses them, innermost last.
    pub opened: Vec<(u64, crate::identity::Name)>,
}

/// An atom `Judgement::open` makes for the binder it opens is at least this; the
/// atoms of a call's context are below it.
pub const OPEN_ATOM: u64 = 1_000_000_000;

impl Lower<'_> {
    fn read_infer_condition(&mut self, node: &Node) -> R<InferCondition> {
        let (kind, _) = self.ctor(node, "SynInferCondition")?;
        match kind {
            "InferParameter" => Ok(InferCondition::Parameter(Name::from(
                self.text(self.field(node, 0)?)?,
            ))),
            "InferAnd" => Ok(InferCondition::And(
                Box::new(self.read_infer_condition(self.field(node, 0)?)?),
                Box::new(self.read_infer_condition(self.field(node, 1)?)?),
            )),
            "InferOr" => Ok(InferCondition::Or(
                Box::new(self.read_infer_condition(self.field(node, 0)?)?),
                Box::new(self.read_infer_condition(self.field(node, 1)?)?),
            )),
            _ => Err("unknown SynInferCondition variant".into()),
        }
    }
    fn span_of(&mut self, n: &Node) -> R<Span> {
        let id = n
            .named("id")
            .and_then(Node::as_int)
            .ok_or("a SynSpan has an id")?;
        Ok((self.fresh)(id as u32))
    }

    fn ctor<'n>(&self, n: &'n Node, ty: &str) -> R<(&'n str, &'n Node)> {
        let name = n
            .ctor_name()
            .ok_or_else(|| format!("expected a {ty}, found something else"))?;
        Ok((name, n))
    }

    fn field<'n>(&self, n: &'n Node, i: usize) -> R<&'n Node> {
        n.field(i)
            .ok_or_else(|| format!("{} has no field {i}", n.ctor_name().unwrap_or("a value")))
    }

    fn list<'n>(&self, n: &'n Node) -> R<&'n [Node]> {
        n.as_list().ok_or_else(|| "expected a List".to_string())
    }

    /// Optional `unused_*` Syn list; empty when absent or every mark is none.
    fn unused_spans_of(&mut self, n: &Node, field: &str) -> R<Vec<Option<Span>>> {
        let mut out = Vec::new();
        let Some(list_n) = n.named(field) else {
            return Ok(out);
        };
        for u in self.list(list_n)?.to_vec() {
            out.push(self.opt(&u, &mut |s, node| s.span_of(node))?);
        }
        if out.iter().all(Option::is_none) {
            out.clear();
        }
        Ok(out)
    }

    fn text(&self, n: &Node) -> R<String> {
        n.as_text()
            .map(str::to_string)
            .ok_or_else(|| "expected a Text".to_string())
    }

    fn boolean(&self, n: &Node) -> R<bool> {
        n.as_bool().ok_or_else(|| "expected a Bool".to_string())
    }

    /// A name, marked with the scopes after the flip.
    fn ident(&mut self, n: &Node) -> R<Name> {
        let declaration = n
            .named("declaration")
            .ok_or("a SynIdent has a declaration option")?;
        match declaration
            .as_option()
            .ok_or("a declaration is an Option")?
        {
            Some(Node::Declaration(reference)) => return Ok(reference.clone().into()),
            Some(_) => return Err("a declaration reference cannot be made from syntax".into()),
            None => {}
        }
        let name = self.text(n.named("name").ok_or("a SynIdent has a name")?)?;
        let ctx = n.named("ctx").ok_or("a SynIdent has a ctx")?;
        let scopes = ctx
            .named("scopes")
            .and_then(Node::as_list)
            .ok_or("a SynCtx has scopes")?;
        let scopes: Vec<u64> = scopes
            .iter()
            .filter_map(Node::as_int)
            .map(|i| i as u64)
            .collect();
        Ok(mark(&name, &flip(&scopes, self.scope)).into())
    }

    fn local_ident(&mut self, n: &Node) -> R<Name> {
        let name = self.ident(n)?;
        if name.as_global().is_some() {
            return Err(
                "macro.binding: a declaration reference cannot bind a local variable".into(),
            );
        }
        Ok(name)
    }

    fn ident_span(&mut self, n: &Node) -> R<Span> {
        self.span_of(n.named("span").ok_or("a SynIdent has a span")?)
    }

    fn opt<T>(&mut self, n: &Node, f: &mut dyn FnMut(&mut Self, &Node) -> R<T>) -> R<Option<T>> {
        match n.as_option().ok_or("expected an Option")? {
            Some(inner) => Ok(Some(f(self, inner)?)),
            None => Ok(None),
        }
    }

    fn exprs(&mut self, n: &Node) -> R<Vec<SurfaceTerm>> {
        let items = self.list(n)?.to_vec();
        items.iter().map(|i| self.expr(i)).collect()
    }

    /// A row a macro wrote: each `SynRowEntry` the entry it is, the arguments
    /// of an applied one read as expressions, with where `^` marks it.
    fn row_marked(&mut self, n: &Node) -> R<Vec<(Name, Option<Span>)>> {
        let mut out = Vec::new();
        for e in self.list(n)?.to_vec() {
            let (ctor, e) = self.ctor(&e, "SynRowEntry")?;
            let name = match ctor {
                "EffName" => Name::from(self.text(self.field(e, 0)?)?),
                "EffApplied" => {
                    let head = self.text(self.field(e, 0)?)?;
                    let mut arguments = Vec::new();
                    for a in self.list(self.field(e, 1)?)?.to_vec() {
                        arguments.push(self.expr(&a)?);
                    }
                    let universal = self.boolean(self.field(e, 2)?)?;
                    let parameters = self
                        .list(self.field(e, 3)?)?
                        .iter()
                        .map(|p| self.text(p))
                        .collect::<R<Vec<_>>>()?;
                    Name::Written(std::sync::Arc::new(crate::identity::WrittenEffect::new(
                        head, arguments, parameters, universal,
                    )))
                }
                other => return Err(format!("expected a SynRowEntry, found {other}")),
            };
            let last = if ctor == "EffName" { 1 } else { 4 };
            let mark = self.opt(self.field(e, last)?, &mut |s, n| s.span_of(n))?;
            out.push((name, mark));
        }
        Ok(out)
    }

    /// A row a macro wrote, without its `^` marks.
    fn row(&mut self, n: &Node) -> R<Vec<Name>> {
        Ok(self.row_marked(n)?.into_iter().map(|(name, _)| name).collect())
    }

    pub fn expr(&mut self, n: &Node) -> R<SurfaceTerm> {
        let (ctor, _) = self.ctor(n, "SynExpr")?;
        let term = |kind, span| SurfaceTerm::new(kind, span);
        let sp = |this: &mut Self, i: usize| -> R<Span> {
            let f = this.field(n, i)?;
            this.span_of(f)
        };
        Ok(match ctor {
            "ExVar" => {
                let id = self.field(n, 0)?;
                let name = self.ident(id)?;
                let span = self.ident_span(id)?;
                term(TermKind::Var(name), span)
            }
            "ExAtom" => {
                let atom = self.field(n, 0)?.as_int().ok_or("an atom is a number")?;
                let atom = atom as u64;
                let name = match self.opened.iter().rev().find(|(a, _)| *a == atom) {
                    Some((_, name)) => name.clone(),
                    None if atom >= OPEN_ATOM => {
                        return Err(msg!("surface-scope-extrusion", atom = atom).to_string());
                    }
                    None => self
                        .atoms
                        .get(&atom)
                        .ok_or("macro.unknown_atom: an atom is not one of the input's")?
                        .clone(),
                };
                term(TermKind::Var(name), sp(self, 1)?)
            }
            "ExNat" => term(TermKind::Nat(self.text(self.field(n, 0)?)?), sp(self, 1)?),
            "ExText" => term(TermKind::Text(self.text(self.field(n, 0)?)?), sp(self, 1)?),
            "ExFloat" => term(TermKind::Float(self.text(self.field(n, 0)?)?), sp(self, 1)?),
            "ExBool" => term(
                TermKind::Bool(self.boolean(self.field(n, 0)?)?),
                sp(self, 1)?,
            ),
            "ExUnit" => {
                let span = sp(self, 0)?;
                SurfaceTerm::unit(span)
            }
            "ExApp" => {
                let function = self.expr(self.field(n, 0)?)?;
                let arguments = self.exprs(self.field(n, 1)?)?;
                // A call a macro writes is checked as one the source writes: its
                // implicit arguments are given by name, `f(<x: v>)`, there too.
                term(
                    TermKind::App {
                        function: Box::new(function),
                        arguments,
                    },
                    sp(self, 2)?,
                )
                .macro_call()
            }
            "ExPi" => {
                let mut params = Vec::new();
                let mut unused = Vec::new();
                for p in self.list(self.field(n, 0)?)?.to_vec() {
                    let name = match p.named("name").ok_or("a SynParam has a name")?.as_option() {
                        Some(Some(id)) => Some(self.local_ident(id)?),
                        _ => None,
                    };
                    params.push((
                        name,
                        self.expr(p.named("ty").ok_or("a SynParam has a ty")?)?,
                    ));
                    let mark = match p.named("unused") {
                        Some(u) => self.opt(u, &mut |s, n| s.span_of(n))?,
                        None => None,
                    };
                    unused.push(mark);
                }
                if unused.iter().all(Option::is_none) {
                    unused.clear();
                }
                let result = self.expr(self.field(n, 1)?)?;
                let effects = self.opt(self.field(n, 2)?, &mut |this, e| this.row(e))?;
                term(
                    TermKind::Pi {
                        params,
                        result: Box::new(result),
                        effects,
                        unused,
                    },
                    sp(self, 3)?,
                )
            }
            "ExLam" => {
                let mut params = Vec::new();
                let mut types = Vec::new();
                let mut unused_params = Vec::new();
                let depth = self.opened.len();
                for b in self.list(self.field(n, 0)?)?.to_vec() {
                    // The written type is read outside the parameters.
                    types.push(match b.ctor_name() {
                        Some("BName") => {
                            self.opt(self.field(&b, 1)?, &mut |this, e| this.expr(e))?
                        }
                        _ => None,
                    });
                    unused_params.push(self.binder_unused(&b)?);
                    params.push(self.binder(&b)?);
                }
                if types.iter().all(Option::is_none) {
                    types.clear();
                }
                if unused_params.iter().all(Option::is_none) {
                    unused_params.clear();
                }
                let body = self.expr(self.field(n, 1)?)?;
                self.opened.truncate(depth);
                term(
                    TermKind::Lam {
                        params,
                        body: Box::new(body),
                        types,
                        unused_params,
                    },
                    sp(self, 2)?,
                )
            }
            "ExIf" => {
                let condition = self.expr(self.field(n, 0)?)?;
                let then = self.expr(self.field(n, 1)?)?;
                let otherwise = self.opt(self.field(n, 2)?, &mut |this, e| this.expr(e))?;
                term(
                    TermKind::If {
                        condition: Box::new(condition),
                        then: Box::new(then),
                        otherwise: otherwise.map(Box::new),
                    },
                    sp(self, 3)?,
                )
            }
            "ExField" => {
                let base = self.expr(self.field(n, 0)?)?;
                let name = self.text(self.field(n, 1)?)?;
                term(
                    TermKind::Field {
                        base: Box::new(base),
                        name,
                    },
                    sp(self, 2)?,
                )
            }
            "ExBlock" => {
                let stmts = self.stmts(self.field(n, 0)?)?;
                term(TermKind::Block(stmts), sp(self, 1)?)
            }
            "ExPerform" => {
                let id = self.field(n, 0)?;
                let effect = self.ident(id)?;
                let args = self.exprs(self.field(n, 1)?)?;
                term(
                    TermKind::Perform {
                        effect: effect,
                        args,
                    },
                    sp(self, 2)?,
                )
            }
            "ExHandle" => {
                let body = self.expr(self.field(n, 0)?)?;
                let mut handlers = Vec::new();
                for h in self.list(self.field(n, 1)?)?.to_vec() {
                    handlers.push(self.handler(&h)?);
                }
                term(
                    TermKind::Handle {
                        body: Box::new(body),
                        handlers,
                    },
                    sp(self, 2)?,
                )
            }
            "ExBudget" | "ExBudgetMemory" => {
                let steps = self.expr(self.field(n, 0)?)?;
                let body = self.expr(self.field(n, 1)?)?;
                let limit = if ctor == "ExBudget" {
                    BudgetLimit::Steps
                } else {
                    BudgetLimit::Memory
                };
                term(
                    TermKind::Budget {
                        limit,
                        steps: Box::new(steps),
                        body: Box::new(body),
                    },
                    sp(self, 2)?,
                )
            }
            "ExMatch" => {
                let scrutinee = self.expr(self.field(n, 0)?)?;
                let result = self.opt(self.field(n, 1)?, &mut |this, e| this.expr(e))?;
                let mut arms = Vec::new();
                for a in self.list(self.field(n, 2)?)?.to_vec() {
                    arms.push(self.arm(&a)?);
                }
                let binder = self.opt(self.field(n, 3)?, &mut |this, x| this.local_ident(x))?;
                let binder_unused = self.opt(self.field(n, 4)?, &mut |s, x| s.span_of(x))?;
                term(
                    TermKind::Match {
                        binder: binder.map(crate::identity::Name::from),
                        binder_unused,
                        scrutinee: Box::new(scrutinee),
                        result: result.map(Box::new),
                        arms,
                    },
                    sp(self, 5)?,
                )
            }
            "ExRecord" => {
                let id = self.field(n, 0)?;
                let name = self.ident(id)?;
                let mut fields = Vec::new();
                for p in self.list(self.field(n, 1)?)?.to_vec() {
                    let (v, k) = members(&p, "SynExpr", "Text")?;
                    fields.push((self.text(k)?, self.expr(v)?));
                }
                // The record a quoted `#(a, b)` was quoted as (spelled as the prelude's
                // `Pair`, with the quote's scope mark) is read back as the `#(a, b)` it
                // was, so a product written in a quote is checked as the product it is
                // outside one, each member against the member expected in its place.
                if let Name::Spelled(spelled) = &name
                    && scope::split(spelled).0 == quoted_pair()
                    && fields.len() == 2
                    && fields[0].0 == "fst"
                    && fields[1].0 == "snd"
                {
                    let mut fields = fields;
                    let snd = fields.pop().expect("two").1;
                    let fst = fields.pop().expect("two").1;
                    return Ok(SurfaceTerm::pair_value(fst, snd, sp(self, 2)?));
                }
                // The implicit arguments a macro gives by name, `f(<x: v>)`, are
                // the record of the internal name whatever scope the macro wrote it in.
                let name = match &name {
                    Name::Spelled(spelled) if scope::split(spelled).0 == crate::IMPLICITS => {
                        crate::IMPLICITS.into()
                    }
                    _ => name,
                };
                term(
                    TermKind::Record {
                        name: name,
                        fields,
                        base: None,
                    },
                    sp(self, 2)?,
                )
            }
            "ExBorrow" => {
                let mutable = self.boolean(self.field(n, 0)?)?;
                let inner = self.expr(self.field(n, 1)?)?;
                term(
                    TermKind::Borrow {
                        orig: false, rc: false,
                        mutable,
                        term: Box::new(inner),
                    },
                    sp(self, 2)?,
                )
            }
            "ExUnion" => {
                let items = self.exprs(self.field(n, 0)?)?;
                term(TermKind::Union(items), sp(self, 1)?)
            }
            "ExProduct" => {
                let items = self.exprs(self.field(n, 0)?)?;
                SurfaceTerm::product_type(items, sp(self, 1)?)
            }
            "ExTagged" => {
                let tag = self.text(self.field(n, 0)?)?;
                let inner = self.expr(self.field(n, 1)?)?;
                term(
                    TermKind::Tagged {
                        tag,
                        term: Box::new(inner),
                    },
                    sp(self, 2)?,
                )
            }
            "ExExists" => {
                let b = self.field(n, 0)?;
                let unused = self.binder_unused(b)?;
                let binder = self.binder(b)?;
                let domain = self.expr(self.field(n, 1)?)?;
                let body = self.expr(self.field(n, 2)?)?;
                term(
                    TermKind::Exists {
                        binder,
                        domain: Box::new(domain),
                        body: Box::new(body),
                        unused,
                    },
                    sp(self, 3)?,
                )
            }
            "ExFnKind" => {
                let kind = self.text(self.field(n, 0)?)?;
                let ty = self.expr(self.field(n, 1)?)?;
                term(
                    TermKind::FnKind {
                        kind,
                        ty: Box::new(ty),
                    },
                    sp(self, 2)?,
                )
            }
            "ExBorrowLam" => {
                let mut borrows = Vec::new();
                for b in self.list(self.field(n, 0)?)?.to_vec() {
                    borrows.push(self.opt(&b, &mut |this, x| this.boolean(x))?);
                }
                let lam = self.expr(self.field(n, 1)?)?;
                term(
                    TermKind::BorrowLam {
                        borrows,
                        lam: Box::new(lam),
                    },
                    sp(self, 2)?,
                )
            }
            "ExMacroCall" => {
                let id = self.field(n, 0)?;
                let name = self.ident(id)?;
                let span = self.ident_span(id)?;
                let text = self.text(self.field(n, 1)?)?;
                let at = self
                    .field(n, 2)?
                    .named("id")
                    .and_then(Node::as_int)
                    .unwrap_or(0) as u32;
                term(
                    TermKind::MacroCall {
                        name: name.to_string(),
                        arg: Box::new(term(
                            TermKind::SyntaxLit(Box::new(SyntaxLit {
                                name: None,
                                text,
                                start: at,
                                shifts: Vec::new(),
                                error: None,
                                span,
                            })),
                            span,
                        )),
                    },
                    span,
                )
            }
            "ExMacroExpr" => {
                let id = self.field(n, 0)?;
                let name = self.ident(id)?;
                let span = self.ident_span(id)?;
                let arg = self.expr(self.field(n, 1)?)?;
                term(
                    TermKind::MacroCall {
                        name: name.to_string(),
                        arg: Box::new(arg),
                    },
                    span,
                )
            }
            "ExHole" => term(TermKind::Hole(self.text(self.field(n, 0)?)?), sp(self, 1)?),
            "ExStep" => {
                let id = self.field(n, 0)?;
                // The tactic is found by the name it is registered under.
                let tactic = self.text(id.named("name").ok_or("a SynIdent has a name")?)?;
                let call = self.ident_span(id)?;
                let arg = self.expr(self.field(n, 1)?)?;
                let before = self.opt(self.field(n, 2)?, &mut |this, e| this.expr(e))?;
                let mut arms = Vec::new();
                for a in self.list(self.field(n, 3)?)?.to_vec() {
                    let depth = self.opened.len();
                    let mut binders = Vec::new();
                    let mut unused_binders = Vec::new();
                    for b in self
                        .list(a.named("binders").ok_or("a SynStepArm has binders")?)?
                        .to_vec()
                    {
                        let ty = match b.ctor_name() {
                            Some("BName") => {
                                self.opt(self.field(&b, 1)?, &mut |this, e| this.expr(e))?
                            }
                            _ => None,
                        }
                        .ok_or("the variable of a step's arm has a type")?;
                        unused_binders.push(self.binder_unused(&b)?);
                        binders.push((self.binder(&b)?, ty));
                    }
                    if unused_binders.iter().all(Option::is_none) {
                        unused_binders.clear();
                    }
                    let goal = self.expr(a.named("goal").ok_or("a SynStepArm has a goal")?)?;
                    let body = self.expr(a.named("body").ok_or("a SynStepArm has a body")?)?;
                    self.opened.truncate(depth);
                    let span = Span::new(goal.span.start, body.span.end.max(goal.span.end));
                    arms.push(crate::surface::StepArm {
                        binders,
                        unused_binders,
                        goal,
                        body,
                        span,
                    });
                }
                term(
                    TermKind::Step(Box::new(crate::surface::Step {
                        tactic: tactic.to_string(),
                        arg,
                        call,
                        before,
                        arms,
                    })),
                    sp(self, 4)?,
                )
            }
            other => return Err(format!("{other} is not a SynExpr")),
        })
    }

    fn binder(&mut self, n: &Node) -> R<crate::identity::Name> {
        match n.ctor_name() {
            Some("BName") => self.local_ident(self.field(n, 0)?),
            Some("BAtom") => {
                let atom = self.field(n, 0)?.as_int().ok_or("an atom is a number")? as u64;
                if atom >= OPEN_ATOM {
                    let name = crate::identity::Name::Local(crate::identity::LocalRef::fresh(
                        format!("_a{atom}"),
                    ));
                    self.opened.push((atom, name.clone()));
                    return Ok(name);
                }
                self.atoms
                    .get(&atom)
                    .cloned()
                    .ok_or_else(|| "macro.unknown_atom: an atom is not one of the input's".into())
            }
            _ => Err("expected a SynBinder".into()),
        }
    }

    /// Where `^` was written on a `BName`, when present.
    fn binder_unused(&mut self, n: &Node) -> R<Option<Span>> {
        match n.ctor_name() {
            Some("BName") => match n.field(2) {
                Some(u) => self.opt(u, &mut |s, n| s.span_of(n)),
                None => Ok(None),
            },
            _ => Ok(None),
        }
    }

    pub fn stmts(&mut self, n: &Node) -> R<Vec<Stmt>> {
        let items = self.list(n)?.to_vec();
        items.iter().map(|s| self.stmt(s)).collect()
    }

    pub fn stmt(&mut self, n: &Node) -> R<Stmt> {
        let (ctor, _) = self.ctor(n, "SynStmt")?;
        let opt_expr = |this: &mut Self, i: usize| -> R<Option<SurfaceTerm>> {
            let f = this.field(n, i)?;
            this.opt(f, &mut |t, e| t.expr(e))
        };
        Ok(match ctor {
            "StLet" => Stmt::Let {
                stack: None,
                name: self.local_ident(self.field(n, 0)?)?,
                ty: opt_expr(self, 1)?,
                value: self.expr(self.field(n, 2)?)?,
                borrow: self.boolean(self.field(n, 3)?)?,
                borrow_mut: self.boolean(self.field(n, 4)?)?,
                unused: self.opt(self.field(n, 5)?, &mut |s, n| s.span_of(n))?,
            },
            "StVar" => Stmt::Var {
                stack: None,
                name: self.local_ident(self.field(n, 0)?)?,
                ty: opt_expr(self, 1)?,
                value: self.expr(self.field(n, 2)?)?,
                borrow: self.boolean(self.field(n, 3)?)?,
                unused: self.opt(self.field(n, 4)?, &mut |s, n| s.span_of(n))?,
            },
            "StAssign" => Stmt::Assign {
                name: self.ident(self.field(n, 0)?)?,
                place: None,
                value: self.expr(self.field(n, 1)?)?,
                deref: None,
            },
            "StFn" => Stmt::Fn(self.fn_decl(self.field(n, 0)?)?),
            "StExpr" => Stmt::Expr(self.expr(self.field(n, 0)?)?),
            "StWhile" => Stmt::While {
                condition: self.expr(self.field(n, 0)?)?,
                body: self.expr(self.field(n, 1)?)?,
            },
            "StReturn" => Stmt::Return(opt_expr(self, 0)?),
            "StTheorem" => Stmt::Theorem(self.theorem(self.field(n, 0)?)?),
            "StDef" => Stmt::Def(self.theorem(self.field(n, 0)?)?),
            "StStruct" => Stmt::Struct(self.data(self.field(n, 0)?)?),
            "StEnum" => Stmt::Enum(self.data(self.field(n, 0)?)?),
            "StInductive" => Stmt::Inductive(self.inductive(self.field(n, 0)?)?),
            "StEffect" => Stmt::Effect(self.effect(self.field(n, 0)?)?),
            "StClass" => Stmt::Class(self.class(self.field(n, 0)?)?),
            "StInstance" => Stmt::Instance(self.instance(self.field(n, 0)?)?),
            "StMutual" => Stmt::Mutual {
                items: self.stmts(self.field(n, 0)?)?,
                span: self.span_of(self.field(n, 1)?)?,
            },
            "StModule" => {
                use crate::surface::Vis;
                let name = self.local_ident(self.field(n, 0)?)?.to_string();
                let vis = if self.boolean(self.field(n, 1)?)? {
                    Vis::Pub
                } else {
                    Vis::Private
                };
                let mut items = self.stmts(self.field(n, 2)?)?;
                let visibility = self.list(self.field(n, 3)?)?;
                if items.len() != visibility.len() {
                    return Err("a module has one visibility per statement".into());
                }
                for (item, tag) in items.iter_mut().zip(visibility) {
                    let vis = match self.text(tag)?.as_str() {
                        "" => Vis::Private,
                        "pub " => Vis::Pub,
                        "pub(handle) " if matches!(item, Stmt::Effect(e) if e.set.is_none()) => {
                            Vis::Handle
                        }
                        "pub(open) " => Vis::Open,
                        _ => return Err("invalid module member visibility".into()),
                    };
                    if let Some(v) = item.vis_mut() {
                        *v = vis;
                    }
                }
                Stmt::Module {
                    name,
                    vis,
                    items,
                    span: self.span_of(self.field(n, 4)?)?,
                }
            }
            "StReexport" => {
                let module = self.local_ident(self.field(n, 0)?)?.to_string();
                let mut names = Vec::new();
                for id in self.list(self.field(n, 1)?)?.to_vec() {
                    names.push((self.local_ident(&id)?.to_string(), self.ident_span(&id)?));
                }
                Stmt::Reexport {
                    module,
                    names,
                    aliases: None,
                    span: self.span_of(self.field(n, 2)?)?,
                }
            }
            "StMacroCall" => {
                let expr = self.expr(&Node::ctor(
                    "SynExpr::ExMacroCall",
                    vec![
                        self.field(n, 0)?.clone(),
                        self.field(n, 1)?.clone(),
                        self.field(n, 2)?.clone(),
                    ],
                ))?;
                Stmt::Expr(expr)
            }
            other => return Err(format!("{other} is not a SynStmt")),
        })
    }

    fn fn_decl(&mut self, n: &Node) -> R<FnDecl> {
        let get = |k: &str| n.named(k).ok_or_else(|| format!("a SynFn has {k}"));
        let name_node = get("name")?;
        let name = self.ident(name_node)?;
        let span = self.span_of(get("span")?)?;
        let (generics, rows) = split_generics(
            self.list(get("generics")?)?
                .iter()
                .map(|t| self.text(t))
                .collect::<R<Vec<_>>>()?,
        );
        let mut generic_types = Vec::new();
        for ty in self.list(get("generic_types")?)?.to_vec() {
            generic_types.push(self.expr(&ty)?);
        }
        if !generic_types.is_empty() && generic_types.len() != generics.len() {
            return Err("SynFn.generic_types must be empty or match generics".into());
        }
        let mut bounds = Vec::new();
        for b in self.list(get("bounds")?)?.to_vec() {
            bounds.push(self.opt(&b, &mut |this, x| this.text(x))?);
        }
        let mut params = Vec::new();
        for p in self.list(get("params")?)?.to_vec() {
            params.push(self.local_ident(&p)?);
        }
        let mut borrows = Vec::new();
        for b in self.list(get("borrows")?)?.to_vec() {
            borrows.push(self.opt(&b, &mut |this, x| this.boolean(x))?);
        }
        let mut param_types = Vec::new();
        for t in self.list(get("param_types")?)?.to_vec() {
            param_types.push(self.opt(&t, &mut |this, x| this.expr(x))?);
        }
        let result = self.opt(get("result")?, &mut |this, x| this.expr(x))?;
        let marked = self.opt(get("effects")?, &mut |this, x| this.row_marked(x))?;
        // `^` before an entry is kept as the row written; a row with none keeps no written row.
        let written_effects = marked
            .as_ref()
            .filter(|m| m.iter().any(|(_, mark)| mark.is_some()))
            .map(|m| {
                m.iter()
                    .map(|(name, unused)| crate::surface::WrittenRowEffect {
                        name: name.clone(),
                        unused: *unused,
                        span,
                        members: None,
                    })
                    .collect::<Vec<_>>()
            });
        let effects = marked.map(|m| m.into_iter().map(|(name, _)| name).collect::<Vec<_>>());
        let where_ = self.constraints(get("where_")?, span)?;
        let body = self.expr(get("body")?)?;
        let unused = match get("unused") {
            Ok(u) => self.opt(u, &mut |s, n| s.span_of(n))?,
            Err(_) => None,
        };
        let unused_generics = self.unused_spans_of(n, "unused_generics")?;
        let unused_params = self.unused_spans_of(n, "unused_params")?;
        Ok(FnDecl {
            lends: None,
            budget: None,
            vis: crate::surface::Vis::Open,
            opaque: false,
            ghost: false,
            decreasing_by: None,
            generates: None,
            name: name,
            generic_types,
            generics,
            rows,
            bounds: bounds.into_iter().map(|b| b.map(Into::into)).collect(),
            bound_spans: Vec::new(),
            params,
            borrows,
            param_types,
            result,
            effects,
            written_effects,
            row_hole: None,
            where_,
            span,
            body,
            unused,
            unused_generics,
            unused_params,
        })
    }

    fn laws(&mut self, n: &Node) -> R<Vec<LawDecl>> {
        let mut laws = Vec::new();
        for l in self.list(n)?.to_vec() {
            let theorem = self.theorem(&l)?;
            laws.push(LawDecl {
                name: theorem.name.clone(),
                span: theorem.span,
                theorem,
            });
        }
        Ok(laws)
    }

    fn class(&mut self, n: &Node) -> R<ClassDecl> {
        let get = |k: &str| n.named(k).ok_or_else(|| format!("a SynClass has {k}"));
        let name = self.ident(get("name")?)?;
        let span = self.span_of(get("span")?)?;
        let parameters = self.params(get("params")?)?;
        let bound = self.opt(get("bound")?, &mut |this, x| this.text(x))?;
        let mut methods = Vec::new();
        for m in self.list(get("methods")?)?.to_vec() {
            let mut method = self.fn_decl(&m)?;
            // A class method has no body.
            method.body = SurfaceTerm::new(TermKind::Other("ExternFn".into()), method.span);
            methods.push(method);
        }
        let laws = self.laws(get("laws")?)?;
        let inductive = self.boolean(get("is_inductive")?)?;
        let param = parameters
            .first()
            .map(|(n, _)| n.clone())
            .ok_or("a SynClass has a parameter")?;
        Ok(ClassDecl {
            parents: self.constraints(get("parents")?, span)?,
            arity: parameters.len(),
            parameters,
            unused_parameters: self.unused_spans_of(n, "unused_parameters")?,
            name,
            vis: crate::surface::Vis::Open,
            param,
            bound,
            methods,
            laws,
            inductive,
            span,
        })
    }

    fn constraints(&mut self, n: &Node, span: Span) -> R<Vec<Constraint>> {
        let mut where_ = Vec::new();
        for c in self.list(n)?.to_vec() {
            let field = |k: &str| c.named(k).ok_or_else(|| format!("a SynConstraint has {k}"));
            let mut arguments = Vec::new();
            for a in self.list(field("arguments")?)?.to_vec() {
                arguments.push(self.expr(&a)?);
            }
            where_.push(Constraint {
                arguments,
                class: self.ident(field("class_name")?)?,
                ty: self.expr(field("ty")?)?,
                span,
            });
        }
        Ok(where_)
    }

    fn instance(&mut self, n: &Node) -> R<InstanceDecl> {
        let get = |k: &str| n.named(k).ok_or_else(|| format!("a SynInstance has {k}"));
        let class = self.ident(get("class_name")?)?;
        let span = self.span_of(get("span")?)?;
        let exprs = |this: &mut Self, k: &str| -> R<Vec<SurfaceTerm>> {
            let mut out = Vec::new();
            for e in this.list(get(k)?)?.to_vec() {
                out.push(this.expr(&e)?);
            }
            Ok(out)
        };
        let generic_types = exprs(self, "generic_types")?;
        let arguments = exprs(self, "arguments")?;
        let generics: Vec<Name> = self
            .list(get("generics")?)?
            .iter()
            .map(|t| self.text(t).map(Name::from))
            .collect::<R<_>>()?;
        if !generic_types.is_empty() && generic_types.len() != generics.len() {
            return Err("SynInstance.generic_types must be empty or match generics".into());
        }
        let mut bounds = Vec::new();
        for b in self.list(get("bounds")?)?.to_vec() {
            bounds.push(self.opt(&b, &mut |this, x| this.text(x))?.map(Into::into));
        }
        let head = self.expr(get("head")?)?;
        let infer_from = self.opt(get("infer_from")?, &mut |this, n| {
            this.read_infer_condition(n)
        })?;
        let where_ = self.constraints(get("where_")?, span)?;
        let mut methods = Vec::new();
        for m in self.list(get("methods")?)?.to_vec() {
            methods.push(self.fn_decl(&m)?);
        }
        let laws = self.laws(get("laws")?)?;
        Ok(InstanceDecl {
            generic_types,
            arguments,
            generics,
            unused_generics: self.unused_spans_of(n, "unused_generics")?,
            bounds,
            class,
            head,
            infer_from,
            where_,
            methods,
            laws,
            span,
        })
    }

    fn theorem(&mut self, n: &Node) -> R<TheoremDecl> {
        let get = |k: &str| n.named(k).ok_or_else(|| format!("a SynTheorem has {k}"));
        let name = self.ident(get("name")?)?;
        let span = self.span_of(get("span")?)?;
        let implicit = get("implicit")?.as_int().unwrap_or(0) as usize;
        let mut params = Vec::new();
        for p in self.list(get("params")?)?.to_vec() {
            let (v, k) = members(&p, "SynExpr", "SynIdent")?;
            params.push((self.local_ident(k)?, self.expr(v)?));
        }
        let ty = self.expr(get("ty")?)?;
        let body = self.opt(get("body")?, &mut |this, x| this.expr(x))?;
        let unused = match get("unused") {
            Ok(u) => self.opt(u, &mut |s, n| s.span_of(n))?,
            Err(_) => None,
        };
        let mut unused_params = Vec::new();
        if let Ok(list_n) = get("unused_params") {
            for u in self.list(list_n)?.to_vec() {
                unused_params.push(self.opt(&u, &mut |s, n| s.span_of(n))?);
            }
        }
        if unused_params.iter().all(Option::is_none) {
            unused_params.clear();
        }
        Ok(TheoremDecl {
            copy_generics: Vec::new(),
            budget: None,
            vis: crate::surface::Vis::Open,
            decreasing_by: None,
            name: name,
            implicit,
            params,
            ty,
            body,
            span,
            unused,
            unused_params,
        })
    }

    fn params(&mut self, n: &Node) -> R<Vec<(crate::identity::Name, SurfaceTerm)>> {
        let mut params = Vec::new();
        for p in self.list(n)?.to_vec() {
            let (v, k) = members(&p, "SynExpr", "SynIdent")?;
            params.push((self.local_ident(k)?, self.expr(v)?));
        }
        Ok(params)
    }

    fn inductive(&mut self, n: &Node) -> R<InductiveDecl> {
        let get = |k: &str| n.named(k).ok_or_else(|| format!("a SynInductive has {k}"));
        let name = self.ident(get("name")?)?;
        let params = self.params(get("params")?)?;
        let sort = self.expr(get("sort")?)?;
        let span = self.span_of(get("span")?)?;
        let mut constructors = Vec::new();
        for c in self.list(get("ctors")?)?.to_vec() {
            let field = |k: &str| c.named(k).ok_or_else(|| format!("a SynIndCtor has {k}"));
            constructors.push(Constructor {
                name: self.ident(field("name")?)?,
                implicit: field("implicit")?.as_int().unwrap_or(0) as usize,
                params: self.params(field("params")?)?,
                result: self.expr(field("result")?)?,
            });
        }
        Ok(InductiveDecl {
            vis: crate::surface::Vis::Open,
            generates: Default::default(),
            name: name,
            params,
            sort,
            constructors,
            span,
        })
    }

    fn data(&mut self, n: &Node) -> R<DataDecl> {
        let get = |k: &str| n.named(k).ok_or_else(|| format!("a SynData has {k}"));
        let kind = self.opt(get("kind")?, &mut |this, x| this.text(x))?;
        let name = self.ident(get("name")?)?;
        let (generics, rows) = split_generics(
            self.list(get("generics")?)?
                .iter()
                .map(|t| self.text(t))
                .collect::<R<Vec<_>>>()?,
        );
        let span = self.span_of(get("span")?)?;
        let mut constructors = Vec::new();
        for c in self.list(get("ctors")?)?.to_vec() {
            let cname = self.ident(c.named("name").ok_or("a SynCtor has a name")?)?;
            let mut fields = Vec::new();
            for f in self
                .list(c.named("fields").ok_or("a SynCtor has fields")?)?
                .to_vec()
            {
                let (k, v) = members(&f, "Option(SynIdent)", "SynExpr")?;
                let key = self.opt(k, &mut |this, x| this.ident(x).map(|name| name.to_string()))?;
                fields.push((key, self.expr(v)?));
            }
            constructors.push(DataConstructor {
                name: cname,
                fields,
            });
        }
        Ok(DataDecl {
            vis: crate::surface::Vis::Open,
            kind,
            name: name,
            generics,
            unused_generics: self.unused_spans_of(n, "unused_generics")?,
            unused_fields: Vec::new(),
            no_borrow: Vec::new(),
            rows,
            constructors,
            host: false,
            borrowed: false,
            coerce: None,
            span,
        })
    }

    fn effect(&mut self, n: &Node) -> R<EffectDecl> {
        let get = |k: &str| n.named(k).ok_or_else(|| format!("a SynEffect has {k}"));
        let name = self.ident(get("name")?)?;
        let (generics, rows) = split_generics(
            self.list(get("generics")?)?
                .iter()
                .map(|t| self.text(t))
                .collect::<R<Vec<_>>>()?,
        );
        let mut params = Vec::new();
        for p in self.list(get("params")?)?.to_vec() {
            params.push(self.opt(&p, &mut |this, x| this.expr(x))?);
        }
        let result = self.opt(get("result")?, &mut |this, x| this.expr(x))?;
        let resume = self.opt(get("resume")?, &mut |this, x| this.text(x))?;
        let span = self.span_of(get("span")?)?;
        Ok(EffectDecl {
            module_scope: None,
            vis: crate::surface::Vis::Open,
            name: name,
            generics,
            bounds: Vec::new(),
            unused_generics: self.unused_spans_of(n, "unused_generics")?,
            rows,
            params,
            param_names: Vec::new(),
            result,
            resume,
            set: None,
            span,
        })
    }

    fn pattern(&mut self, n: &Node) -> R<Pattern> {
        let (ctor, _) = self.ctor(n, "SynPattern")?;
        Ok(match ctor {
            "PtWild" => Pattern::Wild,
            "PtBind" => {
                let name = self.local_ident(self.field(n, 0)?)?;
                let unused = match n.field(1) {
                    Some(u) => self.opt(u, &mut |s, n| s.span_of(n))?,
                    None => None,
                };
                Pattern::Bind { name, unused }
            }
            "PtInt" => Pattern::Int(self.field(n, 0)?.as_int().ok_or("expected an i64")?),
            "PtBool" => Pattern::Bool(self.boolean(self.field(n, 0)?)?),
            "PtText" => Pattern::Text(self.text(self.field(n, 0)?)?),
            "PtCtor" => {
                let name = self.ident(self.field(n, 0)?)?;
                let mut args = Vec::new();
                for a in self.list(self.field(n, 1)?)?.to_vec() {
                    args.push(self.pattern(&a)?);
                }
                Pattern::Ctor { name: name, args }
            }
            "PtRecord" => {
                let name = self.ident(self.field(n, 0)?)?;
                let mut fields = Vec::new();
                for p in self.list(self.field(n, 1)?)?.to_vec() {
                    let (v, k) = members(&p, "SynPattern", "Text")?;
                    fields.push((self.text(k)?, self.pattern(v)?));
                }
                Pattern::Record { name: name, fields }
            }
            other => return Err(format!("{other} is not a SynPattern")),
        })
    }

    fn arm(&mut self, n: &Node) -> R<MatchArm> {
        let get = |k: &str| n.named(k).ok_or_else(|| format!("a SynArm has {k}"));
        Ok(MatchArm {
            goal: self.opt(get("goal")?, &mut |this, x| this.expr(x))?,
            pattern: self.pattern(get("pattern")?)?,
            guard: self.opt(get("guard")?, &mut |this, x| this.expr(x))?,
            body: self.expr(get("body")?)?,
        })
    }

    fn handler(&mut self, n: &Node) -> R<Handler> {
        let (ctor, _) = self.ctor(n, "SynHandler")?;
        Ok(match ctor {
            "HReturn" => Handler::Return {
                pattern: self.pattern(self.field(n, 0)?)?,
                body: self.expr(self.field(n, 1)?)?,
            },
            "HOp" => {
                let effect = self.ident(self.field(n, 0)?)?;
                let mut patterns = Vec::new();
                for p in self.list(self.field(n, 1)?)?.to_vec() {
                    patterns.push(self.pattern(&p)?);
                }
                let cont = self.opt(self.field(n, 2)?, &mut |this, x| this.local_ident(x))?;
                let cont_unused = self.opt(self.field(n, 3)?, &mut |s, x| s.span_of(x))?;
                let guard = self.opt(self.field(n, 4)?, &mut |this, x| this.expr(x))?;
                let body = self.expr(self.field(n, 5)?)?;
                let mut forall = Vec::new();
                for t in self.list(self.field(n, 6)?)?.to_vec() {
                    forall.push(crate::identity::Name::Spelled(self.text(&t)?));
                }
                let mut args = Vec::new();
                for t in self.list(self.field(n, 7)?)?.to_vec() {
                    args.push(self.expr(&t)?);
                }
                let instance = Instance { forall, args };
                Handler::Operation {
                    effect,
                    instance,
                    patterns,
                    cont: cont.map(crate::identity::Name::from),
                    cont_unused,
                    guard,
                    body,
                }
            }
            other => return Err(format!("{other} is not a SynHandler")),
        })
    }
}

#[cfg(test)]
mod reference_tests {
    use super::*;
    use crate::identity::{LocalRef, Name};
    use std::collections::{HashMap, HashSet};

    #[test]
    fn global_syntax_roundtrip_preserves_identity_even_if_display_is_edited() {
        let first = Name::Global(crate::identity::DeclRef::fresh("value"));
        let second = Name::Global(crate::identity::DeclRef::fresh("value"));
        let lift = Lift {
            scopes: &[1],
            quote: false,
            atoms: None,
            spans: None,
            reflip: None,
        };
        let atoms = HashMap::new();
        let mut fresh = |at| Span::new(at, at + 1);
        let mut lower = Lower {
            scope: 7,
            fresh: &mut fresh,
            captures: vec![],
            atoms: &atoms,
            opened: vec![],
        };
        for reference in [first, second] {
            let mut ident = lift.ident(&reference, Span::new(0, 1));
            let Node::Ctor(_, fields) = &mut ident else {
                panic!("identifier")
            };
            fields
                .iter_mut()
                .find(|(label, _)| label.as_deref() == Some("name"))
                .unwrap()
                .1 = Node::text("different");
            assert_eq!(lower.ident(&ident).unwrap(), reference);
            let variable = ex("ExVar", vec![ident]);
            assert_eq!(variable.open_var("different", 99), Some(variable.clone()));
            let restored = lower.expr(&variable).unwrap();
            let output = scope::resolve(vec![Stmt::Expr(restored)], &HashSet::new());
            let Stmt::Expr(restored) = &output[0] else {
                panic!("expression")
            };
            assert!(matches!(&*restored.kind, TermKind::Var(name) if name == &reference));
        }
    }

    #[test]
    fn identifier_payload_does_not_accept_text_or_integers_as_a_reference() {
        let lift = Lift {
            scopes: &[],
            quote: false,
            atoms: None,
            spans: None,
            reflip: None,
        };
        let atoms = HashMap::new();
        let mut fresh = |at| Span::new(at, at + 1);
        let mut lower = Lower {
            scope: 7,
            fresh: &mut fresh,
            captures: vec![],
            atoms: &atoms,
            opened: vec![],
        };
        for forged in [Node::text("value"), Node::Int(1)] {
            let mut ident = lift.ident(&Name::from("value"), Span::new(0, 1));
            let Node::Ctor(_, fields) = &mut ident else {
                panic!("identifier")
            };
            fields
                .iter_mut()
                .find(|(label, _)| label.as_deref() == Some("declaration"))
                .unwrap()
                .1 = Node::some(forged);
            assert!(lower.ident(&ident).is_err());
        }
    }

    #[test]
    fn atoms_preserve_distinct_references_with_the_same_display() {
        let first = Name::Local(LocalRef::fresh("value"));
        let second = Name::Local(LocalRef::fresh("value"));
        let names = HashMap::from([(first.clone(), 1), (second.clone(), 2)]);
        let atoms = HashMap::from([(1, first.clone()), (2, second.clone())]);
        let lift = Lift {
            scopes: &[],
            quote: false,
            atoms: Some(&names),
            spans: None,
            reflip: None,
        };
        let mut fresh = |at| Span::new(at, at + 1);
        let mut lower = Lower {
            scope: 7,
            fresh: &mut fresh,
            captures: Vec::new(),
            atoms: &atoms,
            opened: Vec::new(),
        };
        for reference in [first, second] {
            let term = SurfaceTerm::var(&reference, Span::new(0, 1));
            let node = lift.expr(&term).unwrap();
            let restored = lower.expr(&node).unwrap();
            let output = scope::resolve(vec![Stmt::Expr(restored)], &HashSet::new());
            let Stmt::Expr(restored) = &output[0] else {
                panic!("expression");
            };
            assert!(matches!(&*restored.kind, TermKind::Var(name) if name == &reference));
        }
    }
}

/// The spelling of the prelude's `Pair` that a quoted `#(a, b)` is a record of.
fn quoted_pair() -> String {
    format!(
        "{}{}Pair",
        crate::surface::qualify::PRELUDE_MODULE,
        crate::surface::qualify::SEPARATOR
    )
}
