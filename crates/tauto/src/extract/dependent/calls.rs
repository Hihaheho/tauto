//! Source-slot calling convention and direct-call specialization.
use super::*;

type Callees = BTreeMap<Name, Vec<Vec<SurfaceTerm>>>;
#[derive(Default)]
pub(super) struct Applications {
    sites: HashMap<(crate::surface::TermId, usize), Callees>,
}
impl Applications {
    pub(super) fn new(checked: &Checked) -> Self {
        let mut out = Self::default();
        for site in &checked.application_sites {
            // Effect elaboration explicitly supplies the operation/answer
            // pair, although the source call does not write either slot.
            let row_slots = checked
                .row_parameter_slots
                .get(&site.callee)
                .map_or(0, |slots| slots.len());
            let written = site.written.saturating_sub(row_slots);
            let choices = out
                .sites
                .entry((site.occurrence, written))
                .or_default()
                .entry(site.callee.clone())
                .or_default();
            if !choices.iter().any(|args| Self::same(args, &site.arguments)) {
                choices.push(site.arguments.clone());
            }
        }
        out
    }
    /// The same arguments, their binders read as the same where they stand
    /// at the same place: a site checked twice (an instance's method body,
    /// say) records `(b: Body) -> Text` with a fresh `b` each time.
    fn same(a: &[SurfaceTerm], b: &[SurfaceTerm]) -> bool {
        a.len() == b.len()
            && a.iter()
                .zip(b)
                .all(|(a, b)| tauto_kernel::check::same_up_to_binders(a, b))
    }
    fn inserted(
        &self,
        occurrence: crate::surface::TermId,
        written: usize,
        callee: Option<&Name>,
    ) -> Result<Option<Vec<SurfaceTerm>>, Message> {
        let Some(site) = self.sites.get(&(occurrence, written)) else {
            return Ok(None);
        };
        let candidates: Vec<_> = match callee {
            Some(name) => site.get(name).into_iter().flatten().collect(),
            None => site.values().flatten().collect(),
        };
        let Some(first) = candidates.first() else {
            return Ok(None);
        };
        if !candidates.iter().all(|args| Self::same(first, args)) {
            return Err(
                "dependent extraction: inconsistent implicit application references".into(),
            );
        }
        Ok(Some((*first).clone()))
    }
}

impl Eraser<'_> {
    pub(super) fn arity(&self, name: &Name) -> usize {
        self.checked
            .arities
            .get(name)
            .copied()
            .unwrap_or(self.checked.signatures[name].params.len())
    }
    pub(super) fn roles(&self, name: &Name) -> Result<Vec<Role>, Message> {
        let sig = self
            .checked
            .source_call_signature(name)
            .ok_or_else(|| format!("dependent extraction: no signature for {name}"))?;
        let mut rs = sig.params.clone();
        if let Some(fam) = self
            .checked
            .families
            .values()
            .find(|f| f.ctors.iter().any(|c| c == name))
        {
            rs[..fam.params].fill(Role::Proof);
        }
        rs.truncate(
            self.arity(name)
                - self
                    .checked
                    .row_parameter_slots
                    .get(name)
                    .map_or(0, |slots| slots.len()),
        );
        Ok(rs)
    }
    pub(super) fn inserted(
        &self,
        occurrence: crate::surface::TermId,
        written: usize,
        callee: Option<&Name>,
    ) -> Result<Option<Vec<SurfaceTerm>>, Message> {
        self.applications.inserted(occurrence, written, callee)
    }

    pub(super) fn lift(&mut self, name: &Name) -> Result<String, Message> {
        let roles = self.roles(name)?;
        let slots: Vec<_> = roles.iter().map(|_| self.fresh("Arg")).collect();
        let values = slots
            .iter()
            .zip(roles)
            .filter(|(_, role)| *role == Role::Value)
            .map(|(name, _)| name.clone())
            .collect::<Vec<_>>();
        let body = self.call(name, &values)?;
        Ok(self.closure(&slots, &body))
    }

    pub(super) fn global(
        &mut self,
        name: &Name,
        args: &[SurfaceTerm],
        locals: &Scope,
        source: &SurfaceTerm,
        applied: bool,
    ) -> Result<String, Message> {
        if tauto_surface::bindings::is_library(name, "the") {
            return self.expr(args.last().ok_or("empty ascription")?, locals);
        }
        // An operator the kernel read at a fixed width (`a + b` at `SInt(64)`
        // is `SInt::add_or_overflow64(a, b)`) is that function, and `-5`
        // there is that width's numeral.
        if let Some(callee) = self.width_reading(source.id(), Some(name)) {
            let operands = crate::extract::explicit_args(args);
            if let [a] = operands
                && let TermKind::Nat(v) = &*a.kind
                && crate::extract::width_literal(self.std.of(&callee))
            {
                return self.width_numeral(&callee, &format!("(-{v})"));
            }
            if let Some((_, swap, negate)) =
                tauto_kernel::check::machine_operator(name, operands.len())
            {
                let mut operands = operands.to_vec();
                if swap {
                    operands.reverse();
                }
                let call = self.global(&callee, &operands, locals, source, true)?;
                return Ok(if negate {
                    format!("{BOOL}(!TautoErasedGetBool#r0({call}))")
                } else {
                    call
                });
            }
        }
        // `-3` read as an `Int` is `IntNegSucc(2)`, and `-0` is `IntOfNat(0)`.
        if tauto_surface::bindings::is_library(name, "-")
            && let [a] = crate::extract::explicit_args(args)
            && let TermKind::Nat(v) = &*a.kind
            && let Some(ctor) = self.int_reading(source.id())
        {
            let n = if self.std.of(&ctor) == Some("Int::IntNegSucc") {
                predecessor(v)
            } else {
                v.clone()
            };
            return self.call(&ctor, &[format!("{NAT}({n})")]);
        }
        if self.checked.families.contains_key(name)
            || name.sort_symbol().is_some()
            || tauto_surface::bindings::is_library(name, "=")
            || self.std.of(name) == Some("Quot")
        {
            return Ok(ERASED.into());
        }
        if (self.checked.signatures.get(name).is_none()
            || (self.templates.has_def(name) && !self.functions.contains_key(name)))
            && let Some(lowered) = self.level_call(name, args, locals, source, applied)?
        {
            return Ok(lowered);
        }
        let args = crate::extract::explicit_args(args);
        let builtin = self.std.of(name).unwrap_or("");
        // The operators by the spelling the surface gives them: a name the
        // std table does not map (`&&`, `||`, ...) is still an operator.
        let builtin = [
            "+", "-", "*", "/", "%", "==", "!=", "<", "<=", ">", ">=", "&&", "||", "!",
        ]
        .into_iter()
        .find(|op| *op == builtin || tauto_surface::bindings::is_library(name, op))
        .unwrap_or(builtin);
        if matches!(builtin, "&&" | "||") {
            let values = args
                .iter()
                .map(|a| {
                    self.expr(a, locals)
                        .map(|s| format!("TautoErasedGetBool#r0({s})"))
                })
                .collect::<Result<Vec<_>, _>>()?;
            let [a, b] = values.as_slice() else {
                return Err("dependent extraction: binary operation arity".into());
            };
            return Ok(format!("{BOOL}({a} {builtin} {b})"));
        }
        if builtin == "!" {
            let [a] = args else {
                return Err("dependent extraction: unary operation arity".into());
            };
            let a = self.expr(a, locals)?;
            return Ok(format!("{BOOL}(!TautoErasedGetBool#r0({a}))"));
        }
        if matches!(
            builtin,
            "+" | "-" | "*" | "/" | "%" | "==" | "!=" | "<" | "<=" | ">" | ">="
        ) {
            let values = args
                .iter()
                .map(|a| {
                    self.expr(a, locals)
                        .map(|s| format!("TautoErasedGetNat#r0({s})"))
                })
                .collect::<Result<Vec<_>, _>>()?;
            let [a, b] = values.as_slice() else {
                return Err("dependent extraction: binary operation arity".into());
            };
            let op = match builtin {
                "-" => format!("extract_nat_sub({a}, {b})"),
                "/" => format!("extract_nat_div({a}, {b})"),
                "%" => format!("extract_nat_mod({a}, {b})"),
                _ => format!("({a} {builtin} {b})"),
            };
            return Ok(format!(
                "{}({op})",
                if matches!(builtin, "+" | "-" | "*" | "/" | "%") {
                    NAT
                } else {
                    BOOL
                }
            ));
        }
        let sig = self
            .checked
            .source_call_signature(name)
            .ok_or_else(|| format!("dependent extraction: unknown global {name}"))?;
        // A call the kernel wrote out (a class expansion) passes the lent types
        // and `Lent` records the reading of `&` added: they are not extracted.
        let stripped: Vec<SurfaceTerm>;
        let args: &[SurfaceTerm] = match self.checked.lent_positions.get(name) {
            Some(positions) if args.len() == self.arity(name) + positions.len() => {
                stripped = args
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| !positions.contains(i))
                    .map(|(_, a)| a.clone())
                    .collect();
                &stripped
            }
            _ => args,
        };
        if sig.result != Role::Value {
            return Ok(ERASED.into());
        }
        let row_slots = self.checked.row_parameter_slots.get(name).cloned();
        let arity = self.arity(name) - row_slots.as_ref().map_or(0, |slots| slots.len());
        let constructor = self
            .checked
            .families
            .values()
            .any(|family| family.ctors.iter().any(|ctor| ctor == name));
        let inserted = if sig.implicit == 0 {
            Some(Vec::new())
        } else {
            self.inserted(source.id(), args.len(), Some(name))?
        };
        if !applied
            && inserted.as_ref().is_none_or(Vec::is_empty)
            && arity > 0
            && (!constructor || sig.params[..arity].contains(&Role::Value))
        {
            return self.lift(name);
        }
        let roles = self.roles(name)?;
        let prefix = match inserted {
            Some(prefix) => prefix,
            None if args.len() == arity => Vec::new(),
            None if args.len() + sig.implicit == arity
                && roles[..sig.implicit]
                    .iter()
                    .all(|role| *role != Role::Value) =>
            {
                vec![
                    SurfaceTerm::var(&crate::bindings::library_name("Type"), source.span);
                    sig.implicit
                ]
            }
            None => {
                return Err(msg!(
                    "tauto-extract-dependent-missing-implicit-metadata",
                    name = name.to_string()
                ));
            }
        };
        let supplied: Vec<_> = prefix.iter().chain(args).collect();
        if supplied.len() == arity {
            let values = supplied
                .iter()
                .zip(&roles)
                .filter(|(_, role)| **role == Role::Value)
                .map(|(arg, _)| self.expr(arg, locals))
                .collect::<Result<Vec<_>, _>>()?;
            self.call(name, &values)
        } else {
            let f = self.lift(name)?;
            let values = supplied
                .iter()
                .enumerate()
                .map(|(index, arg)| {
                    if roles.get(index).is_some_and(|r| *r != Role::Value) {
                        Ok(ERASED.to_string())
                    } else {
                        self.expr(arg, locals)
                    }
                })
                .collect::<Result<Vec<_>, _>>()?;
            Ok(format!("TautoErasedApply#r0({f}, [{}])", values.join(", ")))
        }
    }

    /// The function of a fixed-width family (`SInt::add_or_overflow64`,
    /// `UInt::mk8`) that the kernel read the operator or the numeral at
    /// `occurrence` as. The kernel reads them by the types of the operands
    /// and by the type expected, which the values here do not carry, so its
    /// reading is taken from the application it recorded there. `written` is
    /// the name the source has at the head, which is not a reading.
    pub(super) fn width_reading(
        &self,
        occurrence: crate::surface::TermId,
        written: Option<&Name>,
    ) -> Option<Name> {
        self.checked
            .sites_at(occurrence)
            .map(|site| &site.callee)
            .find(|callee| {
                Some(*callee) != written
                    && self
                        .std
                        .of(callee)
                        .is_some_and(crate::extract::width_function)
            })
            .cloned()
    }

    /// The constructor of the standard library's `Int` that the kernel read
    /// the numeral at `occurrence` as: `IntOfNat` for `3`, `IntNegSucc` for
    /// `-3`.
    pub(super) fn int_reading(&self, occurrence: crate::surface::TermId) -> Option<Name> {
        self.checked
            .sites_at(occurrence)
            .map(|site| &site.callee)
            .find(|callee| {
                matches!(
                    self.std.of(callee),
                    Some("Int::IntOfNat" | "Int::IntNegSucc")
                )
            })
            .cloned()
    }

    /// The numeral `digits` at the width whose numerals are read as `mk`
    /// (`SInt::mk64`): the word itself, written as a numeral of Nib at the
    /// width's type. The kernel checked that it fits.
    pub(super) fn width_numeral(&mut self, mk: &Name, digits: &str) -> Result<String, Message> {
        let info = self
            .checked
            .boundary_types
            .get(mk)
            .and_then(|types| types.last().cloned().flatten())
            .ok_or_else(|| format!("dependent extraction: the type of a numeral read as {mk}"))?;
        let (_, pack, _) = self
            .boundary(&info)?
            .ok_or_else(|| format!("dependent extraction: the word a numeral read as {mk} is"))?;
        Ok(pack.replace("$v", digits))
    }

    pub(super) fn call(&mut self, name: &Name, values: &[String]) -> Result<String, Message> {
        let builtin = self.std.of(name);
        match (builtin, values) {
            (Some("Quot::mk"), [value]) => return Ok(value.clone()),
            (Some("Quot::lift"), [function, value]) => {
                return Ok(format!("TautoErasedApply#r0({function}, [{value}])"));
            }
            (Some("Zero"), []) => return Ok(format!("{NAT}(0)")),
            (Some("Succ"), [n]) => return Ok(format!("{NAT}(TautoErasedGetNat#r0({n}) + 1)")),
            (Some("true" | "True"), []) => return Ok(format!("{BOOL}(true)")),
            (Some("false" | "False"), []) => return Ok(format!("{BOOL}(false)")),
            (Some("Text::Mk"), [bytes]) => {
                let (_, unpack) = self.text_bytes_bridge()?;
                return Ok(format!(
                    "TautoErasedText#r0(extract_text_of_bytes({}))",
                    unpack.replace("$v", bytes)
                ));
            }
            (Some("SInt::Mk"), [value]) => {
                let (_, _, unpack) = self.integer_bridge()?;
                return Ok(format!(
                    "TautoErasedI64#r0(extract_i64_of_fitting({}))",
                    unpack.replace("$v", value)
                ));
            }
            _ => {}
        }
        if self
            .checked
            .families
            .values()
            .any(|f| f.ctors.iter().any(|c| c == name))
        {
            let c = self.ctor(name)?;
            return Ok(if values.is_empty() {
                c
            } else {
                format!("{c}({})", values.join(", "))
            });
        }
        let f = self.function(name)?;
        Ok(format!("{f}({})", values.join(", ")))
    }
    pub(super) fn closure(&mut self, xs: &[String], body: &str) -> String {
        let args = self.fresh("Args");
        let pattern = xs.iter().rev().fold("Nil".to_string(), |tail, x| {
            format!("Cons({}, {tail})", raw(x))
        });
        format!(
            "{FUN}({}, ({args}: List({VALUE})) => match {args} {{ {pattern} => {body}\n _ => extract_unreachable() }})",
            xs.len()
        )
    }
}

impl Eraser<'_> {
    /// A named body keeps nested continuations shallow for downstream analyses.
    /// Only free lexical values are captured; erased locals carry no environment.
    pub(super) fn closure_in(
        &mut self,
        parameters: &[Name],
        body: &str,
        scope: &Scope,
    ) -> Result<String, Message> {
        if !self.computations {
            return Ok(self.closure(
                &parameters
                    .iter()
                    .map(|name| self.symbol(name))
                    .collect::<Vec<_>>(),
                body,
            ));
        }
        fn pattern(p: &Pattern, bound: &mut HashSet<Name>) {
            match p {
                Pattern::Bind { name: n, .. } => {
                    bound.insert(n.clone());
                }
                Pattern::Ctor { args, .. } => {
                    for p in args {
                        pattern(p, bound);
                    }
                }
                _ => {}
            }
        }
        fn free(
            t: &SurfaceTerm,
            bound: &HashSet<Name>,
            out: &mut std::collections::BTreeSet<Name>,
        ) {
            match &*t.kind {
                TermKind::Var(n) => {
                    if !bound.contains(n) {
                        out.insert(n.clone());
                    }
                }
                TermKind::Lam { params, body, .. } => {
                    let mut bound = bound.clone();
                    bound.extend(params.iter().cloned());
                    free(body, &bound, out);
                }
                TermKind::Block(stmts) => {
                    let mut bound = bound.clone();
                    for s in stmts {
                        match s {
                            Stmt::Let { name, value, .. } | Stmt::Var { name, value, .. } => {
                                free(value, &bound, out);
                                bound.insert(name.clone());
                            }
                            Stmt::Assign {
                                name,
                                place,
                                value,
                                ..
                            } => {
                                free(value, &bound, out);
                                if place.is_none() && !bound.contains(name) {
                                    out.insert(name.clone());
                                }
                            }
                            Stmt::Expr(t) => free(t, &bound, out),
                            _ => {}
                        }
                    }
                }
                TermKind::Match {
                    scrutinee, arms, ..
                } => {
                    free(scrutinee, bound, out);
                    for arm in arms {
                        let mut inner = bound.clone();
                        pattern(&arm.pattern, &mut inner);
                        if let Some(guard) = &arm.guard {
                            free(guard, &inner, out);
                        }
                        free(&arm.body, &inner, out);
                    }
                }
                _ => crate::surface::walk::children(&mut t.clone(), &mut |child| {
                    free(child, bound, out)
                }),
            }
        }
        let (readable, renamed) = legal_names(body);
        let mut parsed = tauto_parse::parse_expr_at(&readable, 0)?;
        self.references.term(&mut parsed);
        let original: HashMap<_, _> = renamed.into_iter().map(|(from, to)| (to, from)).collect();
        crate::surface::references::term(&mut parsed, &mut |name| {
            if let Name::Spelled(token) = name {
                if let Some(label) = original.get(token) {
                    *token = label.clone();
                }
            }
        });
        let mut names = std::collections::BTreeSet::new();
        let bound = parameters.iter().cloned().collect();
        free(&parsed, &bound, &mut names);
        let mut captured: Vec<_> = names
            .into_iter()
            .filter_map(|name| match scope.bindings.get(&name) {
                Some(Binding::Value) => Some((name, VALUE.to_string())),
                Some(Binding::Borrow { mutable: true }) => {
                    Some((name, format!("&mut {VALUE}")))
                }
                Some(Binding::Borrow { mutable: false }) => {
                    Some((name, format!("&{VALUE}")))
                }
                Some(Binding::Mutable { ty, .. }) => Some((name, format!("Ref({ty})"))),
                _ => None,
            })
            .collect();
        captured.sort_by(|(a, _), (b, _)| a.as_str().cmp(b.as_str()).then(a.cmp(b)));
        let function = self.fresh("Continuation");
        let args: Vec<_> = captured
            .iter()
            .map(|(name, _)| self.symbol(name))
            .chain(parameters.iter().map(|name| self.symbol(name)))
            .collect();
        let params: Vec<_> = captured
            .iter()
            .map(|(name, ty)| format!("{}: {ty}", self.symbol(name)))
            .chain(
                parameters
                    .iter()
                    .map(|name| format!("{}: {VALUE}", self.symbol(name))),
            )
            .collect();
        self.definitions.push(format!(
            "fn {function}({}): {VALUE} {{ {body} }}",
            params.join(", ")
        ));
        self.total.insert(function.clone().into());
        self.forbidden.insert(function.clone());
        Ok(self.closure(
            &parameters
                .iter()
                .map(|name| self.symbol(name))
                .collect::<Vec<_>>(),
            &format!("{function}({})", args.join(", ")),
        ))
    }
}

/// The numeral before the positive numeral `digits`.
fn predecessor(digits: &str) -> String {
    let mut out: Vec<u8> = digits.bytes().collect();
    for d in out.iter_mut().rev() {
        if *d == b'0' {
            *d = b'9';
        } else {
            *d -= 1;
            break;
        }
    }
    let text = String::from_utf8(out).expect("decimal digits");
    let trimmed = text.trim_start_matches('0');
    if trimmed.is_empty() { "0".into() } else { trimmed.into() }
}
