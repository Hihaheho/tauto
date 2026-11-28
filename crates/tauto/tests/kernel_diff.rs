//! Differential test: the Rust kernel against the model of it.
//!
//! The model is the checker written in tauto itself (`meta/kernel.taut`),
//! whose soundness is proved in `meta/kernel_safe.taut` and whose
//! metatheory is also in `lean/Proto/Kernel/`. Here we generate closed
//! `(term, type)` pairs, most of them well typed and some mutated, and ask both
//! sides whether `term : type`.
//!
//! Acceptance must agree in both directions for the generated fragment.

use std::fmt::Write as _;
use std::path::Path;

use tauto::check::{Verdict, check_file};

#[derive(Clone, PartialEq, Debug)]
enum Tm {
    Var(usize),
    Sort(usize),
    Pi(Box<Tm>, Box<Tm>),
    Lam(Box<Tm>),
    App(Box<Tm>, Box<Tm>),
    Nat,
    Zero,
    Succ(Box<Tm>),
    Rec(Box<Tm>, Box<Tm>, Box<Tm>, Box<Tm>),
    /// A numeral (`Lit` of `core.rs`).
    Lit(u32),
    /// `a + b`, `a * b` or `a - b` on `Nat`, the primitive operators of
    /// `core.rs` that compute on two numerals at once.
    Op(char, Box<Tm>, Box<Tm>),
}
use Tm::*;

fn b(t: Tm) -> Box<Tm> {
    Box::new(t)
}

/// Shift the free variables `>= cut` up by `by`.
fn shift(t: &Tm, cut: usize, by: usize) -> Tm {
    match t {
        Var(i) => Var(if *i >= cut { i + by } else { *i }),
        Sort(n) => Sort(*n),
        Pi(a, c) => Pi(b(shift(a, cut, by)), b(shift(c, cut + 1, by))),
        Lam(x) => Lam(b(shift(x, cut + 1, by))),
        App(f, a) => App(b(shift(f, cut, by)), b(shift(a, cut, by))),
        Nat => Nat,
        Zero => Zero,
        Succ(n) => Succ(b(shift(n, cut, by))),
        Rec(p, z, s, n) => Rec(
            b(shift(p, cut, by)),
            b(shift(z, cut, by)),
            b(shift(s, cut, by)),
            b(shift(n, cut, by)),
        ),
        Lit(k) => Lit(*k),
        Op(o, x, y) => Op(*o, b(shift(x, cut, by)), b(shift(y, cut, by))),
    }
}

/// Numerals and operators in the model's own terms, as
/// `lean/Proto/Kernel/Literals.lean` defines them: `Lit(k)` is `Succ^k(Zero)`
/// and each operator is `natRec` with the motive `λ_. Nat`, by recursion on the
/// second operand.
fn expand(t: &Tm) -> Tm {
    let nat_k = || b(Lam(b(Nat)));
    let add = |x: Tm, y: Tm| Rec(nat_k(), b(x), b(Lam(b(Lam(b(Succ(b(Var(0)))))))), b(y));
    let pred = |n: Tm| Rec(nat_k(), b(Zero), b(Lam(b(Lam(b(Var(1)))))), b(n));
    match t {
        Var(_) | Sort(_) | Nat | Zero => t.clone(),
        Pi(a, c) => Pi(b(expand(a)), b(expand(c))),
        Lam(x) => Lam(b(expand(x))),
        App(f, a) => App(b(expand(f)), b(expand(a))),
        Succ(n) => Succ(b(expand(n))),
        Rec(p, z, s, n) => Rec(b(expand(p)), b(expand(z)), b(expand(s)), b(expand(n))),
        Lit(k) => (0..*k).fold(Zero, |n, _| Succ(b(n))),
        Op(o, x, y) => {
            let (x, y) = (expand(x), expand(y));
            match o {
                '+' => add(x, y),
                '-' => Rec(nat_k(), b(x), b(Lam(b(Lam(b(pred(Var(0))))))), b(y)),
                _ => Rec(
                    nat_k(),
                    b(Zero),
                    b(Lam(b(Lam(b(add(Var(0), shift(&x, 0, 2))))))),
                    b(y),
                ),
            }
        }
    }
}

/// The model's syntax, as the tauto source of a `KTm` value.
fn model(t: &Tm) -> String {
    match t {
        Var(i) => format!("Kvar({i})"),
        Sort(n) => format!("Ksort({n})"),
        Pi(a, c) => format!("Kpi({}, {})", model(a), model(c)),
        Lam(x) => format!("Klam({})", model(x)),
        App(f, a) => format!("Kapp({}, {})", model(f), model(a)),
        Nat => "Knat".into(),
        Zero => "Kzero".into(),
        Succ(n) => format!("Ksucc({})", model(n)),
        Rec(p, z, s, n) => format!(
            "KnatRec({}, {}, {}, {})",
            model(p),
            model(z),
            model(s),
            model(n)
        ),
        Lit(_) | Op(..) => model(&expand(t)),
    }
}

fn uses(t: &Tm, i: usize) -> bool {
    match t {
        Var(j) => *j == i,
        Sort(_) | Nat | Zero => false,
        Pi(a, c) => uses(a, i) || uses(c, i + 1),
        Lam(x) => uses(x, i + 1),
        App(f, a) => uses(f, i) || uses(a, i),
        Succ(n) => uses(n, i),
        Rec(p, z, s, n) => uses(p, i) || uses(z, i) || uses(s, i) || uses(n, i),
        Lit(_) => false,
        Op(_, x, y) => uses(x, i) || uses(y, i),
    }
}

/// The surface syntax of the Rust kernel; `depth` binders are in scope, named
/// `x0, x1, …` from the outside in. `None` for forms this test printer omits,
/// including applications of non-function constructors.
fn surface(t: &Tm, depth: usize) -> Option<String> {
    Some(match t {
        Var(i) if *i < depth => format!("x{}", depth - 1 - i),
        Var(i) => format!("free{i}"),
        Sort(0) => "Prop".into(),
        Sort(1) => "Type".into(),
        Sort(n) => format!("Type{}", n - 1),
        Pi(..) => ty(t, depth)?,
        Lam(x) => format!("(x{depth} => {})", surface(x, depth + 1)?),
        App(f, a) => {
            if !matches!(**f, Var(_) | App(..) | Lam(_)) {
                return None;
            }
            format!("{}({})", surface(f, depth)?, surface(a, depth)?)
        }
        Nat => "Nat".into(),
        Zero => "Zero".into(),
        Succ(n) => format!("Succ({})", surface(n, depth)?),
        Rec(p, z, s, n) => format!(
            "Nat::rec({}, {}, {}, {})",
            surface(p, depth)?,
            surface(z, depth)?,
            surface(s, depth)?,
            surface(n, depth)?
        ),
        Lit(k) => k.to_string(),
        Op(o, x, y) => format!("({} {o} {})", surface(x, depth)?, surface(y, depth)?),
    })
}

/// The generated fragment of type expressions.
fn ty(t: &Tm, depth: usize) -> Option<String> {
    Some(match t {
        Var(_) | Sort(_) | Nat => surface(t, depth)?,
        // A beta-redex exposing the expected type.
        App(f, a) if matches!(&**f, Lam(body) if **body == Var(0)) => {
            format!("{}({})", surface(f, depth)?, ty(a, depth)?)
        }
        Pi(a, c) if uses(c, 0) => format!("(∀ x{depth}: {}. {})", ty(a, depth)?, ty(c, depth + 1)?),
        Pi(a, c) => format!("(({}) -> {})", ty(a, depth)?, ty(c, depth + 1)?),
        _ => return None,
    })
}

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

type Ctx = Vec<Tm>;

/// The type of variable `i` in `ctx` (innermost first), valid in `ctx`.
fn var_type(ctx: &Ctx, i: usize) -> Tm {
    shift(&ctx[ctx.len() - 1 - i], 0, i + 1)
}

fn gen_type(r: &mut Rng, ctx: &Ctx, d: usize) -> Tm {
    match r.below(if d == 0 { 3 } else { 6 }) {
        0 | 1 => Nat,
        2 => Sort(r.below(3)),
        3 => {
            let a = gen_type(r, ctx, d - 1);
            let mut inner = ctx.clone();
            inner.push(a.clone());
            Pi(b(a), b(gen_type(r, &inner, d - 1)))
        }
        4 => {
            let vars: Vec<usize> = (0..ctx.len())
                .filter(|&i| matches!(var_type(ctx, i), Sort(_)))
                .collect();
            if vars.is_empty() {
                Nat
            } else {
                Var(vars[r.below(vars.len())])
            }
        }
        _ => Pi(b(Nat), b(Nat)),
    }
}

fn gen_term(r: &mut Rng, ctx: &Ctx, goal: &Tm, d: usize) -> Tm {
    let direct: Vec<usize> = (0..ctx.len())
        .filter(|&i| &var_type(ctx, i) == goal)
        .collect();
    if !direct.is_empty() && r.below(3) == 0 {
        return Var(direct[r.below(direct.len())]);
    }
    match goal {
        Pi(a, c) => {
            let mut inner = ctx.clone();
            inner.push((**a).clone());
            Lam(b(gen_term(r, &inner, c, d.saturating_sub(1))))
        }
        Nat => {
            if d == 0 {
                return if direct.is_empty() {
                    Zero
                } else {
                    Var(direct[0])
                };
            }
            match r.below(7) {
                0 => Zero,
                1 | 2 => Succ(b(gen_term(r, ctx, &Nat, d - 1))),
                3 => {
                    let mut inner = ctx.clone();
                    inner.push(Nat);
                    App(
                        b(Lam(b(gen_term(r, &inner, &Nat, d - 1)))),
                        b(gen_term(r, ctx, &Nat, d - 1)),
                    )
                }
                4 => {
                    // natRec with a constant Nat motive: large elimination.
                    let mut inner = ctx.clone();
                    inner.push(Nat);
                    inner.push(Nat);
                    Rec(
                        b(Lam(b(Nat))),
                        b(gen_term(r, ctx, &Nat, d - 1)),
                        b(Lam(b(Lam(b(gen_term(r, &inner, &Nat, d - 1)))))),
                        b(gen_term(r, ctx, &Nat, d - 1)),
                    )
                }
                5 => match r.below(3) {
                    0 => Lit(r.below(6) as u32),
                    _ => {
                        // Numerals mostly, so that the shortcut is taken; any
                        // `Nat` term sometimes, so that the equations are.
                        let operand = |r: &mut Rng| {
                            if r.below(3) == 0 {
                                gen_term(r, ctx, &Nat, d - 1)
                            } else {
                                Lit(r.below(5) as u32)
                            }
                        };
                        let o = ['+', '*', '-'][r.below(3)];
                        let x = operand(r);
                        Op(o, b(x), b(operand(r)))
                    }
                },
                _ => Zero,
            }
        }
        Sort(s) => {
            if d == 0 {
                return Nat;
            }
            match r.below(4) {
                0 if *s >= 1 => Nat,
                1 if *s >= 1 => Sort(r.below(*s)),
                2 => {
                    let a = gen_term(r, ctx, goal, d - 1);
                    let mut inner = ctx.clone();
                    inner.push(a.clone());
                    Pi(b(a), b(gen_term(r, &inner, goal, d - 1)))
                }
                _ => {
                    if *s >= 1 {
                        Nat
                    } else {
                        // `∀ X : Prop, X → X`
                        Pi(b(Sort(0)), b(Pi(b(Var(0)), b(Var(1)))))
                    }
                }
            }
        }
        _ => {
            if !direct.is_empty() {
                Var(direct[0])
            } else {
                Zero
            }
        }
    }
}

fn mutate(r: &mut Rng, t: &Tm) -> Tm {
    let small = |r: &mut Rng| match r.below(7) {
        6 => Lit(r.below(4) as u32),
        0 => Var(r.below(3)),
        1 => Zero,
        2 => Nat,
        3 => Sort(r.below(3)),
        4 => Lam(b(Var(0))),
        _ => Succ(b(Zero)),
    };
    if r.below(4) == 0 {
        return small(r);
    }
    match t {
        Pi(a, c) => {
            if r.below(2) == 0 {
                Pi(b(mutate(r, a)), c.clone())
            } else {
                Pi(a.clone(), b(mutate(r, c)))
            }
        }
        Lam(x) => Lam(b(mutate(r, x))),
        App(f, a) => {
            if r.below(2) == 0 {
                App(b(mutate(r, f)), a.clone())
            } else {
                App(f.clone(), b(mutate(r, a)))
            }
        }
        Succ(n) => Succ(b(mutate(r, n))),
        Op(o, x, y) => match r.below(3) {
            0 => Op(*o, b(mutate(r, x)), y.clone()),
            1 => Op(*o, x.clone(), b(mutate(r, y))),
            _ => Op(['+', '*', '-'][r.below(3)], x.clone(), y.clone()),
        },
        Rec(p, z, s, n) => match r.below(4) {
            0 => Rec(b(mutate(r, p)), z.clone(), s.clone(), n.clone()),
            1 => Rec(p.clone(), b(mutate(r, z)), s.clone(), n.clone()),
            2 => Rec(p.clone(), z.clone(), b(mutate(r, s)), n.clone()),
            _ => Rec(p.clone(), z.clone(), s.clone(), b(mutate(r, n))),
        },
        other => {
            if r.below(2) == 0 {
                small(r)
            } else {
                other.clone()
            }
        }
    }
}

fn accepted(entries: &[tauto::check::FileEntry], name: &str) -> bool {
    let entry = entries
        .iter()
        .find(|e| e.entry.name.as_str() == name)
        .unwrap_or_else(|| panic!("checker produced no verdict for {name}"));
    match &entry.entry.verdict {
        Verdict::Checked { .. } => true,
        Verdict::Failed(error)
            if !error.message.id.starts_with("kernel-file-time-limit")
                && !error.message.id.starts_with("kernel-out-of-steps")
                && error.message.id != "kernel-universe-budget" =>
        {
            false
        }
        other => panic!("no typing verdict for {name}: {other:?}"),
    }
}

#[test]
fn rust_kernel_agrees_with_the_model() {
    tauto_messages::install();
    let cases: usize = std::env::var("KERNEL_DIFF_CASES")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(40);
    let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
    let mut pairs = Vec::new();
    while pairs.len() < cases {
        let goal = gen_type(&mut rng, &vec![], 3);
        let mut term = gen_term(&mut rng, &vec![], &goal, 4);
        let mut goal = goal;
        match rng.below(10) {
            0..=2 => term = mutate(&mut rng, &term),
            3 => goal = mutate(&mut rng, &goal),
            _ => {}
        }
        if surface(&term, 0).is_some() && ty(&goal, 0).is_some() {
            pairs.push((term, goal));
        }
    }

    // In the context f : Nat → Nat, zero, successor and application of f
    // all yield Nat. Exercise both ways to expose the expected Pi and
    // the mismatched codomain from the formal fragment.
    let random_pairs = pairs.len();
    let mut bodies = vec![Zero];
    let mut expected = Vec::new();
    for _ in 0..=3 {
        let mut next = Vec::new();
        for body in bodies {
            let fun = Lam(b(body.clone()));
            let function_goal = |result| Pi(b(Pi(b(Nat), b(Nat))), b(result));
            for (goal, ok) in [
                (function_goal(Nat), true),
                (App(b(Lam(b(Var(0)))), b(function_goal(Nat))), true),
                (function_goal(Sort(1)), false),
            ] {
                pairs.push((fun.clone(), goal));
                expected.push(ok);
            }
            next.push(Succ(b(body.clone())));
            next.push(App(b(Var(0)), b(body)));
        }
        bodies = next;
    }

    let id = Lam(b(Var(0)));
    for (term, goal, ok) in [
        (App(b(id.clone()), b(Sort(0))), Sort(1), true),
        (App(b(id.clone()), b(id)), Pi(b(Nat), b(Nat)), false),
        (Pi(b(Sort(0)), b(Pi(b(Var(0)), b(Var(1))))), Sort(0), true),
    ] {
        pairs.push((term, goal));
        expected.push(ok);
    }

    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../meta");
    let dir = std::env::temp_dir().join(format!("tauto-kernel-diff-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();

    let model_file = dir.join("model.taut");
    let rust_file = dir.join("rust.taut");
    // The checker has a time limit per source file. Keep each batch bounded
    // when KERNEL_DIFF_CASES is raised.
    const BATCH_SIZE: usize = 100;
    for (batch, group) in pairs.chunks(BATCH_SIZE).enumerate() {
        let mut rust_src = String::new();
        for (i, (t, a)) in group.iter().enumerate() {
            writeln!(
                rust_src,
                "theorem r{i}(): {} {{ {} }}",
                ty(a, 0).unwrap(),
                surface(t, 0).unwrap()
            )
            .unwrap();
        }
        std::fs::write(&rust_file, rust_src).unwrap();
        let rust_entries = check_file(&rust_file).unwrap();
        let mut model_src = format!("import \"{}\"\n", root.join("kernel.taut").display());
        for (i, (t, a)) in group.iter().enumerate() {
            let verdict = accepted(&rust_entries, &format!("r{i}"));
            let index = batch * BATCH_SIZE + i;
            if index >= random_pairs {
                assert_eq!(
                    verdict,
                    expected[index - random_pairs],
                    "fragment verdict for {t:?} : {a:?}"
                );
            }
            // Prove the model computed the same answer even for rejected
            // terms. A failure to check the proof cannot count as rejection.
            let n = u8::from(verdict);
            writeln!(
                model_src,
                "theorem m{i}(): check_ok({}, {}) = {n} {{ Refl(<A: Nat, a: {n}>) }}",
                model(t),
                model(a)
            )
            .unwrap();
        }
        std::fs::write(&model_file, model_src).unwrap();
        let model_entries = check_file(&model_file).unwrap();
        for (i, (t, a)) in group.iter().enumerate() {
            assert!(
                accepted(&model_entries, &format!("m{i}")),
                "model verdict did not verify the Rust answer for {t:?} : {a:?}"
            );
        }
    }
    std::fs::remove_file(model_file).unwrap();
    std::fs::remove_file(rust_file).unwrap();
    std::fs::remove_dir(dir).unwrap();
}
