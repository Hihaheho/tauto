import Proto.Kernel.Consistency
import Proto.Kernel.WhNorm

namespace Proto.Kernel

open Tm

/-- Synthesis for Π A : sort u, Π x : A, A in any context. -/
theorem Bi.polyIdFormation (Γ : Ctx) (u : Nat) :
    Bi .inf Γ (Tm.pi (Tm.sort u) (Tm.pi (Tm.var 0) (Tm.var 1)))
      (Tm.sort (imax (u + 1) (imax u u))) := by
  have sortWh (s : Nat) : WhnfOf (Tm.sort s) (Tm.sort s) := ⟨.refl _, fun _ h => by cases h⟩
  exact .pi (.sort) (sortWh _) (.pi (.var (.zero (A := Tm.sort u))) (sortWh _)
    (.var (.succ (.zero (A := Tm.sort u)))) (sortWh _)) (sortWh _)

/-- Application synthesis calls synthesis on its function, including at a beta-redex. -/
theorem Bi.noInferLambdaApp {Γ b a T} : ¬ Bi .inf Γ (Tm.app (Tm.lam b) a) T := by
  intro h
  cases h with
  | app hf _ _ => cases hf

/-- The redex branch of the meta checker yields a declarative dependent
application and a reduct of the same type. In either mode the bidirectional
relation rejects the syntactic redex, for every expected type. -/
theorem Bi.lambdaAppBoundary {Γ b a A B s} (wf : WF Γ)
    (hA : Typing Γ A (.sort s)) (hb : Typing (A :: Γ) b B) (ha : Typing Γ a A) :
    Typing Γ (.app (.lam b) a) (inst B a) ∧ Typing Γ (inst b a) (inst B a) ∧
      ∀ m T, ¬ Bi m Γ (.app (.lam b) a) T := by
  have typed := Typing.app (Typing.lam hA hb) ha
  refine ⟨typed, subject_reduction typed wf (.beta b a), ?_⟩
  intro m T h
  cases m with
  | inf => exact Bi.noInferLambdaApp h
  | chk => cases h with | sub hi _ => exact Bi.noInferLambdaApp hi

/-- A constant function's application has the body's type exactly when
the body has that type and the discarded argument has some type. -/
theorem discardedArgumentIff {Γ t a T} (wf : WF Γ) :
    Typing Γ (.app (.lam (lift t)) a) T ↔ Typing Γ t T ∧ ∃ A, Typing Γ a A := by
  constructor
  · intro redex
    obtain ⟨A, _, _, ha, _⟩ := typing_gen redex
    exact ⟨by simpa only [subst_single_lift] using subject_reduction redex wf (.beta (lift t) a),
      A, ha⟩
  · rintro ⟨body, A, ha⟩
    obtain ⟨_, domain⟩ := valid ha wf
    simpa only [subst_single_lift] using Typing.app (Typing.lam domain (body.weaken (B := A))) ha

namespace NatBody

/-- Bodies of functions taking f : Nat → Nat, as in meta/kernel_bidir.taut. -/
inductive Expr where
  | zero
  | succ (body : Expr)
  | apply (body : Expr)

def Expr.term : Expr → Tm
  | .zero => .zero
  | .succ b => .succ b.term
  | .apply b => .app (.var 0) b.term

abbrev fnTy := pi nat nat
abbrev closureTy := pi fnTy nat

private theorem nat_wh : WhnfOf nat nat := ⟨.refl _, fun _ h => by cases h⟩

private theorem pi_wh (A B : Tm) : WhnfOf (pi A B) (pi A B) :=
  ⟨.refl _, fun _ h => by cases h⟩

private theorem pi_head {A B t : Tm} (w : WhnfOf (pi A B) t) : t = pi A B := by
  have stays {s u : Tm} (r : Star HRed s u) (hs : Whnf s) : u = s := by
    induction r with
    | refl => rfl
    | tail _ h ih => exact (hs _ (ih ▸ h)).elim
  exact stays w.1 (pi_wh A B).2

theorem infer (b : Expr) : Bi .inf [fnTy] b.term nat := by
  induction b with
  | zero => exact .zero
  | succ _ ih => exact .succ (.sub ih (.conv (.nat nat_wh nat_wh)))
  | apply _ ih =>
    exact .app (.var (.zero (A := fnTy))) (pi_wh nat nat)
      (.sub ih (.conv (.nat nat_wh nat_wh)))

theorem infer_unique (b : Expr) {T : Tm} (h : Bi .inf [fnTy] b.term T) : T = nat := by
  cases b with
  | zero => cases h; rfl
  | succ => cases h; rfl
  | apply b =>
    cases h with
    | app hf w _ =>
      cases hf with
      | var hl =>
        cases hl
        have eq := pi_head (show WhnfOf fnTy _ from w)
        cases eq
        rfl

private theorem wrong_body (b : Expr) (h : Bi .chk [fnTy] b.term (sort 1)) : False := by
  have notLam (e : Expr) (u : Tm) : e.term ≠ lam u := by cases e <;> simp [Expr.term]
  generalize eq : b.term = t at h
  cases h with
  | lam _ _ => exact notLam b _ eq
  | sub hi sub =>
    subst eq
    have ht := infer_unique b hi
    subst ht
    have bad := sub.sound.cls_eq (by decide) (by decide)
    contradiction

inductive Goal where
  | natural
  | converted
  | wrongSort

def Goal.type : Goal → Tm
  | .natural => closureTy
  | .converted => app (lam (var 0)) closureTy
  | .wrongSort => pi fnTy (sort 1)

def Goal.accepts : Goal → Bool
  | .natural | .converted => true
  | .wrongSort => false

/-- The expected Π can be given directly or exposed by a beta step. -/
theorem check_iff (b : Expr) (g : Goal) : Bi .chk [] (lam b.term) g.type ↔ g.accepts = true := by
  have bodyCheck := Bi.sub (infer b) (SubA.conv (.nat nat_wh nat_wh))
  cases g with
  | natural => exact ⟨fun _ => rfl, fun _ => .lam (pi_wh _ _) bodyCheck⟩
  | converted =>
    have wh : WhnfOf (Goal.type .converted) closureTy :=
      ⟨Star.single (.beta (var 0) closureTy), (pi_wh _ _).2⟩
    exact ⟨fun _ => rfl, fun _ => .lam wh bodyCheck⟩
  | wrongSort =>
    constructor
    · intro h
      cases h with
      | lam w hb =>
        have eq := pi_head (show WhnfOf (pi fnTy (sort 1)) _ from w)
        cases eq
        exact (wrong_body b hb).elim
      | sub hi _ => cases hi
    · intro h; cases h

end NatBody
end Proto.Kernel
