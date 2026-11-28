import Proto.Macro.Stx

/-!
# Expansion with a fuel

`docs/design/macro-semantics.md` The macro functions are an arbitrary
function `μ` from the macro and the text to a term (its parse and its
body together); the host's fuel is the natural number, spent by each call.
-/

namespace Proto.Macro

/-- Expand every call, outside in, in the order of the term. Each call takes
one scope from the shared limit and one level of nesting; the term it makes is flipped by that
scope and then expanded. `none`: the fuel ran out, or `μ` refused. -/
def expandWithin (μ : Nat → String → Option Tm) (limit : Nat) : Nat → Supply → Tm → Option (Tm × Supply)
  | _, sup, .global reference => some (.global reference, sup)
  | _, sup, .var i => some (.var i, sup)
  | _, sup, .atom n => some (.atom n, sup)
  | fuel, sup, .lam b body =>
      match expandWithin μ limit fuel sup body with
      | none => none
      | some (body', sup') => some (.lam b body', sup')
  | fuel, sup, .app f a =>
      match expandWithin μ limit fuel sup f with
      | none => none
      | some (f', sup1) =>
        match expandWithin μ limit fuel sup1 a with
        | none => none
        | some (a', sup2) => some (.app f' a', sup2)
  | 0, _, .call _ _ => none
  | fuel + 1, sup, .call m text =>
      if sup.next ≥ limit then none else
      match μ m text with
      | none => none
      | some r =>
        let (s, sup1) := sup.fresh
        expandWithin μ limit fuel sup1 (r.flip s)
termination_by fuel _ t => (fuel, sizeOf t)

/-- Successful expansion removes every call and respects the shared scope limit. -/
theorem expandWithin_spec (μ : Nat → String → Option Tm) (limit : Nat) :
    ∀ (fuel : Nat) (sup : Supply) (t t' : Tm) (sup' : Supply),
      sup.next ≤ limit → expandWithin μ limit fuel sup t = some (t', sup') →
      t'.hasCall = false ∧ sup'.next ≤ limit := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | _ fuel ih =>
    intro sup t
    induction t generalizing sup with
    | global reference =>
      intro t' sup' hle h
      simp [expandWithin] at h
      obtain ⟨rfl, he⟩ := h
      subst sup'
      exact ⟨rfl, hle⟩
    | var i =>
      intro t' sup' hle h
      simp [expandWithin] at h
      obtain ⟨rfl, he⟩ := h
      subst sup'
      exact ⟨rfl, hle⟩
    | atom n =>
      intro t' sup' hle h
      simp [expandWithin] at h
      obtain ⟨rfl, he⟩ := h
      subst sup'
      exact ⟨rfl, hle⟩
    | lam b body ihb =>
      intro t' sup' hle h
      cases hb : expandWithin μ limit fuel sup body with
      | none => simp [expandWithin, hb] at h
      | some r =>
        obtain ⟨body', sup''⟩ := r
        simp [expandWithin, hb] at h
        obtain ⟨rfl, he⟩ := h
        subst sup'
        simpa [Tm.hasCall] using ihb sup body' sup'' hle hb
    | app f a ihf iha =>
      intro t' sup' hle h
      cases hf : expandWithin μ limit fuel sup f with
      | none => simp [expandWithin, hf] at h
      | some r =>
        obtain ⟨f', sup1⟩ := r
        cases ha : expandWithin μ limit fuel sup1 a with
        | none => simp [expandWithin, hf, ha] at h
        | some r2 =>
          obtain ⟨a', sup2⟩ := r2
          simp [expandWithin, hf, ha] at h
          obtain ⟨rfl, he⟩ := h
          subst sup'
          obtain ⟨hf', h1⟩ := ihf sup f' sup1 hle hf
          obtain ⟨ha', h2⟩ := iha sup1 a' sup2 h1 ha
          exact ⟨by simp [Tm.hasCall, hf', ha'], h2⟩
    | call m text =>
      intro t' sup' hle h
      cases fuel with
      | zero => simp [expandWithin] at h
      | succ k =>
        by_cases exhausted : sup.next ≥ limit
        · simp [expandWithin, exhausted] at h
        cases hm : μ m text with
        | none => simp [expandWithin, exhausted, if_false, hm] at h
        | some r =>
          simp only [expandWithin, exhausted, if_false, hm] at h
          exact ih k (Nat.lt_succ_self k) _ _ _ _ (by change sup.next + 1 ≤ limit; omega) h

/-- Sibling expansions draw fresh scopes from the same call budget. -/
def expand (μ : Nat → String → Option Tm) (fuel : Nat) (sup : Supply) (t : Tm) :=
  expandWithin μ (sup.next + fuel) fuel sup t

theorem expand_done (μ : Nat → String → Option Tm) (fuel : Nat) (sup : Supply)
    (t t' : Tm) (sup' : Supply) (h : expand μ fuel sup t = some (t', sup')) :
    t'.hasCall = false :=
  (expandWithin_spec μ _ fuel sup t t' sup' (by omega) h).1

/-- D2: the expansion is a function: the same inputs, the same result. -/
theorem expand_deterministic (μ : Nat → String → Option Tm) (fuel : Nat) (sup : Supply) (t : Tm)
    {r₁ r₂ : Option (Tm × Supply)} (h₁ : expand μ fuel sup t = r₁) (h₂ : expand μ fuel sup t = r₂) :
    r₁ = r₂ := h₁.symm.trans h₂

/-- A term without calls is its own expansion, whatever the fuel. -/
private theorem expandWithin_call_free (μ : Nat → String → Option Tm) (limit : Nat) :
    ∀ (fuel : Nat) (sup : Supply) (t : Tm), t.hasCall = false → expandWithin μ limit fuel sup t = some (t, sup) := by
  intro fuel sup t
  induction t generalizing sup with
  | global reference => intro _; simp [expandWithin]
  | var i => intro _; simp [expandWithin]
  | atom n => intro _; simp [expandWithin]
  | lam b body ih =>
    intro h
    simp [Tm.hasCall] at h
    simp [expandWithin, ih sup h]
  | app f a ihf iha =>
    intro h
    simp [Tm.hasCall] at h
    simp [expandWithin, ihf sup h.1, iha sup h.2]
  | call m text => intro h; simp [Tm.hasCall] at h

theorem expand_call_free (μ : Nat → String → Option Tm) (fuel : Nat) (sup : Supply)
    (t : Tm) (h : t.hasCall = false) : expand μ fuel sup t = some (t, sup) :=
  expandWithin_call_free μ _ fuel sup t h

/-- Expansion neither resolves nor replaces a declaration reference. -/
theorem expand_global (μ : Nat → String → Option Tm) (fuel : Nat)
    (sup : Supply) (reference : DeclRef) :
    expand μ fuel sup (.global reference) = some (.global reference, sup) := by
  simp [expand, expandWithin]

end Proto.Macro
