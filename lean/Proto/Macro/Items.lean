import Proto.Macro.Expand

/-!
# Declarations and what expansion may not make

`docs/design/macro-semantics.md` (E1, E4). A program is a list of items.
Expansion rewrites the bodies and gives them back as terms; a term has no item
in it, so no expansion can make an `axiom`, `extern`, `import`, `syntax` or
`macro`.
-/

namespace Proto.Macro

inductive Kind where
  | axiom | extern | import | syntax | macro

inductive Item where
  | decl (name : String) (body : Tm)
  | forbidden (k : Kind) (name : String)

/-- Expand every body; the other items are kept. -/
def expandItems (μ : Nat → String → Option Tm) : Nat →
    Supply → List Item → Option (List Item × Supply)
  | _, sup, [] => some ([], sup)
  | fuel, sup, .forbidden k n :: rest =>
      match expandItems μ fuel sup rest with
      | none => none
      | some (rest', sup') => some (.forbidden k n :: rest', sup')
  | fuel, sup, .decl n body :: rest =>
      match expand μ fuel sup body with
      | none => none
      | some (body', sup1) =>
        match expandItems μ (sup.next + fuel - sup1.next) sup1 rest with
        | none => none
        | some (rest', sup2) => some (.decl n body' :: rest', sup2)

termination_by _ _ ps => ps.length

def Item.forbiddenOf : Item → List (Kind × String)
  | .decl _ _ => []
  | .forbidden k n => [(k, n)]

def forbiddenIn (ps : List Item) : List (Kind × String) :=
  ps.flatMap Item.forbiddenOf

/-- E4: the forbidden items of the output are the ones written. -/
theorem expand_no_forbidden (μ : Nat → String → Option Tm) (fuel : Nat) :
    ∀ (ps : List Item) (sup : Supply) (ps' : List Item) (sup' : Supply),
      expandItems μ fuel sup ps = some (ps', sup') → forbiddenIn ps' = forbiddenIn ps := by
  intro ps
  induction ps generalizing fuel with
  | nil =>
    intro sup ps' sup' h
    simp [expandItems] at h
    obtain ⟨rfl, _⟩ := h
    rfl
  | cons p rest ih =>
    intro sup ps' sup' h
    cases p with
    | forbidden k n =>
      cases hr : expandItems μ fuel sup rest with
      | none => simp [expandItems, hr] at h
      | some r =>
        obtain ⟨rest', s⟩ := r
        simp [expandItems, hr] at h
        obtain ⟨rfl, _⟩ := h
        simp [forbiddenIn, Item.forbiddenOf] at *
        exact ih _ sup rest' s hr
    | decl n body =>
      cases hb : expand μ fuel sup body with
      | none => simp [expandItems, hb] at h
      | some r =>
        obtain ⟨body', s1⟩ := r
        cases hr : expandItems μ (sup.next + fuel - s1.next) s1 rest with
        | none => simp [expandItems, hb, hr] at h
        | some r2 =>
          obtain ⟨rest', s2⟩ := r2
          simp [expandItems, hb, hr] at h
          obtain ⟨rfl, _⟩ := h
          simp [forbiddenIn, Item.forbiddenOf] at *
          exact ih _ s1 rest' s2 hr

/-- Across a file, at most one fresh scope per available call can be issued. -/
theorem expandItems_call_bound (μ : Nat → String → Option Tm) (fuel : Nat) (sup : Supply)
    (ps ps' : List Item) (sup' : Supply)
    (h : expandItems μ fuel sup ps = some (ps', sup')) : sup'.next ≤ sup.next + fuel := by
  induction ps generalizing fuel sup ps' sup' with
  | nil =>
    simp [expandItems] at h
    obtain ⟨_, rfl⟩ := h
    omega
  | cons p rest ih =>
    cases p with
    | forbidden k n =>
      cases hr : expandItems μ fuel sup rest with
      | none => simp [expandItems, hr] at h
      | some result =>
        obtain ⟨rest', s⟩ := result
        simp [expandItems, hr] at h
        exact h.2 ▸ ih _ _ _ _ hr
    | decl n body =>
      cases hb : expand μ fuel sup body with
      | none => simp [expandItems, hb] at h
      | some result =>
        obtain ⟨body', s⟩ := result
        have hs := (expandWithin_spec μ (sup.next + fuel) fuel sup body body' s (by omega) hb).2
        cases hr : expandItems μ (sup.next + fuel - s.next) s rest with
        | none => simp [expandItems, hb, hr] at h
        | some result =>
          obtain ⟨rest', finalSupply⟩ := result
          simp [expandItems, hb, hr] at h
          obtain ⟨_, he⟩ := h
          subst sup'
          have := ih _ _ _ _ hr
          omega

/-- Without fuel, a call is not expanded: the host's budget, not the macro,
decides that it stops. -/
theorem expand_no_fuel (μ : Nat → String → Option Tm) (sup : Supply) (m : Nat) (text : String) :
    expand μ 0 sup (.call m text) = none := by
  simp [expand, expandWithin]

end Proto.Macro
