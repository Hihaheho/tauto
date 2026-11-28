namespace Proto.Kernel.NatCompare

/-- Constructor equations of the prelude's `Nat::eq`, inspecting the left operand first. -/
def eqUnfold : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | a + 1, b + 1 => eqUnfold a b

/-- Constructor equations of the prelude's `Nat::lt`, inspecting the right operand first. -/
def ltUnfold (a b : Nat) : Bool :=
  match b with
  | 0 => false
  | b' + 1 =>
    match a with
    | 0 => true
    | a' + 1 => ltUnfold a' b'

theorem eqUnfold_correct (a b : Nat) : eqUnfold a b = decide (a = b) := by
  induction a generalizing b with
  | zero => cases b <;> rfl
  | succ a ih =>
    cases b with
    | zero => rfl
    | succ b => simpa [eqUnfold] using ih b

theorem ltUnfold_correct (a b : Nat) : ltUnfold a b = decide (a < b) := by
  induction b generalizing a with
  | zero => cases a <;> rfl
  | succ b ih =>
    cases a with
    | zero => rfl
    | succ a => simpa [ltUnfold] using ih a

/-- Digits in storage order, least significant first. -/
abbrev Limb := Fin (2^64)

def value : List Limb → Nat
  | [] => 0
  | d :: ds => d.val + 2^64 * value ds

/-- Compare the more significant limbs before consulting the current digit. -/
def limbCmp : List Limb → List Limb → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | d :: ds, e :: es =>
    match limbCmp ds es with
    | .eq => compare d.val e.val
    | order => order

theorem limbCmp_correct {xs ys : List Limb} (h : xs.length = ys.length) :
    limbCmp xs ys = compare (value xs) (value ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [limbCmp, value]
  | cons d ds ih =>
    cases ys with
    | nil => simp at h
    | cons e es =>
      have hd := d.isLt
      have he := e.isLt
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [limbCmp, ih h, value, Nat.compare_eq_ite_lt]
      by_cases hl : value ds < value es <;> by_cases hr : value es < value ds <;>
        simp [hl, hr]
      all_goals repeat (first | rfl | omega | split)

theorem eqShortcut {xs ys : List Limb} (h : xs.length = ys.length) :
    decide (xs = ys) = eqUnfold (value xs) (value ys) := by
  rw [eqUnfold_correct]
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [value]
  | cons d ds ih =>
    cases ys with
    | nil => simp at h
    | cons e es =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      have tails : ds = es ↔ value ds = value es := by simpa using ih h
      have hd := d.isLt
      have he := e.isLt
      suffices same : d :: ds = e :: es ↔ value (d :: ds) = value (e :: es) by
        exact decide_eq_decide.mpr same
      simp only [List.cons.injEq, tails, value]
      constructor
      · rintro ⟨rfl, ht⟩
        rw [ht]
      · intro hv
        exact ⟨Fin.ext (by omega), by omega⟩

theorem ltShortcut {xs ys : List Limb} (h : xs.length = ys.length) :
    decide (limbCmp xs ys = .lt) = ltUnfold (value xs) (value ys) := by
  rw [limbCmp_correct h, ltUnfold_correct, Nat.compare_eq_ite_lt]
  repeat (first | rfl | split | simp_all)

end Proto.Kernel.NatCompare
