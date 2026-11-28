import Proto.Nib.Own

/-!
# A linear value is lost only by use

`docs/design/ownership.md`「Lean proofs」. What is owned in a running term is
an opaque value (`OwnSig.token`): `Tm.occ` counts it wherever the term holds
it.

* T2 is in `Proto/Nib/InitStep.lean`: a `var` may hold a value that is not
  duplicable, and a read moves it out, so the count leaves out the places
  that were emptied.
* T3 (`linear_kept`): under strict checking a step does not lower the count
  of a linear opaque value, unless it is an arm whose constructor pattern
  takes that value apart (`Opens`).

A substitution puts a value for a variable as often as the body uses the
variable. The use check bounds that count by the variable's kind, and a
value of a duplicable type holds nothing owned (`Value.noOwned`).
-/

namespace Proto.Nib

/-! ## Weighted counts -/

/-- `Σ i, f i * ws[i]`. -/
def dot (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | w :: ws => f 0 * w + dot (fun i => f (i + 1)) ws

theorem dot_add : ∀ (ws : List Nat) (f g : Nat → Nat),
    dot (fun i => f i + g i) ws = dot f ws + dot g ws
  | [], _, _ => rfl
  | w :: ws, f, g => by
      simp only [dot]
      rw [dot_add ws (fun i => f (i + 1)) (fun i => g (i + 1)), Nat.add_mul]; omega

theorem dot_mono : ∀ (ws : List Nat) {f g : Nat → Nat}, (∀ i, f i ≤ g i) → dot f ws ≤ dot g ws
  | [], _, _, _ => Nat.le_refl _
  | w :: ws, f, g, h => by
      simp only [dot]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (h 0)) (dot_mono ws (fun i => h (i + 1)))

theorem dot_zero : ∀ (ws : List Nat), dot (fun _ => 0) ws = 0
  | [] => rfl
  | w :: ws => by simp only [dot]; rw [dot_zero ws]; simp

theorem dot_single : ∀ (ws : List Nat) (k : Nat), dot (fun i => if i = k then 1 else 0) ws = ws.getD k 0
  | [], _ => by simp [dot]
  | w :: ws, 0 => by
      simp only [dot, List.getD_cons_zero]
      have : (fun i : Nat => if i + 1 = 0 then 1 else 0) = fun _ => 0 := by funext i; simp
      rw [this, dot_zero]; simp
  | w :: ws, k + 1 => by
      simp only [dot, List.getD_cons_succ]
      have : (fun i : Nat => if i + 1 = k + 1 then 1 else 0) = fun i => if i = k then 1 else 0 := by
        funext i; simp
      rw [this, dot_single ws k]; simp

/-- Weights under `n` binders: the binders' variables weigh nothing. -/
def pad (n : Nat) (ws : List Nat) : List Nat := List.replicate n 0 ++ ws

theorem dot_pad : ∀ (n : Nat) (f : Nat → Nat) (ws : List Nat),
    dot f (pad n ws) = dot (fun i => f (i + n)) ws
  | 0, _, _ => by simp [pad]
  | n + 1, f, ws => by
      show dot f (0 :: pad n ws) = _
      simp only [dot, Nat.mul_zero, Nat.zero_add]
      exact dot_pad n (fun i => f (i + 1)) ws

/-- A body that uses a weighted variable at most once weighs at most the
weights. -/
theorem dot_le_sum : ∀ (ws : List Nat) (f : Nat → Nat), (∀ k, 0 < ws.getD k 0 → f k ≤ 1) →
    dot f ws ≤ ws.sum
  | [], _, _ => Nat.le_refl _
  | w :: ws, f, h => by
      simp only [dot, List.sum_cons]
      have h0 : f 0 * w ≤ w := by
        rcases Nat.eq_zero_or_pos w with rfl | hw
        · simp
        · have := h 0 (by simpa using hw)
          calc f 0 * w ≤ 1 * w := Nat.mul_le_mul_right _ this
            _ = w := Nat.one_mul w
      have := dot_le_sum ws (fun i => f (i + 1)) (fun k hk => h (k + 1) (by simpa using hk))
      omega

/-- A body that uses each weighted variable weighs at least the weights. -/
theorem sum_le_dot : ∀ (ws : List Nat) (f : Nat → Nat), (∀ k, 0 < ws.getD k 0 → 1 ≤ f k) →
    ws.sum ≤ dot f ws
  | [], _, _ => Nat.le_refl _
  | w :: ws, f, h => by
      simp only [dot, List.sum_cons]
      have h0 : w ≤ f 0 * w := by
        rcases Nat.eq_zero_or_pos w with rfl | hw
        · simp
        · have := h 0 (by simpa using hw)
          calc w = 1 * w := (Nat.one_mul w).symm
            _ ≤ f 0 * w := Nat.mul_le_mul_right _ this
      have := sum_le_dot ws (fun i => f (i + 1)) (fun k hk => h (k + 1) (by simpa using hk))
      omega

theorem upN_tok_le {σ : Nat → Tm} {d c : Nat} {ws : List Nat}
    (h : ∀ i, (σ i).occ (.tok d c) ≤ ws.getD i 0) :
    ∀ (n : Nat) (i : Nat), (upN n σ i).occ (.tok d c) ≤ (pad n ws).getD i 0
  | 0, i => by simpa [upN, pad] using h i
  | n + 1, 0 => by show (Tm.var 0).occ _ ≤ _; simp [Tm.occ]
  | n + 1, i + 1 => by
      show ((upN n σ i).ren Nat.succ).occ _ ≤ (0 :: pad n ws).getD (i + 1) 0
      rw [Tm.occ_ren_tok]; simpa using upN_tok_le h n i

theorem upN_tok_ge {σ : Nat → Tm} {d c : Nat} {ws : List Nat}
    (h : ∀ i, ws.getD i 0 ≤ (σ i).occLo (.tok d c)) :
    ∀ (n : Nat) (i : Nat), (pad n ws).getD i 0 ≤ (upN n σ i).occLo (.tok d c)
  | 0, i => by simpa [upN, pad] using h i
  | n + 1, 0 => by show (0 :: pad n ws).getD 0 0 ≤ _; simp
  | n + 1, i + 1 => by
      show (0 :: pad n ws).getD (i + 1) 0 ≤ ((upN n σ i).ren Nat.succ).occLo _
      rw [Tm.occLo_ren_tok]; simpa using upN_tok_ge h n i

/-! ## What a substitution brings -/

theorem up_eq_upN (σ : Nat → Tm) : up σ = upN 1 σ := rfl

mutual
  /-- A substitution brings an opaque value at most as often as the body
  may use the variables it is put for. -/
  theorem Tm.occ_subst_le (d c : Nat) : ∀ (t : Tm) (σ : Nat → Tm) (ws : List Nat),
      (∀ i, (σ i).occ (.tok d c) ≤ ws.getD i 0) →
      (t.subst σ).occ (.tok d c) ≤ t.occ (.tok d c) + dot (fun i => t.occ (.var i)) ws
    | .int _ _, σ, ws, h => by simp [Tm.subst, Tm.occ, dot_zero]
    | .bool _, σ, ws, h => by simp [Tm.subst, Tm.occ, dot_zero]
    | .unit, σ, ws, h => by simp [Tm.subst, Tm.occ, dot_zero]
    | .text _, σ, ws, h => by simp [Tm.subst, Tm.occ, dot_zero]
    | .dec _, σ, ws, h => by simp [Tm.subst, Tm.occ, dot_zero]
    | .flt _, σ, ws, h => by simp [Tm.subst, Tm.occ, dot_zero]
    | .flt32 _, σ, ws, h => by simp [Tm.subst, Tm.occ, dot_zero]
    | .prim _ _ _, σ, ws, h => by simp [Tm.subst, Tm.occ, dot_zero]
    | .ref _ _ _, σ, ws, h => by simp [Tm.subst, Tm.occ, dot_zero]
    | .var k, σ, ws, h => by
        have e : (fun i => (Tm.var k).occ (.var i)) = fun i => if i = k then 1 else 0 := by
          funext i; simp [Tm.occ]
        simp only [Tm.subst]; rw [e, dot_single]
        have := h k; simp only [Tm.occ, reduceCtorEq, ↓reduceIte, Nat.zero_add]; exact this
    | .brw n π, σ, ws, h => by simp [Tm.subst, Tm.occ, dot_zero]
    | .mbrw n π, σ, ws, h => by simp [Tm.subst, Tm.occ, dot_zero]
    | .lam κ ps b, σ, ws, h => by
        simp only [Tm.subst, Tm.occ, Tms.occ, Clauses.occ, Item.up, up_eq_upN, reduceCtorEq, ↓reduceIte, Nat.zero_add]
        have h0 := (by have := Tm.occ_subst_le d c b (upN (ps.length) σ) (pad (ps.length) ws) (upN_tok_le h (ps.length)); rw [dot_pad] at this; exact this)
        try simp only [Item.up_var, dot_add] at *
        omega
    | .llam ps b, σ, ws, h => by
        simp only [Tm.subst, Tm.occ, Tms.occ, Clauses.occ, Item.up, up_eq_upN, reduceCtorEq, ↓reduceIte, Nat.zero_add]
        have h0 := (by have := Tm.occ_subst_le d c b (upN (ps.length) σ) (pad (ps.length) ws) (upN_tok_le h (ps.length)); rw [dot_pad] at this; exact this)
        try simp only [Item.up_var, dot_add] at *
        omega
    | .app f args, σ, ws, h => by
        simp only [Tm.subst, Tm.occ, Tms.occ, Clauses.occ, Item.up, up_eq_upN, reduceCtorEq, ↓reduceIte, Nat.zero_add]
        have h0 := Tm.occ_subst_le d c f σ ws h
        have h1 := Tms.occ_subst_le d c args σ ws h
        try simp only [Item.up_var, dot_add] at *
        omega
    | .ite x t f, σ, ws, h => by
        simp only [Tm.subst, Tm.occ, Tms.occ, Clauses.occ, Item.up, up_eq_upN, reduceCtorEq, ↓reduceIte, Nat.zero_add]
        have h0 := Tm.occ_subst_le d c x σ ws h
        have h1 := Tm.occ_subst_le d c t σ ws h
        have h2 := Tm.occ_subst_le d c f σ ws h
        have hm1 := dot_mono ws (f := fun i => t.occ (.var i)) (g := fun i => max (t.occ (.var i)) (f.occ (.var i))) (fun i => Nat.le_max_left _ _)
        have hm2 := dot_mono ws (f := fun i => f.occ (.var i)) (g := fun i => max (t.occ (.var i)) (f.occ (.var i))) (fun i => Nat.le_max_right _ _)
        try simp only [Item.up_var, dot_add] at *
        omega
    | .scope _ x b, σ, ws, h => by
        simp only [Tm.subst, Tm.occ, Tms.occ, Clauses.occ, Item.up, up_eq_upN, reduceCtorEq, ↓reduceIte, Nat.zero_add]
        have h0 := Tm.occ_subst_le d c x σ ws h
        have h1 := (by have := Tm.occ_subst_le d c b (upN (1) σ) (pad (1) ws) (upN_tok_le h (1)); rw [dot_pad] at this; exact this)
        try simp only [Item.up_var, dot_add] at *
        omega
    | .get t, σ, ws, h => by
        simp only [Tm.subst, Tm.occ, Tms.occ, Clauses.occ, Item.up, up_eq_upN, reduceCtorEq, ↓reduceIte, Nat.zero_add]
        have h0 := Tm.occ_subst_le d c t σ ws h
        try simp only [Item.up_var, dot_add] at *
        omega
    | .tag _ t, σ, ws, h => by
        simp only [Tm.subst, Tm.occ, Tms.occ, Clauses.occ, Item.up, up_eq_upN, reduceCtorEq, ↓reduceIte, Nat.zero_add]
        have h0 := Tm.occ_subst_le d c t σ ws h
        try simp only [Item.up_var, dot_add] at *
        omega
    | .proj _ t, σ, ws, h => by
        simp only [Tm.subst, Tm.occ, Tms.occ, Clauses.occ, Item.up, up_eq_upN, reduceCtorEq, ↓reduceIte, Nat.zero_add]
        have h0 := Tm.occ_subst_le d c t σ ws h
        try simp only [Item.up_var, dot_add] at *
        omega
    | .field _ t, σ, ws, h => by
        simp only [Tm.subst, Tm.occ, Tms.occ, Clauses.occ, Item.up, up_eq_upN, reduceCtorEq, ↓reduceIte, Nat.zero_add]
        have h0 := Tm.occ_subst_le d c t σ ws h
        try simp only [Item.up_var, dot_add] at *
        omega
    | .run _ _ _ _ t, σ, ws, h => by
        simp only [Tm.subst, Tm.occ, Tms.occ, Clauses.occ, Item.up, up_eq_upN, reduceCtorEq, ↓reduceIte, Nat.zero_add]
        have h0 := Tm.occ_subst_le d c t σ ws h
        try simp only [Item.up_var, dot_add] at *
        omega
    | .info _ _ t, σ, ws, h => by
        simp only [Tm.subst, Tm.occ, Tms.occ, Clauses.occ, Item.up, up_eq_upN, reduceCtorEq, ↓reduceIte, Nat.zero_add]
        have h0 := Tm.occ_subst_le d c t σ ws h
        try simp only [Item.up_var, dot_add] at *
        omega
    | .set x v, σ, ws, h => by
        simp only [Tm.subst, Tm.occ, Tms.occ, Clauses.occ, Item.up, up_eq_upN, reduceCtorEq, ↓reduceIte, Nat.zero_add]
        have h0 := Tm.occ_subst_le d c x σ ws h
        have h1 := Tm.occ_subst_le d c v σ ws h
        try simp only [Item.up_var, dot_add] at *
        omega
    | .write x v, σ, ws, h => by
        simp only [Tm.subst, Tm.occ, Tms.occ, Clauses.occ, Item.up, up_eq_upN, reduceCtorEq, ↓reduceIte, Nat.zero_add]
        have h0 := Tm.occ_subst_le d c x σ ws h
        have h1 := Tm.occ_subst_le d c v σ ws h
        try simp only [Item.up_var, dot_add] at *
        omega
    | .con _ _ _ fs, σ, ws, h => by
        simp only [Tm.subst, Tm.occ, Tms.occ, Clauses.occ, Item.up, up_eq_upN, reduceCtorEq, ↓reduceIte, Nat.zero_add]
        have h0 := Tms.occ_subst_le d c fs σ ws h
        try simp only [Item.up_var, dot_add] at *
        omega
    | .perform _ args, σ, ws, h => by
        simp only [Tm.subst, Tm.occ, Tms.occ, Clauses.occ, Item.up, up_eq_upN, reduceCtorEq, ↓reduceIte, Nat.zero_add]
        have h0 := Tms.occ_subst_le d c args σ ws h
        try simp only [Item.up_var, dot_add] at *
        omega
    | .handle b none cs, σ, ws, h => by
        simp only [Tm.subst, Tm.occ, Tms.occ, Clauses.occ, Item.up, up_eq_upN, reduceCtorEq, ↓reduceIte, Nat.zero_add]
        have h0 := Tm.occ_subst_le d c b σ ws h
        have h1 := Clauses.occ_subst_le d c cs σ ws h
        try simp only [Item.up_var, dot_add] at *
        omega
    | .handle b (some r) cs, σ, ws, h => by
        simp only [Tm.subst, Tm.occ, Tms.occ, Clauses.occ, Item.up, up_eq_upN, reduceCtorEq, ↓reduceIte, Nat.zero_add]
        have h0 := Tm.occ_subst_le d c b σ ws h
        have h1 := (by have := Tm.occ_subst_le d c r (upN (1) σ) (pad (1) ws) (upN_tok_le h (1)); rw [dot_pad] at this; exact this)
        have h2 := Clauses.occ_subst_le d c cs σ ws h
        try simp only [Item.up_var, dot_add] at *
        omega
    | .select _ vs k cs, σ, ws, h => by
        simp only [Tm.subst, Tm.occ, Tms.occ, Clauses.occ, Item.up, up_eq_upN, reduceCtorEq, ↓reduceIte, Nat.zero_add]
        have h0 := Tms.occ_subst_le d c vs σ ws h
        have h1 := Tm.occ_subst_le d c k σ ws h
        have h2 := Clauses.occ_subst_le d c cs σ ws h
        try simp only [Item.up_var, dot_add] at *
        omega

  theorem Tms.occ_subst_le (d c : Nat) : ∀ (ts : List Tm) (σ : Nat → Tm) (ws : List Nat),
      (∀ i, (σ i).occ (.tok d c) ≤ ws.getD i 0) →
      Tms.occ (.tok d c) (ts.map (·.subst σ)) ≤ Tms.occ (.tok d c) ts + dot (fun i => Tms.occ (.var i) ts) ws
    | [], σ, ws, h => by simp [Tms.occ, dot_zero]
    | t :: ts, σ, ws, h => by
        simp only [List.map_cons, Tms.occ]
        have h0 := Tm.occ_subst_le d c t σ ws h
        have h1 := Tms.occ_subst_le d c ts σ ws h
        try simp only [dot_add] at *
        omega

  theorem Clause.occ_subst_le (d c : Nat) : ∀ (cl : Clause) (σ : Nat → Tm) (ws : List Nat),
      (∀ i, (σ i).occ (.tok d c) ≤ ws.getD i 0) →
      (cl.subst σ).occ (.tok d c) ≤ cl.occ (.tok d c) + dot (fun i => cl.occ (.var i)) ws
    | .mk _ ps none b, σ, ws, h => by
        simp only [Clause.subst, Clause.occ, Item.up]
        have h0 := (by have := Tm.occ_subst_le d c b (upN (Pat.count ps) σ) (pad (Pat.count ps) ws) (upN_tok_le h (Pat.count ps)); rw [dot_pad] at this; exact this)
        try simp only [Item.up_var, dot_add] at *
        omega
    | .mk _ ps (some g) b, σ, ws, h => by
        simp only [Clause.subst, Clause.occ, Item.up]
        have h0 := (by have := Tm.occ_subst_le d c g (upN (Pat.count ps) σ) (pad (Pat.count ps) ws) (upN_tok_le h (Pat.count ps)); rw [dot_pad] at this; exact this)
        have h1 := (by have := Tm.occ_subst_le d c b (upN (Pat.count ps) σ) (pad (Pat.count ps) ws) (upN_tok_le h (Pat.count ps)); rw [dot_pad] at this; exact this)
        try simp only [Item.up_var, dot_add] at *
        omega

  theorem Clauses.occ_subst_le (d c : Nat) : ∀ (cs : List Clause) (σ : Nat → Tm) (ws : List Nat),
      (∀ i, (σ i).occ (.tok d c) ≤ ws.getD i 0) →
      Clauses.occ (.tok d c) (cs.map (·.subst σ)) ≤ Clauses.occ (.tok d c) cs + dot (fun i => Clauses.occ (.var i) cs) ws
    | [], σ, ws, h => by simp [Clauses.occ, dot_zero]
    | cl :: cs, σ, ws, h => by
        simp only [List.map_cons, Clauses.occ]
        have h0 := Clause.occ_subst_le d c cl σ ws h
        have h1 := Clauses.occ_subst_le d c cs σ ws h
        try simp only [dot_add] at *
        omega
end

mutual
  /-- A substitution brings an opaque value at least as often as the body
  must use the variables it is put for. -/
  theorem Tm.occLo_subst_ge (d c : Nat) : ∀ (t : Tm) (σ : Nat → Tm) (ws : List Nat),
      (∀ i, ws.getD i 0 ≤ (σ i).occLo (.tok d c)) →
      t.occLo (.tok d c) + dot (fun i => t.occLo (.var i)) ws ≤ (t.subst σ).occLo (.tok d c)
    | .int _ _, σ, ws, h => by simp [Tm.subst, Tm.occLo, dot_zero]
    | .bool _, σ, ws, h => by simp [Tm.subst, Tm.occLo, dot_zero]
    | .unit, σ, ws, h => by simp [Tm.subst, Tm.occLo, dot_zero]
    | .text _, σ, ws, h => by simp [Tm.subst, Tm.occLo, dot_zero]
    | .dec _, σ, ws, h => by simp [Tm.subst, Tm.occLo, dot_zero]
    | .flt _, σ, ws, h => by simp [Tm.subst, Tm.occLo, dot_zero]
    | .flt32 _, σ, ws, h => by simp [Tm.subst, Tm.occLo, dot_zero]
    | .prim _ _ _, σ, ws, h => by simp [Tm.subst, Tm.occLo, dot_zero]
    | .ref _ _ _, σ, ws, h => by simp [Tm.subst, Tm.occLo, dot_zero]
    | .var k, σ, ws, h => by
        have e : (fun i => (Tm.var k).occLo (.var i)) = fun i => if i = k then 1 else 0 := by
          funext i; simp [Tm.occLo]
        simp only [Tm.subst]; rw [e, dot_single]
        have := h k; simp only [Tm.occLo, reduceCtorEq, ↓reduceIte, Nat.zero_add]; exact this
    | .brw n π, σ, ws, h => by simp [Tm.subst, Tm.occLo, dot_zero]
    | .mbrw n π, σ, ws, h => by simp [Tm.subst, Tm.occLo, dot_zero]
    | .lam κ ps b, σ, ws, h => by
        simp only [Tm.subst, Tm.occLo, Tms.occLo, Clauses.occLo, Item.up, up_eq_upN, reduceCtorEq, ↓reduceIte, Nat.zero_add]
        have h0 := (by have := Tm.occLo_subst_ge d c b (upN (ps.length) σ) (pad (ps.length) ws) (upN_tok_ge h (ps.length)); rw [dot_pad] at this; exact this)
        try simp only [Item.up_var, dot_add] at *
        omega
    | .llam ps b, σ, ws, h => by
        simp only [Tm.subst, Tm.occLo, Tms.occLo, Clauses.occLo, Item.up, up_eq_upN, reduceCtorEq, ↓reduceIte, Nat.zero_add]
        have h0 := (by have := Tm.occLo_subst_ge d c b (upN (ps.length) σ) (pad (ps.length) ws) (upN_tok_ge h (ps.length)); rw [dot_pad] at this; exact this)
        try simp only [Item.up_var, dot_add] at *
        omega
    | .app f args, σ, ws, h => by
        simp only [Tm.subst, Tm.occLo, Tms.occLo, Clauses.occLo, Item.up, up_eq_upN, reduceCtorEq, ↓reduceIte, Nat.zero_add]
        have h0 := Tm.occLo_subst_ge d c f σ ws h
        have h1 := Tms.occLo_subst_ge d c args σ ws h
        try simp only [Item.up_var, dot_add] at *
        omega
    | .ite x t f, σ, ws, h => by
        simp only [Tm.subst, Tm.occLo, Tms.occLo, Clauses.occLo, Item.up, up_eq_upN, reduceCtorEq, ↓reduceIte, Nat.zero_add]
        have h0 := Tm.occLo_subst_ge d c x σ ws h
        have h1 := Tm.occLo_subst_ge d c t σ ws h
        have h2 := Tm.occLo_subst_ge d c f σ ws h
        have hm1 := dot_mono ws (f := fun i => min (t.occLo (.var i)) (f.occLo (.var i))) (g := fun i => t.occLo (.var i)) (fun i => Nat.min_le_left _ _)
        have hm2 := dot_mono ws (f := fun i => min (t.occLo (.var i)) (f.occLo (.var i))) (g := fun i => f.occLo (.var i)) (fun i => Nat.min_le_right _ _)
        try simp only [Item.up_var, dot_add] at *
        omega
    | .scope _ x b, σ, ws, h => by
        simp only [Tm.subst, Tm.occLo, Tms.occLo, Clauses.occLo, Item.up, up_eq_upN, reduceCtorEq, ↓reduceIte, Nat.zero_add]
        have h0 := Tm.occLo_subst_ge d c x σ ws h
        have h1 := (by have := Tm.occLo_subst_ge d c b (upN (1) σ) (pad (1) ws) (upN_tok_ge h (1)); rw [dot_pad] at this; exact this)
        try simp only [Item.up_var, dot_add] at *
        omega
    | .get t, σ, ws, h => by
        simp only [Tm.subst, Tm.occLo, Tms.occLo, Clauses.occLo, Item.up, up_eq_upN, reduceCtorEq, ↓reduceIte, Nat.zero_add]
        have h0 := Tm.occLo_subst_ge d c t σ ws h
        try simp only [Item.up_var, dot_add] at *
        omega
    | .tag _ t, σ, ws, h => by
        simp only [Tm.subst, Tm.occLo, Tms.occLo, Clauses.occLo, Item.up, up_eq_upN, reduceCtorEq, ↓reduceIte, Nat.zero_add]
        have h0 := Tm.occLo_subst_ge d c t σ ws h
        try simp only [Item.up_var, dot_add] at *
        omega
    | .proj _ t, σ, ws, h => by
        simp only [Tm.subst, Tm.occLo, Tms.occLo, Clauses.occLo, Item.up, up_eq_upN, reduceCtorEq, ↓reduceIte, Nat.zero_add]
        have h0 := Tm.occLo_subst_ge d c t σ ws h
        try simp only [Item.up_var, dot_add] at *
        omega
    | .field _ t, σ, ws, h => by
        simp only [Tm.subst, Tm.occLo, Tms.occLo, Clauses.occLo, Item.up, up_eq_upN, reduceCtorEq, ↓reduceIte, Nat.zero_add]
        have h0 := Tm.occLo_subst_ge d c t σ ws h
        try simp only [Item.up_var, dot_add] at *
        omega
    | .run _ _ _ _ t, σ, ws, h => by
        simp only [Tm.subst, Tm.occLo, Tms.occLo, Clauses.occLo, Item.up, up_eq_upN, reduceCtorEq, ↓reduceIte, Nat.zero_add]
        have h0 := Tm.occLo_subst_ge d c t σ ws h
        try simp only [Item.up_var, dot_add] at *
        omega
    | .info _ _ t, σ, ws, h => by
        simp only [Tm.subst, Tm.occLo, Tms.occLo, Clauses.occLo, Item.up, up_eq_upN, reduceCtorEq, ↓reduceIte, Nat.zero_add]
        have h0 := Tm.occLo_subst_ge d c t σ ws h
        try simp only [Item.up_var, dot_add] at *
        omega
    | .set x v, σ, ws, h => by
        simp only [Tm.subst, Tm.occLo, Tms.occLo, Clauses.occLo, Item.up, up_eq_upN, reduceCtorEq, ↓reduceIte, Nat.zero_add]
        have h0 := Tm.occLo_subst_ge d c x σ ws h
        have h1 := Tm.occLo_subst_ge d c v σ ws h
        try simp only [Item.up_var, dot_add] at *
        omega
    | .write x v, σ, ws, h => by
        simp only [Tm.subst, Tm.occLo, Tms.occLo, Clauses.occLo, Item.up, up_eq_upN, reduceCtorEq, ↓reduceIte, Nat.zero_add]
        have h0 := Tm.occLo_subst_ge d c x σ ws h
        have h1 := Tm.occLo_subst_ge d c v σ ws h
        try simp only [Item.up_var, dot_add] at *
        omega
    | .con _ _ _ fs, σ, ws, h => by
        simp only [Tm.subst, Tm.occLo, Tms.occLo, Clauses.occLo, Item.up, up_eq_upN, reduceCtorEq, ↓reduceIte, Nat.zero_add]
        have h0 := Tms.occLo_subst_ge d c fs σ ws h
        try simp only [Item.up_var, dot_add] at *
        omega
    | .perform _ args, σ, ws, h => by
        simp only [Tm.subst, Tm.occLo, Tms.occLo, Clauses.occLo, Item.up, up_eq_upN, reduceCtorEq, ↓reduceIte, Nat.zero_add]
        have h0 := Tms.occLo_subst_ge d c args σ ws h
        try simp only [Item.up_var, dot_add] at *
        omega
    | .handle b none cs, σ, ws, h => by
        simp only [Tm.subst, Tm.occLo, Tms.occLo, Clauses.occLo, Item.up, up_eq_upN, reduceCtorEq, ↓reduceIte, Nat.zero_add]
        have h0 := Tm.occLo_subst_ge d c b σ ws h
        have h1 := Clauses.occLo_subst_ge d c cs σ ws h
        try simp only [Item.up_var, dot_add] at *
        omega
    | .handle b (some r) cs, σ, ws, h => by
        simp only [Tm.subst, Tm.occLo, Tms.occLo, Clauses.occLo, Item.up, up_eq_upN, reduceCtorEq, ↓reduceIte, Nat.zero_add]
        have h0 := Tm.occLo_subst_ge d c b σ ws h
        have h1 := (by have := Tm.occLo_subst_ge d c r (upN (1) σ) (pad (1) ws) (upN_tok_ge h (1)); rw [dot_pad] at this; exact this)
        have h2 := Clauses.occLo_subst_ge d c cs σ ws h
        try simp only [Item.up_var, dot_add] at *
        omega
    | .select _ vs k cs, σ, ws, h => by
        simp only [Tm.subst, Tm.occLo, Tms.occLo, Clauses.occLo, Item.up, up_eq_upN, reduceCtorEq, ↓reduceIte, Nat.zero_add]
        have h0 := Tms.occLo_subst_ge d c vs σ ws h
        have h1 := Tm.occLo_subst_ge d c k σ ws h
        have h2 := Clauses.occLo_subst_ge d c cs σ ws h
        try simp only [Item.up_var, dot_add] at *
        omega

  theorem Tms.occLo_subst_ge (d c : Nat) : ∀ (ts : List Tm) (σ : Nat → Tm) (ws : List Nat),
      (∀ i, ws.getD i 0 ≤ (σ i).occLo (.tok d c)) →
      Tms.occLo (.tok d c) ts + dot (fun i => Tms.occLo (.var i) ts) ws ≤ Tms.occLo (.tok d c) (ts.map (·.subst σ))
    | [], σ, ws, h => by simp [Tms.occLo, dot_zero]
    | t :: ts, σ, ws, h => by
        simp only [List.map_cons, Tms.occLo]
        have h0 := Tm.occLo_subst_ge d c t σ ws h
        have h1 := Tms.occLo_subst_ge d c ts σ ws h
        try simp only [dot_add] at *
        omega

  theorem Clause.occLo_subst_ge (d c : Nat) : ∀ (cl : Clause) (σ : Nat → Tm) (ws : List Nat),
      (∀ i, ws.getD i 0 ≤ (σ i).occLo (.tok d c)) →
      cl.occLo (.tok d c) + dot (fun i => cl.occLo (.var i)) ws ≤ (cl.subst σ).occLo (.tok d c)
    | .mk _ ps none b, σ, ws, h => by
        simp only [Clause.subst, Clause.occLo, Item.up]
        have h0 := (by have := Tm.occLo_subst_ge d c b (upN (Pat.count ps) σ) (pad (Pat.count ps) ws) (upN_tok_ge h (Pat.count ps)); rw [dot_pad] at this; exact this)
        try simp only [Item.up_var, dot_add] at *
        omega
    | .mk _ ps (some g) b, σ, ws, h => by
        simp only [Clause.subst, Clause.occLo, Item.up]
        have h0 := (by have := Tm.occLo_subst_ge d c g (upN (Pat.count ps) σ) (pad (Pat.count ps) ws) (upN_tok_ge h (Pat.count ps)); rw [dot_pad] at this; exact this)
        have h1 := (by have := Tm.occLo_subst_ge d c b (upN (Pat.count ps) σ) (pad (Pat.count ps) ws) (upN_tok_ge h (Pat.count ps)); rw [dot_pad] at this; exact this)
        try simp only [Item.up_var, dot_add] at *
        omega

  theorem Clauses.occLo_subst_ge (d c : Nat) : ∀ (cs : List Clause) (σ : Nat → Tm) (ws : List Nat),
      (∀ i, ws.getD i 0 ≤ (σ i).occLo (.tok d c)) →
      Clauses.occLo (.tok d c) cs + dot (fun i => Clauses.occLo (.var i) cs) ws ≤ Clauses.occLo (.tok d c) (cs.map (·.subst σ))
    | [], σ, ws, h => by simp [Clauses.occLo, dot_zero]
    | cl :: cs, σ, ws, h => by
        simp only [List.map_cons, Clauses.occLo]
        have h0 := Clause.occLo_subst_ge d c cl σ ws h
        have h1 := Clauses.occLo_subst_ge d c cs σ ws h
        try simp only [dot_add] at *
        omega
end

/-! ## Counts of lists and parts -/

theorem Tms.occ_sum (a : Item) : ∀ bs : List Tm, (bs.map (·.occ a)).sum = Tms.occ a bs
  | [] => rfl
  | b :: bs => by simp only [List.map_cons, List.sum_cons, Tms.occ]; rw [Tms.occ_sum a bs]

theorem Tms.occLo_sum (a : Item) : ∀ bs : List Tm, (bs.map (·.occLo a)).sum = Tms.occLo a bs
  | [] => rfl
  | b :: bs => by simp only [List.map_cons, List.sum_cons, Tms.occLo]; rw [Tms.occLo_sum a bs]

theorem Tms.occ_mem_le {a : Item} {w : Tm} : ∀ {ws : List Tm}, w ∈ ws → w.occ a ≤ Tms.occ a ws
  | x :: ws, h => by
      simp only [Tms.occ]
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := Tms.occ_mem_le (a := a) h; omega

theorem Tms.occ_set_le {a : Item} {x y : Tm} {k : Nat} (hy : y.occ a ≤ x.occ a + k) :
    ∀ {fs : List Tm} {i : Nat}, fs[i]? = some x → Tms.occ a (fs.set i y) ≤ Tms.occ a fs + k
  | f :: fs, 0, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
      simp only [List.set_cons_zero, Tms.occ]; omega
  | f :: fs, i + 1, h => by
      simp only [List.getElem?_cons_succ] at h
      have := Tms.occ_set_le hy h
      simp only [List.set_cons_succ, Tms.occ]; omega

theorem Tms.occLo_set_ge {a : Item} {y : Tm} : ∀ {fs : List Tm} {i : Nat}, i < fs.length →
    y.occLo a ≤ Tms.occLo a (fs.set i y)
  | f :: fs, 0, _ => by simp only [List.set_cons_zero, Tms.occLo]; omega
  | f :: fs, i + 1, h => by
      have := Tms.occLo_set_ge (a := a) (y := y) (fs := fs) (i := i) (by simpa using h)
      simp only [List.set_cons_succ, Tms.occLo]; omega

/-- A part of a value holds no more than the value. -/
theorem Tm.getAt_occ_le {a : Item} : ∀ (π : List Nat) {w u : Tm}, w.getAt π = some u → u.occ a ≤ w.occ a
  | [], w, u, h => by simp [Tm.getAt] at h; subst h; exact Nat.le_refl _
  | i :: π, w, u, h => by
      cases w <;> simp [Tm.getAt] at h
      case con d args c fs =>
        cases hi : fs[i]? with
        | none => simp [hi] at h
        | some x =>
            simp [hi] at h
            have h1 := Tm.getAt_occ_le (a := a) π h
            have h2 := Tms.occ_mem_le (a := a) (List.mem_of_getElem? hi)
            simp only [Tm.occ]; omega

/-- A value with a part replaced holds no more than it and the new part. -/
theorem Tm.setAt_occ_le {a : Item} : ∀ (π : List Nat) {w v w' : Tm}, w.setAt π v = some w' →
    w'.occ a ≤ w.occ a + v.occ a
  | [], w, v, w', h => by simp [Tm.setAt] at h; subst h; omega
  | i :: π, w, v, w', h => by
      cases w <;> simp [Tm.setAt] at h
      case con d args c fs =>
        cases hi : fs[i]? with
        | none => simp [hi] at h
        | some x =>
            simp only [hi, Option.map_eq_some_iff] at h
            obtain ⟨y, hy, rfl⟩ := h
            have := Tms.occ_set_le (Tm.setAt_occ_le (a := a) π hy) hi
            simp only [Tm.occ]; omega

/-- A value with a part replaced holds the new part. -/
theorem Tm.setAt_occLo_ge {a : Item} : ∀ (π : List Nat) {w v w' : Tm}, w.setAt π v = some w' →
    v.occLo a ≤ w'.occLo a
  | [], w, v, w', h => by simp [Tm.setAt] at h; subst h; exact Nat.le_refl _
  | i :: π, w, v, w', h => by
      cases w <;> simp [Tm.setAt] at h
      case con d args c fs =>
        cases hi : fs[i]? with
        | none => simp [hi] at h
        | some x =>
            simp only [hi, Option.map_eq_some_iff] at h
            obtain ⟨y, hy, rfl⟩ := h
            have h1 := Tm.setAt_occLo_ge (a := a) π hy
            have h2 := Tms.occLo_set_ge (a := a) (y := y) (List.getElem?_eq_some_iff.mp hi).1
            simp only [Tm.occLo]; omega

mutual
  /-- What a pattern takes from a value holds no more than the value. -/
  theorem Pat.take_occ_le (a : Item) : ∀ (p : Pat) (v : Tm) (bs : List Tm), p.take v = some bs →
      Tms.occ a bs ≤ v.occ a
    | .bind, v, bs, h => by
        simp only [Pat.take, Option.some.injEq] at h; subst h; simp [Tms.occ]
    | .wild, _, bs, h => by
        simp only [Pat.take, Option.some.injEq] at h; subst h; simp [Tms.occ]
    | .int _ _, _, bs, h => by simp only [Pat.take] at h; split at h <;> cases h; simp [Tms.occ]
    | .bool _, _, bs, h => by simp only [Pat.take] at h; split at h <;> cases h; simp [Tms.occ]
    | .text _, _, bs, h => by simp only [Pat.take] at h; split at h <;> cases h; simp [Tms.occ]
    | .narrow _, v, bs, h => by obtain rfl := Pat.take_narrow h; simp [Tms.occ]
    | .con d c ps, v, bs, h => by
        cases v with
        | con d' args c' fs =>
            simp only [Pat.take, Tm.conView] at h
            split at h
            · have := Pat.takeAll_occ_le a ps fs bs h
              simp only [Tm.occ]; omega
            · cases h
        | _ => simp [Pat.take, Tm.conView] at h

  theorem Pat.takeAll_occ_le (a : Item) : ∀ (ps : List Pat) (vs bs : List Tm),
      Pat.takeAll ps vs = some bs → Tms.occ a bs ≤ Tms.occ a vs
    | [], [], bs, h => by simp only [Pat.takeAll, Option.some.injEq] at h; subst h; simp [Tms.occ]
    | p :: ps, v :: vs, bs, h => by
        simp only [Pat.takeAll] at h
        split at h
        · rename_i x y hx hy
          cases h
          have h1 := Pat.take_occ_le a p v x hx
          have h2 := Pat.takeAll_occ_le a ps vs y hy
          simp only [Tms.occ_append, Tms.occ]; omega
        · cases h
    | [], _ :: _, bs, h => by simp [Pat.takeAll] at h
    | _ :: _, [], bs, h => by simp [Pat.takeAll] at h
end

/-! ## Kinds bound the uses -/

theorem Kind.affine_or_linear {k : Kind} (h : ¬ k.dup) : k = .affine ∨ k = .linear := by
  cases k <;> simp_all [Kind.dup, Kind.rank]

/-- An owned variable is used at most once. -/
theorem UseOk.le_one {os Γ C j b} (h : UseOk os Γ C j b) (ho : Owned os Γ C (.var j)) :
    b.occ (.var j) ≤ 1 := by
  unfold UseOk at h
  split at h
  · exact h
  · omega
  · rename_i hc
    rcases ho with hf | ⟨A, hA, hd⟩
    · rw [hc] at hf; cases hf
    · obtain ⟨h1, h2⟩ := h A hA
      rcases Kind.affine_or_linear hd with e | e
      · exact h1 e
      · have := h2 e; omega

/-- A linear variable is used. -/
theorem UseOk.one_le {os Γ C j b} (h : UseOk os Γ C j b) (hl : LinOwned os Γ C (.var j))
    (hf : C.getD j none ≠ some false) : 1 ≤ b.occLo (.var j) := by
  unfold UseOk at h
  split at h
  · rename_i hc; exact absurd hc hf
  · omega
  · rename_i hc
    rcases hl with hf' | ⟨A, hA, hk⟩
    · rw [hc] at hf'; cases hf'
    · have := (h A hA).2 hk; omega

theorem consAll_occ_tok (bs : List Tm) (a : Item) (ha : a.IsTok) (i : Nat) :
    (Nib.consAll bs .var i).occ a = (bs.map (·.occ a)).getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases hb : bs[i]? with
  | some w => rw [consAll_lt bs _ i w hb]; rfl
  | none =>
      rw [consAll_ge bs _ i (by simpa using hb)]
      cases a with
      | var j => exact absurd ha id
      | tok d c => simp [Tm.occ]

theorem consAll_occLo_tok (bs : List Tm) (a : Item) (ha : a.IsTok) (i : Nat) :
    (Nib.consAll bs .var i).occLo a = (bs.map (·.occLo a)).getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases hb : bs[i]? with
  | some w => rw [consAll_lt bs _ i w hb]; rfl
  | none =>
      rw [consAll_ge bs _ i (by simpa using hb)]
      cases a with
      | var j => exact absurd ha id
      | tok d c => simp [Tm.occLo]

/-- Values put for variables bring an owned opaque value at most as often as
they hold it: a variable a value with it is put for is owned, so used at
most once. -/
theorem SubstLin.occ_le {os sg} {bs : List Tm} {Γ₁ : Ctx} {C₁ : Flags} {Γ : Ctx} {C : Flags} {b : Tm}
    {d c : Nat} (hσ : SubstLin os sg (Nib.consAll bs .var) Γ₁ C₁ Γ C)
    (hU : ∀ j, j < bs.length → UseOk os Γ₁ C₁ j b) (ha : Owned os Γ C (.tok d c)) :
    (b.subst (Nib.consAll bs .var)).occ (.tok d c) ≤ b.occ (.tok d c) + Tms.occ (.tok d c) bs := by
  have key := Tm.occ_subst_le d c b (Nib.consAll bs .var) (bs.map (·.occ (.tok d c)))
    (fun i => Nat.le_of_eq (consAll_occ_tok bs (.tok d c) trivial i))
  refine Nat.le_trans key (Nat.add_le_add_left ?_ _)
  rw [← Tms.occ_sum]
  apply dot_le_sum
  intro k hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_map] at hk
  cases hb : bs[k]? with
  | none => rw [hb] at hk; simp at hk
  | some w =>
      rw [hb] at hk
      have hk' : 0 < w.occ (.tok d c) := by simpa using hk
      refine (hU k (List.getElem?_eq_some_iff.mp hb).1).le_one ?_
      apply Classical.byContradiction
      intro hno
      have := (hσ k).2.1 hno _ ha
      rw [consAll_lt bs _ k w hb] at this
      simp only [Item.up_zero] at this
      omega

/-- Under strict checking values put for variables bring a linear opaque
value at least as often as they hold it: a variable a value with it is put
for is linear, so used. -/
theorem SubstLin.occLo_ge {os sg} {bs : List Tm} {Γ₁ : Ctx} {C₁ : Flags} {Γ : Ctx} {C : Flags} {b : Tm}
    {d c : Nat} (hst : os.strict = true) (hσ : SubstLin os sg (Nib.consAll bs .var) Γ₁ C₁ Γ C)
    (hU : ∀ j, j < bs.length → UseOk os Γ₁ C₁ j b)
    (hfl : ∀ j w, bs[j]? = some w → C₁.getD j none = some false → NoLin os Γ C w)
    (ha : LinOwned os Γ C (.tok d c)) :
    b.occLo (.tok d c) + Tms.occLo (.tok d c) bs ≤ (b.subst (Nib.consAll bs .var)).occLo (.tok d c) := by
  have key := Tm.occLo_subst_ge d c b (Nib.consAll bs .var) (bs.map (·.occLo (.tok d c)))
    (fun i => Nat.le_of_eq (consAll_occLo_tok bs (.tok d c) trivial i).symm)
  refine Nat.le_trans (Nat.add_le_add_left ?_ _) key
  rw [← Tms.occLo_sum]
  apply sum_le_dot
  intro k hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_map] at hk
  cases hb : bs[k]? with
  | none => rw [hb] at hk; simp at hk
  | some w =>
      rw [hb] at hk
      have hk' : 0 < w.occ (.tok d c) := by
        have h1 : 0 < w.occLo (.tok d c) := by simpa using hk
        have := Tm.occLo_le_occ w (.tok d c); omega
      have hff : C₁.getD k none ≠ some false := by
        intro hf
        have := hfl k w hb hf _ ha
        simp only [Item.up_zero] at this; omega
      refine (hU k (List.getElem?_eq_some_iff.mp hb).1).one_le ?_ hff
      apply Classical.byContradiction
      intro hno
      have := (hσ k).2.2.2 hst hno _ ha
      rw [consAll_lt bs _ k w hb] at this
      simp only [Item.up_zero] at this
      omega

theorem FrameRel.occ_unit {F F' : Frame} (h : FrameRel F F') (a : Item) :
    (F'.plug .unit).occ a = (F.plug .unit).occ a := by
  rcases h with rfl | ⟨d, n, T, ρ, rfl, rfl⟩
  · rfl
  · simp [Frame.plug, Tm.occ]

theorem FrameRel.occLo_unit {F F' : Frame} (h : FrameRel F F') (a : Item) :
    (F'.plug .unit).occLo a = (F.plug .unit).occLo a := by
  rcases h with rfl | ⟨d, n, T, ρ, rfl, rfl⟩
  · rfl
  · simp [Frame.plug, Tm.occLo]

theorem FrameRel.depth {F F' : Frame} (h : FrameRel F F') : F'.depth = F.depth := by
  rcases h with rfl | ⟨d, n, T, ρ, rfl, rfl⟩ <;> rfl


/-! ## T3: a linear value is lost only by use -/

mutual
  /-- The pattern names a constructor of the declaration `d`: it takes a
  value of `d` apart. -/
  def Pat.names (d : Nat) : Pat → Prop
    | .con d' _ ps => d' = d ∨ Pats.names d ps
    | _ => False

  def Pats.names (d : Nat) : List Pat → Prop
    | [] => False
    | p :: ps => p.names d ∨ Pats.names d ps
end

theorem Pats.names_append (d : Nat) : ∀ (xs ys : List Pat),
    Pats.names d (xs ++ ys) ↔ Pats.names d xs ∨ Pats.names d ys
  | [], ys => by simp [Pats.names]
  | x :: xs, ys => by
      simp only [List.cons_append, Pats.names, Pats.names_append d xs ys, or_assoc]

/-- The step is an arm that takes the operation's values with a pattern
naming a constructor of `d`: a use of a value of `d`. -/
inductive Opens (d : Nat) : Tm → Prop where
  | arm {e vs k ps g b cs bs} : Pats.names d ps → Pat.takeAll ps (vs ++ [k]) = some bs →
      Opens d (.select e vs k (.mk e ps g b :: cs))
  | frame {F : Frame} {t} : Opens d t → Opens d (F.plug t)

theorem Tm.lit_occLo {v : Tm} {l : Lit} (h : v.lit = some l) (a : Item) : v.occLo a = 0 := by
  cases v <;> simp [Tm.lit, Tm.occLo] at h ⊢

mutual
  /-- Under strict checking, what a pattern takes from a value holds the
  linear opaque values the value holds, unless the pattern names their
  declaration: `_` takes only what is not linear. -/
  theorem PatKeep.take_occLo {os sg} (ho : OwnSigOk os sg) (hst : os.strict = true) {Γ C} {dt ct : Nat}
      (ha : LinOwned os Γ C (.tok dt ct)) {p A v bs} (hp : PatKeep os sg p A)
      (ht : HasType sg Γ v A []) (hv : Value v) (hl : Lin os sg Γ C v) (hn : ¬ p.names dt)
      (h : p.take v = some bs) : v.occLo (.tok dt ct) ≤ Tms.occLo (.tok dt ct) bs := by
    match hp with
    | .bind => cases h; simp [Tms.occLo]
    | .wild hk =>
        cases h
        have h0 := hv.noLin ho hst ht hk hl _ ha
        have := Tm.occLo_le_occ v (.tok dt ct)
        simp only [Item.up_zero] at h0
        simp only [Tms.occLo]; omega
    | .int =>
        simp only [Pat.take] at h; split at h <;> cases h
        rename_i hlit; rw [Tm.lit_occLo hlit]; exact Nat.zero_le _
    | .bool =>
        simp only [Pat.take] at h; split at h <;> cases h
        rename_i hlit; rw [Tm.lit_occLo hlit]; exact Nat.zero_le _
    | .text =>
        simp only [Pat.take] at h; split at h <;> cases h
        rename_i hlit; rw [Tm.lit_occLo hlit]; exact Nat.zero_le _
    | .narrow => obtain rfl := Pat.take_narrow h; simp [Tms.occLo]
    | .con hh hd hc hps =>
        cases hv with
        | con hfs =>
            simp only [Pat.take, Tm.conView] at h
            split at h
            · rename_i hcc
              obtain ⟨rfl, rfl⟩ := hcc
              obtain rfl := hh.value ht rfl
              obtain ⟨H, ρ0, ⟨cs', F', hH, hd', hc', hf⟩, -, hch⟩ := ht.head
              cases hH
              rw [hd] at hd'; cases hd'
              rw [hc] at hc'; cases hc'
              simp only [Pat.names, not_or] at hn
              cases hl with
              | con hls _ _ _ =>
                  have := PatsKeep.takeAll_occLo ho hst ha hps hf hfs hls hn.2 h
                  simp only [Tm.occLo]
                  rw [if_neg, Nat.zero_add]
                  · exact this
                  · intro e; injection e with h1 _
                    first | exact hn.1 h1 | exact hn.1 h1.symm
            · cases h
        | _ => simp [Pat.take, Tm.conView] at h

  theorem PatsKeep.takeAll_occLo {os sg} (ho : OwnSigOk os sg) (hst : os.strict = true) {Γ C}
      {dt ct : Nat} (ha : LinOwned os Γ C (.tok dt ct)) {ps As vs bs ρ} (hps : PatsKeep os sg ps As)
      (hts : HasTypes sg Γ vs As ρ) (hv : ∀ v ∈ vs, Value v) (hls : Lins os sg Γ C vs)
      (hn : ¬ Pats.names dt ps) (h : Pat.takeAll ps vs = some bs) :
      Tms.occLo (.tok dt ct) vs ≤ Tms.occLo (.tok dt ct) bs := by
    match hps, hts with
    | .nil, .nil => simp [Pat.takeAll] at h; subst h; exact Nat.le_refl _
    | .cons hp hps', .cons ht hts' =>
        simp only [Pat.takeAll] at h
        split at h
        · rename_i x y hx hy
          cases h
          have hxv := hv _ List.mem_cons_self
          simp only [Pats.names, not_or] at hn
          cases hls with
          | cons hl1 hls' =>
              have h1 := PatKeep.take_occLo ho hst ha hp (hxv.pure ht) hxv hl1 hn.1 hx
              have h2 := PatsKeep.takeAll_occLo ho hst ha hps' hts'
                (fun x hm => hv x (List.mem_cons_of_mem _ hm)) hls' hn.2 hy
              simp only [Tms.occLo, Tms.occLo_append]; omega
        · cases h
end

theorem Tms.occLo_le_of_others {a : Item} {v : Tm} : ∀ {fs : List Tm} {i : Nat}, fs[i]? = some v →
    (∀ (j : Nat) w, fs[j]? = some w → j ≠ i → w.occLo a = 0) → Tms.occLo a fs ≤ v.occLo a
  | f :: fs, 0, h, hz => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
      have : Tms.occLo a fs = 0 := by
        have hall : ∀ w ∈ fs, w.occLo a = 0 := fun w hw => by
          obtain ⟨j, hj, e⟩ := List.getElem_of_mem hw
          exact hz (j + 1) w (by simpa using List.getElem?_eq_some_iff.mpr ⟨hj, e⟩) (by omega)
        clear hz
        induction fs with
        | nil => rfl
        | cons x xs ih =>
            simp only [Tms.occLo]
            rw [hall x List.mem_cons_self, ih (fun w hw => hall w (List.mem_cons_of_mem _ hw))]
      simp only [Tms.occLo]; omega
  | f :: fs, i + 1, h, hz => by
      simp only [List.getElem?_cons_succ] at h
      have h0 := hz 0 f (by simp) (by omega)
      have := Tms.occLo_le_of_others (a := a) h (fun j w hw hj => hz (j + 1) w (by simpa using hw) (by omega))
      simp only [Tms.occLo]; omega

/-- Under strict checking what a `var` holds is not linear: no linear opaque
value. -/
theorem scope_init_zero {os sg} (ho : OwnSigOk os sg) (hst : os.strict = true) {Γ C A i b X ρ}
    {d c : Nat} (hi : Value i)
    (h : HasType sg Γ (.scope A i b) X ρ) (hl : Lin os sg Γ C (.scope A i b))
    (ha : LinOwned os Γ C (.tok d c)) : i.occ (.tok d c) = 0 := by
  obtain ⟨B, ρ0, ⟨ρi, ρb, ht, -, -, -, -, -⟩, -, -⟩ := h.head
  cases hl with
  | scope hiL hk _ _ _ _ => simpa using hi.noLin ho hst ht hk hiL _ ha

theorem Tm.occLo_zero_of_occ {t : Tm} {a : Item} (h : t.occ a = 0) : t.occLo a = 0 := by
  have := Tm.occLo_le_occ t a; omega

theorem Clauses.occLo_zero_of_occ {cs : List Clause} {a : Item} (h : Clauses.occ a cs = 0) :
    Clauses.occLo a cs = 0 := by
  have := Clauses.occLo_le_occ cs a; omega

/-- Under strict checking a step does not lower the count of a linear opaque
value, unless it is an arm that takes a value of its declaration apart. -/
theorem occLo_step_ge {os sg} (ho : OwnSigOk os sg) (hb : Builtins sg) (hsig : SigOk sg)
    (hd : DefsOk sg) (hdl : DefsLin os sg) (hst : os.strict = true) {d c : Nat}
    (ha : os.token d ∧ os.dataKind d = .linear) {t t'} (hs : Step sg t t') :
    ∀ {Γ C X ρ}, PlaceCtx os Γ C → HasType sg Γ t X ρ → Lin os sg Γ C t →
      t.occLo (.tok d c) ≤ t'.occLo (.tok d c) ∨ Opens d t := by
  have hao : ∀ Γ C, Owned os Γ C (.tok d c) := fun Γ C =>
    LinOwned.owned (Γ := Γ) (C := C) (a := .tok d c) ha
  induction hs with
  | @beta κ ps b vs hv hlen =>
      intro Γ C X ρ hpc h hl
      left
      obtain ⟨A, ρ0, ⟨κ', ps', ρf, ρa, ρl, hf, hat, rfl⟩, -, -⟩ := h.head
      rcases hf with hf | hf
      · obtain ⟨A', ρ1, ⟨rfl, B, ρl', rfl, -⟩, _, hfs⟩ := hf.head
        obtain ⟨f1, -, -⟩ := hfs.fn
        have hbL : Lins os sg Γ C vs ∧
            ∀ j, j < ps.length → UseOk os (ps ++ Γ) (Flags.byType ps ++ C) j b := by
          cases hl with
          | app hf' ha' _ => cases hf' with | lam _ hu _ _ => exact ⟨ha', hu⟩
          | block _ hu ha' _ => exact ⟨ha', hu⟩
        obtain ⟨hσL, -⟩ := subst_vals ho hpc hbL.1 hv hat f1
        have := hσL.occLo_ge (b := b) (c := c) hst (fun j hj => hbL.2 j (by omega))
          (fun j w hw hf => by
            have hj := (List.getElem?_eq_some_iff.mp hw).1
            rw [getD_byType_lt (by omega)] at hf; cases hf) ha
        simp only [Tm.occLo, Item.up]; omega
      · obtain ⟨A', ρ1, ⟨rfl, B, ρl', rfl, -⟩, _, hfs⟩ := hf.head
        exact hfs.fn_lfn.elim
  | @lbeta ps b vs hv hlen =>
      intro Γ C X ρ hpc h hl
      left
      obtain ⟨A, ρ0, ⟨κ', ps', ρf, ρa, ρl, hf, hat, rfl⟩, -, -⟩ := h.head
      rcases hf with hf | hf
      · obtain ⟨A', ρ1, ⟨rfl, B, ρl', rfl, -⟩, _, hfs⟩ := hf.head
        exact hfs.lfn_fn.elim
      · obtain ⟨A', ρ1, ⟨rfl, B, ρl', rfl, -⟩, _, hfs⟩ := hf.head
        obtain ⟨e1, -, -⟩ := hfs.lfn
        have hbL : Lins os sg Γ C vs ∧
            ∀ j, j < ps.length → UseOk os (ps ++ Γ) (Flags.byType ps ++ C) j b := by
          cases hl with
          | app hf' ha' _ => cases hf' with | llam _ hu _ => exact ⟨ha', hu⟩
          | lblock _ hu ha' _ => exact ⟨ha', hu⟩
        obtain ⟨hσL, -⟩ := subst_vals ho hpc hbL.1 hv hat (by rw [e1]; exact FitsStars.refl _)
        have := hσL.occLo_ge (b := b) (c := c) hst (fun j hj => hbL.2 j (by omega))
          (fun j w hw hf => by
            have hj := (List.getElem?_eq_some_iff.mp hw).1
            rw [getD_byType_lt (by omega)] at hf; cases hf) ha
        simp only [Tm.occLo, Item.up]; omega
  | budget => intro Γ C X ρ _ _ _; exact .inl (by simp [Tm.occLo, Tms.occLo])
  | budgetDrop => intro Γ C X ρ _ _ _; exact .inl (by simp [Tm.occLo, Tms.occLo])
  | arith => intro Γ C X ρ _ _ _; exact .inl (by simp [Tm.occLo, Tms.occLo])
  | decArith => intro Γ C X ρ _ _ _; exact .inl (by simp [Tm.occLo, Tms.occLo])
  | floatArith => intro Γ C X ρ _ _ _; exact .inl (by simp [Tm.occLo, Tms.occLo])
  | float32Arith => intro Γ C X ρ _ _ _; exact .inl (by simp [Tm.occLo, Tms.occLo])
  | arithFault => intro Γ C X ρ _ _ _; exact .inl (by simp [Tm.occLo, Tms.occLo])
  | decFault => intro Γ C X ρ _ _ _; exact .inl (by simp [Tm.occLo, Tms.occLo])
  | floatFault => intro Γ C X ρ _ _ _; exact .inl (by simp [Tm.occLo, Tms.occLo])
  | float32Fault => intro Γ C X ρ _ _ _; exact .inl (by simp [Tm.occLo, Tms.occLo])
  | toDecimal => intro Γ C X ρ _ _ _; exact .inl (by simp [Tm.occLo, Tms.occLo])
  | concat => intro Γ C X ρ _ _ _; exact .inl (by simp [Tm.occLo, Tms.occLo])
  | reborrow => intro Γ C X ρ _ _ _; exact .inl (by simp [Tm.occLo, Tms.occLo])
  | reborrowMut => intro Γ C X ρ _ _ _; exact .inl (by simp [Tm.occLo, Tms.occLo])
  | @vcall d' ps T ρ0 b i o vs w hdef hrun hbv hw =>
      intro Γ C X ρ _ h hl
      left
      cases hl with
      | app hp hla _ =>
          obtain ⟨ps', A, ρl, ρa, hty, hat, hs, hx, hok⟩ := prim_call h
          simp only [Prim.ty, Ty.fn.injEq] at hty
          obtain ⟨-, rfl, rfl, rfl⟩ := hty
          have hz : Tms.occ (.tok d c) vs = 0 := by
            apply Tms.occ_eq_zero
            intro u hu
            obtain ⟨B, ρ', hB, hut⟩ := hat.mem hu
            have hnl : B.kind os ≠ .linear := by
              cases hp with | prim hp => exact (hp hst).2.2.2.2 d' _ rfl B hB
            simpa using (hbv u hu).value.noLin ho hst hut hnl (hla.mem hu) _
              (show LinOwned os Γ C (.tok d c) from ha)
          have := Tms.occLo_le_occ vs (.tok d c)
          simp only [Tm.occLo]; omega
  | more => intro Γ C X ρ _ _ _; exact .inl (by simp [Tm.occLo, Tms.occLo])
  | unbounded => intro Γ C X ρ _ _ _; exact .inl (by simp [Tm.occLo, Tms.occLo])
  | iteT => intro Γ C X ρ _ _ _; exact .inl (by simp only [Tm.occLo]; omega)
  | iteF => intro Γ C X ρ _ _ _; exact .inl (by simp only [Tm.occLo]; omega)
  | @exit A i v hi hv =>
      intro Γ C X ρ _ h hl
      have h0 := Tm.occLo_zero_of_occ (scope_init_zero ho hst hi h hl (show LinOwned os Γ C (.tok d c) from ha))
      exact .inl (by simp only [Tm.lower, Tm.occLo_ren_tok, Tm.occLo, Item.up, h0]; omega)
  | @get A i E hi hE =>
      intro Γ C X ρ _ _ _
      left
      simp only [Tm.occLo, Item.up]
      rw [plug_occLo _ E (i.ren _), plug_occLo _ E (Tm.get _)]
      simp only [Item.up, Tm.occLo, reduceCtorEq, ↓reduceIte]; omega
  | @set A i E v hi hE hv =>
      intro Γ C X ρ _ h hl
      have h0 := Tm.occLo_zero_of_occ (scope_init_zero ho hst hi h hl (show LinOwned os Γ C (.tok d c) from ha))
      left
      simp only [Tm.occLo, Item.up]
      rw [plug_occLo _ E (Tm.set _ _)]
      simp only [Tm.lower, Tm.occLo_ren_tok, Tm.occLo, Item.up, reduceCtorEq, ↓reduceIte, h0]; omega
  | ref => intro Γ C X ρ _ _ _; exact .inl (by simp [Tm.occLo])
  | untag => intro Γ C X ρ _ _ _; exact .inl (by simp [Tm.occLo])
  | @proj i d' args c' fs v hvs hi =>
      intro Γ C X ρ _ _ hl
      left
      cases hl with
      | proj hc hp =>
          obtain ⟨d1, args1, F, ρ1, h1, hF, hk, hsib⟩ := hp hst
          obtain ⟨c1, fs1, cs, F', e, hfs, hd1, hc1, hf⟩ := (Value.con hvs).data_inv h1
          cases e
          rw [hF] at hd1; cases hd1
          have hF' : F' = F := by simpa using List.mem_of_getElem? hc1
          subst hF'
          cases hc with
          | con hls _ _ _ =>
              have hne : Item.tok d c ≠ .tok d' c' := by
                intro e; cases e; exact hk ha.2
              have hz : ∀ (j : Nat) u, fs[j]? = some u → j ≠ i → u.occLo (.tok d c) = 0 := by
                intro j u hu hji
                have hjlt := (List.getElem?_eq_some_iff.mp hu).1
                have hjF : j < F'.length := by
                  have := hf.length; simp only [fieldsOf, List.length_map] at this; omega
                obtain ⟨ρu, hut⟩ := hf.get hu (B := (F'[j]).inst (instOf args []))
                  (by rw [fieldsOf, List.getElem?_map, List.getElem?_eq_getElem hjF]; rfl)
                have hum := List.mem_of_getElem? hu
                apply Tm.occLo_zero_of_occ
                simpa using (hvs u hum).noLin ho hst hut
                  (hsib j _ hji (List.getElem?_eq_getElem hjF)) (hls.mem hum) _
                  (show LinOwned os Γ C (.tok d c) from ha)
              have := Tms.occLo_le_of_others hi hz
              simp only [Tm.occLo, if_neg hne]; omega
  | @ret v r cls hv =>
      intro Γ C X ρ hpc _ hl
      left
      cases hl with
      | handleRet hbL hbt hr hU _ _ _ hc =>
          obtain ⟨hσL, -⟩ := subst_vals ho hpc (.cons hbL .nil) (by simpa using hv) (.cons hbt .nil)
            (FitsStars.refl _)
          have := hσL.occLo_ge (b := r) (c := c) hst (fun j hj => by
            have : j = 0 := by simpa using hj
            subst this; exact hU) (fun j w hw hf => by
              have hj : j = 0 := by
                have := (List.getElem?_eq_some_iff.mp hw).1; simpa using this
              subst hj; cases hf) ha
          have h4 := Clauses.occLo_zero_of_occ (LinClauses.occ_zero hc (hao Γ C))
          simp only [Tm.occLo, Tms.occLo, Item.up, h4] at this ⊢; omega
  | noRet =>
      intro Γ C X ρ _ _ hl
      cases hl with
      | handle _ _ hc =>
          have h4 := Clauses.occLo_zero_of_occ (LinClauses.occ_zero hc (hao Γ C))
          exact .inl (by simp only [Tm.occLo, h4]; omega)
  | @capture E e vs ret cls ps R hE hv hno hin he =>
      intro Γ C X ρ hpc h hl
      left
      have hEu : plug (renE Nat.succ E) .unit = (plug E .unit).ren Nat.succ := by
        rw [plug_ren, Tm.ren]
      have h1 : (plug (renE Nat.succ E) (.var (depth E))).occLo (.tok d c) =
          (plug E .unit).occLo (.tok d c) := by
        rw [plug_occLo, hEu, Tm.occLo_ren_tok]; simp [Item.up, Tm.occLo]
      have h2 : Tms.occLo (.tok d c) (vs.map (Tm.lower (depth E))) = Tms.occLo (.tok d c) vs :=
        Tms.occLo_ren_tok d c vs _
      have h3 : (plug E (.perform e vs)).occLo (.tok d c) =
          (plug E .unit).occLo (.tok d c) + Tms.occLo (.tok d c) vs := by
        rw [plug_occLo]; simp [Item.up, Tm.occLo]
      cases ret with
      | none =>
          simp only [captured, Tm.occLo, Item.up, renRet, h1, h2, h3, Clauses.occLo_ren_tok]; omega
      | some r =>
          simp only [captured, Tm.occLo, Item.up, renRet, h1, h2, h3, Clauses.occLo_ren_tok,
            Tm.occLo_ren_tok]; omega
  | @selSkip e vs k c0 cs hne =>
      intro Γ C X ρ _ _ hl
      cases hl with
      | select _ _ _ _ _ _ _ hc =>
          have h0 := (hc c0 List.mem_cons_self).occ_zero (hao Γ C)
          have := Clause.occLo_le_occ c0 (.tok d c)
          exact .inl (by simp only [Tm.occLo, Clauses.occLo]; omega)
  | @selArm e vs k ps b cs bs htake =>
      intro Γ C X ρ hpc _ hl
      by_cases hnm : Pats.names d ps
      · exact .inr (.arm hnm htake)
      left
      cases hl with
      | @select _ _ _ _ _ _ R kb _ _ hvsL hk hkb hU hω hωL ht hc =>
          subst hk
          obtain ⟨T0, ρ0, ⟨ps0, R0, ρv, ρk, he, -, -, hvv, hvsT, hkv, hkt, -, -⟩, hs, hx⟩ := ht.head
          obtain ⟨A', ρ', ⟨-, B', ρl, hfn, -⟩, -, hch⟩ := hkt.head
          subst hfn
          obtain ⟨hR, -, -⟩ := hch.lfn
          cases hR
          have hkt' := llam_retype hkt hx (by intro h; cases h) hs
          have hcs := Clauses.occLo_zero_of_occ (LinClauses.occ_zero
            (fun c' m => hc c' (List.mem_cons_of_mem _ m)) (hao Γ C))
          have hc0 := (hc _ List.mem_cons_self).occ_zero (hao Γ C)
          cases hc _ List.mem_cons_self with
          | @mk _ _ _ _ _ pv pk _ _ _ _ _ _ _ he2 hp hkk _ hUb _ _ _ _ hstr =>
              rw [he] at he2; cases he2
              obtain ⟨hσL, -, hlen, hfl⟩ :=
                sel_bind ho hpc hω hωL hvsL hkb hU hvv hvsT hkt' hp hkk htake
              have hsub := hσL.occLo_ge (b := b) (c := c) hst (fun j hj => hUb j (by
                rw [← (LinClause.len hp hkk).1, ← hlen]; exact hj)) (hfl hst) ha
              have hlen' : pv.length = vs.length := by rw [hp.len, hvsT.length]
              obtain ⟨bsv, bsk, t1, t2, rfl⟩ := Pat.takeAll_append pv vs [pk] [_] bs hlen' htake
              rw [Pats.names_append, not_or] at hnm
              have hv1 := PatsKeep.takeAll_occLo ho hst (show LinOwned os Γ C (.tok d c) from ha)
                (hstr hst).1 (hvsT.pure hvv) hvv hvsL hnm.1 t1
              have hk1 : (Tm.llam [R] kb).occLo (.tok d c) ≤ Tms.occLo (.tok d c) bsk := by
                rcases hkk with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩
                · simp [Pat.takeAll, Pat.take] at t2; subst t2; simp [Tms.occLo]
                · have := hωL hst ((hstr hst).2 rfl) _ (show LinOwned os Γ C (.tok d c) from ha)
                  simp only [Item.up_zero] at this
                  rw [Tm.occLo_zero_of_occ this]; exact Nat.zero_le _
              simp only [Clause.occ, Item.up] at hc0
              have hb0 := Tm.occLo_zero_of_occ hc0
              simp only [Tm.occLo, Clauses.occLo, Clause.occLo, Item.up, Tms.occLo_append, hcs, hb0]
                at hsub hk1 ⊢
              omega
  | @selGuard e vs k ps g b cs bs htake =>
      intro Γ C X ρ hpc _ hl
      by_cases hnm : Pats.names d ps
      · exact .inr (.arm hnm htake)
      left
      cases hl with
      | @select _ _ _ _ _ _ R kb _ _ hvsL hk hkb hU hω hωL ht hc =>
          subst hk
          obtain ⟨T0, ρ0, ⟨ps0, R0, ρv, ρk, he, -, -, hvv, hvsT, hkv, hkt, -, -⟩, hs, hx⟩ := ht.head
          obtain ⟨A', ρ', ⟨-, B', ρl, hfn, -⟩, -, hch⟩ := hkt.head
          subst hfn
          obtain ⟨hR, -, -⟩ := hch.lfn
          cases hR
          have hkt' := llam_retype hkt hx (by intro h; cases h) hs
          have hcs := Clauses.occLo_zero_of_occ (LinClauses.occ_zero
            (fun c' m => hc c' (List.mem_cons_of_mem _ m)) (hao Γ C))
          have hc0 := (hc _ List.mem_cons_self).occ_zero (hao Γ C)
          cases hc _ List.mem_cons_self with
          | @mk _ _ _ _ _ pv pk _ _ _ _ _ _ _ he2 hp hkk _ hUb _ _ _ _ hstr =>
              rw [he] at he2; cases he2
              obtain ⟨hσL, -, hlen, hfl⟩ :=
                sel_bind ho hpc hω hωL hvsL hkb hU hvv hvsT hkt' hp hkk htake
              have hsub := hσL.occLo_ge (b := b) (c := c) hst (fun j hj => hUb j (by
                rw [← (LinClause.len hp hkk).1, ← hlen]; exact hj)) (hfl hst) ha
              have hlen' : pv.length = vs.length := by rw [hp.len, hvsT.length]
              obtain ⟨bsv, bsk, t1, t2, rfl⟩ := Pat.takeAll_append pv vs [pk] [_] bs hlen' htake
              rw [Pats.names_append, not_or] at hnm
              have hv1 := PatsKeep.takeAll_occLo ho hst (show LinOwned os Γ C (.tok d c) from ha)
                (hstr hst).1 (hvsT.pure hvv) hvv hvsL hnm.1 t1
              have hk1 : (Tm.llam [R] kb).occLo (.tok d c) ≤ Tms.occLo (.tok d c) bsk := by
                rcases hkk with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩
                · simp [Pat.takeAll, Pat.take] at t2; subst t2; simp [Tms.occLo]
                · have := hωL hst ((hstr hst).2 rfl) _ (show LinOwned os Γ C (.tok d c) from ha)
                  simp only [Item.up_zero] at this
                  rw [Tm.occLo_zero_of_occ this]; exact Nat.zero_le _
              simp only [Clause.occ, Item.up] at hc0
              have hg0 : g.occLo (.tok d c) = 0 := Tm.occLo_zero_of_occ (by omega)
              have hb0 : b.occLo (.tok d c) = 0 := Tm.occLo_zero_of_occ (by omega)
              simp only [Tm.occLo, Clauses.occLo, Clause.occLo, Item.up, Tms.occLo_append, hcs, hb0,
                hg0] at hsub hk1 ⊢
              omega
  | selNone => intro Γ C X ρ _ _ _; exact .inl (by simp [Tm.occLo, Tms.occLo, Clauses.occLo]; omega)
  | @field A i E j π d' args c' fs v hi hE hget hj =>
      intro Γ C X ρ _ _ _
      left
      simp only [Tm.occLo, Item.up]
      rw [plug_occLo _ E (v.ren _), plug_occLo _ E (Tm.field _ _)]
      simp only [Item.up, Tm.occLo]; omega
  | @write A i E π v i' hi hE hv hset =>
      intro Γ C X ρ _ h hl
      have h0 := Tm.occLo_zero_of_occ (scope_init_zero ho hst hi h hl (show LinOwned os Γ C (.tok d c) from ha))
      have := Tm.setAt_occLo_ge (a := .tok d c) π hset
      simp only [Tm.lower, Tm.occLo_ren_tok] at this
      left
      simp only [Tm.occLo, Item.up]
      rw [plug_occLo _ E (Tm.write _ _)]
      simp only [Tm.occLo, Item.up, h0]; omega
  | runVal => intro Γ C X ρ _ _ _; exact .inl (by simp [Tm.occLo])
  | runOut => intro Γ C X ρ _ _ _; exact .inl (by simp [Tm.occLo, Tms.occLo])
  | runDrop =>
      intro Γ C X ρ _ _ hl
      cases hl with | run _ hf => rw [hst] at hf; cases hf
  | @frame F F' t t' hF hn hst' ih =>
      intro Γ C X ρ hpc h hl
      have htv := hst'.not_value
      have htx := hst'.not_var
      obtain ⟨H, ρh, hth, -⟩ := F.replace htv h
      rcases ih (hpc.frame F hl) (F.unmask hth) (F.lin_inv htv htx hl) with ih | ih
      · left
        rw [Frame.occLo_plug F', Frame.occLo_plug F, (Frame.next_rel hn).occLo_unit]
        simp only [Item.up]; omega
      · exact .inr (.frame ih)

/-- T3: under strict checking, a program that passes the use check holds a
linear opaque value after any number of steps at least as often as before,
unless the run comes to an arm that takes a value of its declaration
apart. -/
theorem linear_kept {os sg} (ho : OwnSigOk os sg) (hb : Builtins sg) (hsig : SigOk sg)
    (hd : DefsOk sg) (hdl : DefsLin os sg) (hst : os.strict = true) {d c : Nat}
    (ha : os.token d ∧ os.dataKind d = .linear) {t t'} (hs : Steps sg t t') :
    ∀ {Γ C X ρ}, PlaceCtx os Γ C → HasType sg Γ t X ρ → Lin os sg Γ C t →
      t.occLo (.tok d c) ≤ t'.occLo (.tok d c) ∨ ∃ u, Steps sg t u ∧ Opens d u := by
  induction hs with
  | refl => intro Γ C X ρ _ _ _; exact .inl (Nat.le_refl _)
  | step s _ ih =>
      intro Γ C X ρ hpc h hl
      rcases occLo_step_ge ho hb hsig hd hdl hst ha s hpc h hl with h1 | h1
      · obtain ⟨P, hP, hl'⟩ := lin_preservation ho hb hsig hd hdl s hpc h hl
        rcases ih (hpc.append hP) ((preservation hb hsig hd s h).weak_end P) hl' with h2 | ⟨u, hu, ho'⟩
        · exact .inl (Nat.le_trans h1 h2)
        · exact .inr ⟨u, .step s hu, ho'⟩
      · exact .inr ⟨_, .refl, h1⟩

end Proto.Nib
