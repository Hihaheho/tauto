import Proto.Nib.Subst

/-!
# What a term borrows

`docs/design/ownership.md`「Borrows」. A term touches a place when it reads
it, writes it, borrows it, or names a variable whose value may borrow it.
`Tm.touch M m n t`: `t` touches the variable `n`, and with `m`, may write
through it. `M` says of each variable what naming it reaches (`Entry`).

`Tm.touch_subst`: what a term touches after a substitution, it touched
before, through the variables the substitution is for (`Sim`).
-/

namespace Proto.Nib

/-- What naming a variable reaches: nothing (`none`), what it borrows
shared (`some false`) or what it may write (`some true`); and, for a
continuation, what its frames touch (`fp`, counted from the variable after
it). -/
structure Entry where
  mode : Option Bool
  fp : Bool → Nat → Prop

/-- A variable whose value borrows nothing. -/
def Entry.plain : Entry := ⟨none, fun _ _ => False⟩

abbrev MCtx := List Entry

/-- Under `k` binders whose variables borrow nothing. -/
def padM (k : Nat) (M : MCtx) : MCtx := List.replicate k Entry.plain ++ M

theorem padM_zero (M : MCtx) : padM 0 M = M := rfl

theorem padM_succ (k : Nat) (M : MCtx) : padM (k + 1) M = Entry.plain :: padM k M := by
  simp [padM, List.replicate_succ]

theorem padM_padM (a b : Nat) (M : MCtx) : padM a (padM b M) = padM (a + b) M := by
  simp only [padM, ← List.append_assoc, List.replicate_append_replicate]

theorem padM_get_lt {k i : Nat} (M : MCtx) (h : i < k) : (padM k M)[i]? = some Entry.plain := by
  simp [padM, List.getElem?_append_left, h]

theorem padM_get_ge (k j : Nat) (M : MCtx) : (padM k M)[j + k]? = M[j]? := by
  simp [padM, List.getElem?_append_right]

/-- What a reference to the variable `i` that may write (`c`) or only read
reaches: `i`, and what `i` stands for. -/
def Ref (M : MCtx) (c : Bool) (i : Nat) (m : Bool) (n : Nat) : Prop :=
  (m = true → c = true) ∧ (n = i ∨ ∃ e n', M[i]? = some e ∧ e.fp m n' ∧ n = n' + i + 1)

/-- The place a `get` or `:=` names. -/
def Tm.placeRef (M : MCtx) (c m : Bool) (n : Nat) : Tm → Prop
  | .var i => Ref M c i m n
  | _ => False

/-- A variable named as a value reaches what its value may borrow. -/
def VarTouch (M : MCtx) (i : Nat) (m : Bool) (n : Nat) : Prop :=
  ∃ e c, M[i]? = some e ∧ e.mode = some c ∧ Ref M c i m n

mutual
  /-- `t` touches the variable `n` of the variables around it; with `m`,
  it may write through it. -/
  def Tm.touch (M : MCtx) (m : Bool) (n : Nat) : Tm → Prop
    | .var i => VarTouch M i m n
    | .int _ _ => False
    | .bool _ => False
    | .unit => False
    | .text _ => False
    | .dec _ => False
    | .flt _ => False
    | .flt32 _ => False
    | .prim _ _ _ => False
    | .lam κ ps b => b.touch (padM ps.length M) m (n + ps.length)
    | .app f args => f.touch M m n ∨ Tms.touch M m n args
    | .ite c t f => c.touch M m n ∨ t.touch M m n ∨ f.touch M m n
    | .scope _ i b => i.touch M m n ∨ b.touch (padM 1 M) m (n + 1)
    | .llam ps b => b.touch (padM ps.length M) m (n + ps.length)
    | .get c => c.placeRef M false m n
    | .set c v => c.placeRef M true m n ∨ v.touch M m n
    | .brw i _ => Ref M false i m n
    | .mbrw i _ => Ref M true i m n
    | .field _ b => b.touch M m n
    | .write b v => b.touch M m n ∨ v.touch M m n
    | .ref _ _ _ => False
    | .tag _ t => t.touch M m n
    | .con _ _ _ fs => Tms.touch M m n fs
    | .proj _ t => t.touch M m n
    | .perform _ args => Tms.touch M m n args
    | .handle b none cs => b.touch M m n ∨ Clauses.touch M m n cs
    | .handle b (some r) cs => b.touch M m n ∨ r.touch (padM 1 M) m (n + 1) ∨ Clauses.touch M m n cs
    | .run _ _ _ _ b => b.touch M m n
    | .info _ _ b => b.touch M m n
    | .select _ vs k cs => Tms.touch M m n vs ∨ k.touch M m n ∨ Clauses.touch M m n cs

  def Tms.touch (M : MCtx) (m : Bool) (n : Nat) : List Tm → Prop
    | [] => False
    | t :: ts => t.touch M m n ∨ Tms.touch M m n ts

  def Clause.touch (M : MCtx) (m : Bool) (n : Nat) : Clause → Prop
    | .mk _ ps none b => b.touch (padM (Pat.count ps) M) m (n + Pat.count ps)
    | .mk _ ps (some g) b =>
        g.touch (padM (Pat.count ps) M) m (n + Pat.count ps) ∨
          b.touch (padM (Pat.count ps) M) m (n + Pat.count ps)

  def Clauses.touch (M : MCtx) (m : Bool) (n : Nat) : List Clause → Prop
    | [] => False
    | c :: cs => c.touch M m n ∨ Clauses.touch M m n cs
end

theorem Tms.touch_iff {M m n} : ∀ {ts : List Tm}, Tms.touch M m n ts ↔ ∃ t ∈ ts, t.touch M m n
  | [] => by simp [Tms.touch]
  | t :: ts => by simp [Tms.touch, Tms.touch_iff (ts := ts)]

theorem Clauses.touch_iff {M m n} : ∀ {cs : List Clause}, Clauses.touch M m n cs ↔ ∃ c ∈ cs, c.touch M m n
  | [] => by simp [Clauses.touch]
  | c :: cs => by simp [Clauses.touch, Clauses.touch_iff (cs := cs)]

/-! ## References under binders -/

theorem Ref_cons {e : Entry} {M : MCtx} {c : Bool} {j : Nat} {m : Bool} {n : Nat} :
    Ref (e :: M) c (j + 1) m n ↔ ∃ n0, n = n0 + 1 ∧ Ref M c j m n0 := by
  constructor
  · rintro ⟨hc, rfl | ⟨e', n', he, hf, rfl⟩⟩
    · exact ⟨j, rfl, hc, .inl rfl⟩
    · exact ⟨n' + j + 1, rfl, hc, .inr ⟨e', n', by simpa using he, hf, rfl⟩⟩
  · rintro ⟨n0, rfl, hc, rfl | ⟨e', n', he, hf, rfl⟩⟩
    · exact ⟨hc, .inl rfl⟩
    · exact ⟨hc, .inr ⟨e', n', by simpa using he, hf, rfl⟩⟩

theorem Ref_plain {M : MCtx} {c m : Bool} {n : Nat} (h : Ref (Entry.plain :: M) c 0 m n) : n = 0 := by
  rcases h with ⟨-, rfl | ⟨e', n', he, hf, -⟩⟩
  · rfl
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at he
    subst he; exact hf.elim

theorem VarTouch_cons {e : Entry} {M : MCtx} {j : Nat} {m : Bool} {n : Nat} :
    VarTouch (e :: M) (j + 1) m n ↔ ∃ n0, n = n0 + 1 ∧ VarTouch M j m n0 := by
  constructor
  · rintro ⟨e', c, he, hm, hr⟩
    obtain ⟨n0, rfl, hr'⟩ := Ref_cons.mp hr
    exact ⟨n0, rfl, e', c, by simpa using he, hm, hr'⟩
  · rintro ⟨n0, rfl, e', c, he, hm, hr⟩
    exact ⟨e', c, by simpa using he, hm, Ref_cons.mpr ⟨n0, rfl, hr⟩⟩

theorem VarTouch_plain {M : MCtx} {m : Bool} {n : Nat} : ¬ VarTouch (Entry.plain :: M) 0 m n := by
  rintro ⟨e', c, he, hm, -⟩
  simp only [List.getElem?_cons_zero, Option.some.injEq] at he
  subst he; cases hm

/-! ## What a substitution reaches -/

/-- `L` under `k` binders: a binder's variable stays, the others are `L`'s. -/
def shL (k : Nat) (L : Nat → Bool → Nat → Prop) (i : Nat) (m : Bool) (n : Nat) : Prop :=
  (i < k ∧ n = i) ∨ ∃ i0 n0, i = i0 + k ∧ n = n0 + k ∧ L i0 m n0

def shJ (k : Nat) (J : Bool → Nat → Prop) (m : Bool) (n : Nat) : Prop :=
  ∃ n0, n = n0 + k ∧ J m n0

theorem shL_down {k' k : Nat} {L : Nat → Bool → Nat → Prop} {i : Nat} {m : Bool} {n : Nat}
    (h : shL (k' + k) L i m (n + k')) : ∃ i0, i = i0 + k' ∧ shL k L i0 m n := by
  rcases h with ⟨hi, hn⟩ | ⟨i0, n0, rfl, hn, hl⟩
  · exact ⟨n, by omega, .inl ⟨by omega, rfl⟩⟩
  · exact ⟨i0 + k, by omega, .inr ⟨i0, n0, rfl, by omega, hl⟩⟩

theorem shJ_down {k' k : Nat} {J : Bool → Nat → Prop} {m : Bool} {n : Nat}
    (h : shJ (k' + k) J m (n + k')) : shJ k J m n := by
  obtain ⟨n0, hn, hj⟩ := h
  exact ⟨n0, by omega, hj⟩

theorem shL_zero {L : Nat → Bool → Nat → Prop} {i : Nat} {m : Bool} {n : Nat} :
    shL 0 L i m n ↔ L i m n := by
  constructor
  · rintro (⟨h, -⟩ | ⟨i0, n0, rfl, rfl, hl⟩)
    · omega
    · exact hl
  · exact fun h => .inr ⟨i, n, rfl, rfl, h⟩

theorem shJ_zero {J : Bool → Nat → Prop} {m : Bool} {n : Nat} : shJ 0 J m n ↔ J m n :=
  ⟨fun ⟨_, e, h⟩ => by cases e; exact h, fun h => ⟨n, rfl, h⟩⟩

/-- What `σ` puts for a variable reaches (in `M2`) only what `J` allows
or what the variable reached (in `M1`), as `L` links them. -/
structure Sim (L : Nat → Bool → Nat → Prop) (J : Bool → Nat → Prop) (σ : Nat → Tm)
    (M1 M2 : MCtx) : Prop where
  val : ∀ i m n, (σ i).touch M2 m n → J m n ∨ ∃ i', VarTouch M1 i m i' ∧ L i' m n
  plc : ∀ i c m n, (σ i).placeRef M2 c m n → J m n ∨ ∃ i', Ref M1 c i m i' ∧ L i' m n

/-- `Sim` under any number of binders. -/
def SimAll (L : Nat → Bool → Nat → Prop) (J : Bool → Nat → Prop) (σ : Nat → Tm)
    (M1 M2 : MCtx) : Prop :=
  ∀ k, Sim (shL k L) (shJ k J) (upN k σ) (padM k M1) (padM k M2)

theorem upN_upN (σ : Nat → Tm) : ∀ a b, upN a (upN b σ) = upN (a + b) σ
  | 0, b => by simp [upN]
  | a + 1, b => by
      have : a + 1 + b = (a + b) + 1 := by omega
      rw [this]; simp only [upN]; rw [upN_upN σ a b]

theorem up_eq_upN1 (σ : Nat → Tm) : up σ = upN 1 σ := rfl

theorem Tm.placeRef_subst {M : MCtx} {c m : Bool} {n : Nat} {τ : Nat → Tm} {t : Tm}
    (h : (t.subst τ).placeRef M c m n) : ∃ i, t = .var i ∧ (τ i).placeRef M c m n := by
  cases t with
  | var i => exact ⟨i, rfl, by simpa [Tm.subst] using h⟩
  | brw j π =>
      simp only [Tm.subst] at h
      cases hj : τ j <;> simp [hj, Tm.brwAt, Tm.placeRef] at h
  | mbrw j π =>
      simp only [Tm.subst] at h
      cases hj : τ j <;> simp [hj, Tm.mbrwAt, Tm.placeRef] at h
  | handle b r cs => cases r <;> simp [Tm.subst, Tm.placeRef] at h
  | _ => simp [Tm.subst, Tm.placeRef] at h

theorem Tm.brwAt_touch {M : MCtx} {m : Bool} {n : Nat} {u : Tm} {π : List Nat}
    (h : (u.brwAt π).touch M m n) : u.placeRef M false m n := by
  cases u <;> simp [Tm.brwAt, Tm.touch, Tm.placeRef] at h ⊢
  exact h

theorem Tm.mbrwAt_touch {M : MCtx} {m : Bool} {n : Nat} {u : Tm} {π : List Nat}
    (h : (u.mbrwAt π).touch M m n) : u.placeRef M true m n := by
  cases u <;> simp [Tm.mbrwAt, Tm.touch, Tm.placeRef] at h ⊢
  exact h

mutual
  /-- What a term touches after a substitution, it touched before. -/
  theorem Tm.touch_subst {L : Nat → Bool → Nat → Prop} {J : Bool → Nat → Prop} {σ : Nat → Tm}
      {M1 M2 : MCtx} (H : SimAll L J σ M1 M2) : ∀ (t : Tm) (k : Nat) (m : Bool) (n : Nat),
      (t.subst (upN k σ)).touch (padM k M2) m n →
      shJ k J m n ∨ ∃ i, t.touch (padM k M1) m i ∧ shL k L i m n
    | .var i, k, m, n, h => by
        rcases (H k).val i m n (by simpa only [Tm.subst] using h) with hj | ⟨i', ht, hl⟩
        · exact .inl hj
        · exact .inr ⟨i', by simpa only [Tm.touch] using ht, hl⟩
    | .int _ _, k, m, n, h => by simp [Tm.subst, Tm.touch] at h
    | .bool _, k, m, n, h => by simp [Tm.subst, Tm.touch] at h
    | .unit, k, m, n, h => by simp [Tm.subst, Tm.touch] at h
    | .text _, k, m, n, h => by simp [Tm.subst, Tm.touch] at h
    | .dec _, k, m, n, h => by simp [Tm.subst, Tm.touch] at h
    | .flt _, k, m, n, h => by simp [Tm.subst, Tm.touch] at h
    | .flt32 _, k, m, n, h => by simp [Tm.subst, Tm.touch] at h
    | .prim _ _ _, k, m, n, h => by simp [Tm.subst, Tm.touch] at h
    | .ref _ _ _, k, m, n, h => by simp [Tm.subst, Tm.touch] at h
    | .lam κ ps b, k, m, n, h => by
        simp only [Tm.subst, Tm.touch] at h ⊢
        have h' := Tm.touch_subst H b (ps.length + k) m (n + ps.length) (by simpa only [up_eq_upN1, upN_upN, padM_padM] using h)
        rcases h' with hj | ⟨i, ht, hl⟩
        · exact .inl (shJ_down hj)
        · obtain ⟨i0, rfl, hl'⟩ := shL_down hl
          exact .inr ⟨i0, (by simpa only [padM_padM] using ht), hl'⟩
    | .llam ps b, k, m, n, h => by
        simp only [Tm.subst, Tm.touch] at h ⊢
        have h' := Tm.touch_subst H b (ps.length + k) m (n + ps.length) (by simpa only [up_eq_upN1, upN_upN, padM_padM] using h)
        rcases h' with hj | ⟨i, ht, hl⟩
        · exact .inl (shJ_down hj)
        · obtain ⟨i0, rfl, hl'⟩ := shL_down hl
          exact .inr ⟨i0, (by simpa only [padM_padM] using ht), hl'⟩
    | .app f args, k, m, n, h => by
        simp only [Tm.subst, Tm.touch] at h ⊢
        rcases h with h | h
        · rcases Tm.touch_subst H f k m n h with hj | ⟨i, ht, hl⟩
          · exact .inl hj
          · exact .inr ⟨i, Or.inl ht, hl⟩
        · rcases Tms.touch_subst H args k m n h with hj | ⟨i, ht, hl⟩
          · exact .inl hj
          · exact .inr ⟨i, Or.inr (ht), hl⟩
    | .ite c t f, k, m, n, h => by
        simp only [Tm.subst, Tm.touch] at h ⊢
        rcases h with h | h | h
        · rcases Tm.touch_subst H c k m n h with hj | ⟨i, ht, hl⟩
          · exact .inl hj
          · exact .inr ⟨i, Or.inl ht, hl⟩
        · rcases Tm.touch_subst H t k m n h with hj | ⟨i, ht, hl⟩
          · exact .inl hj
          · exact .inr ⟨i, Or.inr (Or.inl ht), hl⟩
        · rcases Tm.touch_subst H f k m n h with hj | ⟨i, ht, hl⟩
          · exact .inl hj
          · exact .inr ⟨i, Or.inr (Or.inr (ht)), hl⟩
    | .scope _ x b, k, m, n, h => by
        simp only [Tm.subst, Tm.touch] at h ⊢
        rcases h with h | h
        · rcases Tm.touch_subst H x k m n h with hj | ⟨i, ht, hl⟩
          · exact .inl hj
          · exact .inr ⟨i, Or.inl ht, hl⟩
        · have h' := Tm.touch_subst H b (1 + k) m (n + 1) (by simpa only [up_eq_upN1, upN_upN, padM_padM] using h)
          rcases h' with hj | ⟨i, ht, hl⟩
          · exact .inl (shJ_down hj)
          · obtain ⟨i0, rfl, hl'⟩ := shL_down hl
            exact .inr ⟨i0, Or.inr ((by simpa only [padM_padM] using ht)), hl'⟩
    | .tag _ t, k, m, n, h => by
        simp only [Tm.subst, Tm.touch] at h ⊢
        rcases Tm.touch_subst H t k m n h with hj | ⟨i, ht, hl⟩
        · exact .inl hj
        · exact .inr ⟨i, ht, hl⟩
    | .proj _ t, k, m, n, h => by
        simp only [Tm.subst, Tm.touch] at h ⊢
        rcases Tm.touch_subst H t k m n h with hj | ⟨i, ht, hl⟩
        · exact .inl hj
        · exact .inr ⟨i, ht, hl⟩
    | .field _ t, k, m, n, h => by
        simp only [Tm.subst, Tm.touch] at h ⊢
        rcases Tm.touch_subst H t k m n h with hj | ⟨i, ht, hl⟩
        · exact .inl hj
        · exact .inr ⟨i, ht, hl⟩
    | .run _ _ _ _ t, k, m, n, h => by
        simp only [Tm.subst, Tm.touch] at h ⊢
        rcases Tm.touch_subst H t k m n h with hj | ⟨i, ht, hl⟩
        · exact .inl hj
        · exact .inr ⟨i, ht, hl⟩
    | .info _ _ t, k, m, n, h => by
        simp only [Tm.subst, Tm.touch] at h ⊢
        rcases Tm.touch_subst H t k m n h with hj | ⟨i, ht, hl⟩
        · exact .inl hj
        · exact .inr ⟨i, ht, hl⟩
    | .write x v, k, m, n, h => by
        simp only [Tm.subst, Tm.touch] at h ⊢
        rcases h with h | h
        · rcases Tm.touch_subst H x k m n h with hj | ⟨i, ht, hl⟩
          · exact .inl hj
          · exact .inr ⟨i, Or.inl ht, hl⟩
        · rcases Tm.touch_subst H v k m n h with hj | ⟨i, ht, hl⟩
          · exact .inl hj
          · exact .inr ⟨i, Or.inr (ht), hl⟩
    | .con _ _ _ fs, k, m, n, h => by
        simp only [Tm.subst, Tm.touch] at h ⊢
        rcases Tms.touch_subst H fs k m n h with hj | ⟨i, ht, hl⟩
        · exact .inl hj
        · exact .inr ⟨i, ht, hl⟩
    | .perform _ args, k, m, n, h => by
        simp only [Tm.subst, Tm.touch] at h ⊢
        rcases Tms.touch_subst H args k m n h with hj | ⟨i, ht, hl⟩
        · exact .inl hj
        · exact .inr ⟨i, ht, hl⟩
    | .handle b none cs, k, m, n, h => by
        simp only [Tm.subst, Tm.touch] at h ⊢
        rcases h with h | h
        · rcases Tm.touch_subst H b k m n h with hj | ⟨i, ht, hl⟩
          · exact .inl hj
          · exact .inr ⟨i, Or.inl ht, hl⟩
        · rcases Clauses.touch_subst H cs k m n h with hj | ⟨i, ht, hl⟩
          · exact .inl hj
          · exact .inr ⟨i, Or.inr (ht), hl⟩
    | .handle b (some r) cs, k, m, n, h => by
        simp only [Tm.subst, Tm.touch] at h ⊢
        rcases h with h | h | h
        · rcases Tm.touch_subst H b k m n h with hj | ⟨i, ht, hl⟩
          · exact .inl hj
          · exact .inr ⟨i, Or.inl ht, hl⟩
        · have h' := Tm.touch_subst H r (1 + k) m (n + 1) (by simpa only [up_eq_upN1, upN_upN, padM_padM] using h)
          rcases h' with hj | ⟨i, ht, hl⟩
          · exact .inl (shJ_down hj)
          · obtain ⟨i0, rfl, hl'⟩ := shL_down hl
            exact .inr ⟨i0, Or.inr (Or.inl (by simpa only [padM_padM] using ht)), hl'⟩
        · rcases Clauses.touch_subst H cs k m n h with hj | ⟨i, ht, hl⟩
          · exact .inl hj
          · exact .inr ⟨i, Or.inr (Or.inr (ht)), hl⟩
    | .select _ vs x cs, k, m, n, h => by
        simp only [Tm.subst, Tm.touch] at h ⊢
        rcases h with h | h | h
        · rcases Tms.touch_subst H vs k m n h with hj | ⟨i, ht, hl⟩
          · exact .inl hj
          · exact .inr ⟨i, Or.inl ht, hl⟩
        · rcases Tm.touch_subst H x k m n h with hj | ⟨i, ht, hl⟩
          · exact .inl hj
          · exact .inr ⟨i, Or.inr (Or.inl ht), hl⟩
        · rcases Clauses.touch_subst H cs k m n h with hj | ⟨i, ht, hl⟩
          · exact .inl hj
          · exact .inr ⟨i, Or.inr (Or.inr (ht)), hl⟩
    | .get c, k, m, n, h => by
        simp only [Tm.subst, Tm.touch] at h ⊢
        obtain ⟨i, rfl, hp⟩ := Tm.placeRef_subst h
        rcases (H k).plc i false m n hp with hj | ⟨i', hr, hl⟩
        · exact .inl hj
        · exact .inr ⟨i', hr, hl⟩
    | .set c v, k, m, n, h => by
        simp only [Tm.subst, Tm.touch] at h ⊢
        rcases h with h | h
        · obtain ⟨i, rfl, hp⟩ := Tm.placeRef_subst h
          rcases (H k).plc i true m n hp with hj | ⟨i', hr, hl⟩
          · exact .inl hj
          · exact .inr ⟨i', .inl hr, hl⟩
        · rcases Tm.touch_subst H v k m n h with hj | ⟨i, ht, hl⟩
          · exact .inl hj
          · exact .inr ⟨i, .inr ht, hl⟩
    | .brw j π, k, m, n, h => by
        simp only [Tm.subst] at h
        rcases (H k).plc j false m n (Tm.brwAt_touch h) with hj | ⟨i', hr, hl⟩
        · exact .inl hj
        · exact .inr ⟨i', by simpa only [Tm.touch] using hr, hl⟩
    | .mbrw j π, k, m, n, h => by
        simp only [Tm.subst] at h
        rcases (H k).plc j true m n (Tm.mbrwAt_touch h) with hj | ⟨i', hr, hl⟩
        · exact .inl hj
        · exact .inr ⟨i', by simpa only [Tm.touch] using hr, hl⟩

  theorem Tms.touch_subst {L : Nat → Bool → Nat → Prop} {J : Bool → Nat → Prop} {σ : Nat → Tm}
      {M1 M2 : MCtx} (H : SimAll L J σ M1 M2) : ∀ (ts : List Tm) (k : Nat) (m : Bool) (n : Nat),
      Tms.touch (padM k M2) m n (ts.map (·.subst (upN k σ))) →
      shJ k J m n ∨ ∃ i, Tms.touch (padM k M1) m i ts ∧ shL k L i m n
    | [], k, m, n, h => by simp [Tms.touch] at h
    | t :: ts, k, m, n, h => by
        simp only [List.map_cons, Tms.touch] at h ⊢
        rcases h with h | h
        · rcases Tm.touch_subst H t k m n h with hj | ⟨i, ht, hl⟩
          · exact .inl hj
          · exact .inr ⟨i, Or.inl ht, hl⟩
        · rcases Tms.touch_subst H ts k m n h with hj | ⟨i, ht, hl⟩
          · exact .inl hj
          · exact .inr ⟨i, Or.inr (ht), hl⟩

  theorem Clause.touch_subst {L : Nat → Bool → Nat → Prop} {J : Bool → Nat → Prop} {σ : Nat → Tm}
      {M1 M2 : MCtx} (H : SimAll L J σ M1 M2) : ∀ (c : Clause) (k : Nat) (m : Bool) (n : Nat),
      (c.subst (upN k σ)).touch (padM k M2) m n →
      shJ k J m n ∨ ∃ i, c.touch (padM k M1) m i ∧ shL k L i m n
    | .mk _ ps none b, k, m, n, h => by
        simp only [Clause.subst, Clause.touch] at h ⊢
        have h' := Tm.touch_subst H b (Pat.count ps + k) m (n + Pat.count ps) (by simpa only [up_eq_upN1, upN_upN, padM_padM] using h)
        rcases h' with hj | ⟨i, ht, hl⟩
        · exact .inl (shJ_down hj)
        · obtain ⟨i0, rfl, hl'⟩ := shL_down hl
          exact .inr ⟨i0, (by simpa only [padM_padM] using ht), hl'⟩
    | .mk _ ps (some g) b, k, m, n, h => by
        simp only [Clause.subst, Clause.touch] at h ⊢
        rcases h with h | h
        · have h' := Tm.touch_subst H g (Pat.count ps + k) m (n + Pat.count ps) (by simpa only [up_eq_upN1, upN_upN, padM_padM] using h)
          rcases h' with hj | ⟨i, ht, hl⟩
          · exact .inl (shJ_down hj)
          · obtain ⟨i0, rfl, hl'⟩ := shL_down hl
            exact .inr ⟨i0, Or.inl (by simpa only [padM_padM] using ht), hl'⟩
        · have h' := Tm.touch_subst H b (Pat.count ps + k) m (n + Pat.count ps) (by simpa only [up_eq_upN1, upN_upN, padM_padM] using h)
          rcases h' with hj | ⟨i, ht, hl⟩
          · exact .inl (shJ_down hj)
          · obtain ⟨i0, rfl, hl'⟩ := shL_down hl
            exact .inr ⟨i0, Or.inr ((by simpa only [padM_padM] using ht)), hl'⟩

  theorem Clauses.touch_subst {L : Nat → Bool → Nat → Prop} {J : Bool → Nat → Prop} {σ : Nat → Tm}
      {M1 M2 : MCtx} (H : SimAll L J σ M1 M2) : ∀ (cs : List Clause) (k : Nat) (m : Bool) (n : Nat),
      Clauses.touch (padM k M2) m n (cs.map (·.subst (upN k σ))) →
      shJ k J m n ∨ ∃ i, Clauses.touch (padM k M1) m i cs ∧ shL k L i m n
    | [], k, m, n, h => by simp [Clauses.touch] at h
    | c :: cs, k, m, n, h => by
        simp only [List.map_cons, Clauses.touch] at h ⊢
        rcases h with h | h
        · rcases Clause.touch_subst H c k m n h with hj | ⟨i, ht, hl⟩
          · exact .inl hj
          · exact .inr ⟨i, Or.inl ht, hl⟩
        · rcases Clauses.touch_subst H cs k m n h with hj | ⟨i, ht, hl⟩
          · exact .inl hj
          · exact .inr ⟨i, Or.inr (ht), hl⟩
end
/-! ### Renamings -/

theorem upRN_low (ξ : Nat → Nat) : ∀ {k i : Nat}, i < k → upRN k ξ i = i
  | 0, _, h => by omega
  | k + 1, 0, _ => rfl
  | k + 1, i + 1, h => by simp [upRN, upR, upRN_low ξ (k := k) (i := i) (by omega)]

theorem upRN_high (ξ : Nat → Nat) : ∀ (k j : Nat), upRN k ξ (j + k) = ξ j + k
  | 0, _ => rfl
  | k + 1, j => by
      show upR (upRN k ξ) (j + k + 1) = _
      simp [upR, upRN_high ξ k j]; omega

theorem upN_var_ren (ξ : Nat → Nat) : ∀ k, upN k (fun i => Tm.var (ξ i)) = fun i => .var (upRN k ξ i)
  | 0 => rfl
  | k + 1 => by
      funext i
      cases i with
      | zero => rfl
      | succ i => simp [upN, up, upN_var_ren ξ k, Tm.ren, upRN, upR]

theorem Ref_pad_lt {k i : Nat} {M : MCtx} {c m : Bool} {n : Nat} (hi : i < k)
    (h : Ref (padM k M) c i m n) : n = i := by
  rcases h with ⟨-, rfl | ⟨e', n', he, hf, -⟩⟩
  · rfl
  · rw [padM_get_lt M hi] at he
    cases he; exact hf.elim

theorem Ref_pad_ge {k j : Nat} {M : MCtx} {c m : Bool} {n : Nat} :
    Ref (padM k M) c (j + k) m n ↔ ∃ n0, n = n0 + k ∧ Ref M c j m n0 := by
  constructor
  · rintro ⟨hc, rfl | ⟨e', n', he, hf, rfl⟩⟩
    · exact ⟨j, rfl, hc, .inl rfl⟩
    · rw [padM_get_ge] at he
      exact ⟨n' + j + 1, by omega, hc, .inr ⟨e', n', he, hf, rfl⟩⟩
  · rintro ⟨n0, rfl, hc, rfl | ⟨e', n', he, hf, rfl⟩⟩
    · exact ⟨hc, .inl rfl⟩
    · exact ⟨hc, .inr ⟨e', n', by rw [padM_get_ge]; exact he, hf, by omega⟩⟩

theorem VarTouch_pad_lt {k i : Nat} {M : MCtx} {m : Bool} {n : Nat} (hi : i < k) :
    ¬ VarTouch (padM k M) i m n := by
  rintro ⟨e', c, he, hm, -⟩
  rw [padM_get_lt M hi] at he
  cases he; cases hm

theorem VarTouch_pad_ge {k j : Nat} {M : MCtx} {m : Bool} {n : Nat} :
    VarTouch (padM k M) (j + k) m n ↔ ∃ n0, n = n0 + k ∧ VarTouch M j m n0 := by
  constructor
  · rintro ⟨e', c, he, hm, hr⟩
    obtain ⟨n0, rfl, hr'⟩ := Ref_pad_ge.mp hr
    rw [padM_get_ge] at he
    exact ⟨n0, rfl, e', c, he, hm, hr'⟩
  · rintro ⟨n0, rfl, e', c, he, hm, hr⟩
    exact ⟨e', c, by rw [padM_get_ge]; exact he, hm, Ref_pad_ge.mpr ⟨n0, rfl, hr⟩⟩

/-- A renaming, read from `M1` to `M2`. -/
structure RSim (L : Nat → Bool → Nat → Prop) (J : Bool → Nat → Prop) (ξ : Nat → Nat)
    (M1 M2 : MCtx) : Prop where
  ref : ∀ i c m n, Ref M2 c (ξ i) m n → J m n ∨ ∃ i', Ref M1 c i m i' ∧ L i' m n
  val : ∀ i m n, VarTouch M2 (ξ i) m n → J m n ∨ ∃ i', VarTouch M1 i m i' ∧ L i' m n

theorem RSim.all {L : Nat → Bool → Nat → Prop} {J : Bool → Nat → Prop} {ξ : Nat → Nat}
    {M1 M2 : MCtx} (H : RSim L J ξ M1 M2) : SimAll L J (fun i => .var (ξ i)) M1 M2 := by
  intro k
  rw [upN_var_ren]
  constructor
  · intro i m n h
    simp only [Tm.touch] at h
    by_cases hi : i < k
    · rw [upRN_low ξ hi] at h
      exact absurd h (VarTouch_pad_lt hi)
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + k := ⟨i - k, by omega⟩
      rw [upRN_high] at h
      obtain ⟨n0, rfl, hv⟩ := VarTouch_pad_ge.mp h
      rcases H.val j m n0 hv with hj | ⟨i', hr', hl⟩
      · exact .inl ⟨n0, rfl, hj⟩
      · exact .inr ⟨i' + k, VarTouch_pad_ge.mpr ⟨i', rfl, hr'⟩, .inr ⟨i', n0, rfl, rfl, hl⟩⟩
  · intro i c m n h
    simp only [Tm.placeRef] at h
    by_cases hi : i < k
    · rw [upRN_low ξ hi] at h
      obtain rfl := Ref_pad_lt hi h
      exact .inr ⟨n, ⟨h.1, .inl rfl⟩, .inl ⟨hi, rfl⟩⟩
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + k := ⟨i - k, by omega⟩
      rw [upRN_high] at h
      obtain ⟨n0, rfl, hr⟩ := Ref_pad_ge.mp h
      rcases H.ref j c m n0 hr with hj | ⟨i', hr', hl⟩
      · exact .inl ⟨n0, rfl, hj⟩
      · exact .inr ⟨i' + k, Ref_pad_ge.mpr ⟨i', rfl, hr'⟩, .inr ⟨i', n0, rfl, rfl, hl⟩⟩

theorem Tm.ren_as_subst (t : Tm) (ξ : Nat → Nat) : t.ren ξ = t.subst (fun i => .var (ξ i)) := by
  have := Tm.ren_subst t .var ξ
  rw [Tm.subst_var] at this
  have e : (fun i => (Tm.var i).ren ξ) = fun i => .var (ξ i) := by funext i; simp [Tm.ren]
  rw [e] at this
  exact this

/-- What a renamed term touches, the term touched. -/
theorem Tm.touch_ren {L : Nat → Bool → Nat → Prop} {J : Bool → Nat → Prop} {ξ : Nat → Nat}
    {M1 M2 : MCtx} (H : RSim L J ξ M1 M2) {t : Tm} {m : Bool} {n : Nat}
    (h : (t.ren ξ).touch M2 m n) : J m n ∨ ∃ i, t.touch M1 m i ∧ L i m n := by
  rw [Tm.ren_as_subst] at h
  have := Tm.touch_subst H.all t 0 m n (by simpa only [upN, padM_zero] using h)
  simpa only [shJ_zero, shL_zero, padM_zero] using this

/-- A term moved under one more variable touches what it did. -/
theorem Tm.touch_succ {e : Entry} {M : MCtx} {t : Tm} {m : Bool} {n : Nat}
    (h : (t.ren Nat.succ).touch (e :: M) m n) : ∃ n0, n = n0 + 1 ∧ t.touch M m n0 := by
  have H : RSim (fun i' _ n => n = i' + 1) (fun _ _ => False) Nat.succ M (e :: M) := by
    constructor
    · intro i c m n hr
      obtain ⟨n0, rfl, hr'⟩ := Ref_cons.mp hr
      exact .inr ⟨n0, hr', rfl⟩
    · intro i m n hv
      obtain ⟨n0, rfl, hv'⟩ := VarTouch_cons.mp hv
      exact .inr ⟨n0, hv', rfl⟩
  rcases Tm.touch_ren H h with hj | ⟨i, ht, rfl⟩
  · exact hj.elim
  · exact ⟨i, rfl, ht⟩

theorem Tm.placeRef_ren {M : MCtx} {c m : Bool} {n : Nat} {ξ : Nat → Nat} {t : Tm}
    (h : (t.ren ξ).placeRef M c m n) : ∃ j, t = .var j ∧ Ref M c (ξ j) m n := by
  cases t with
  | var j => exact ⟨j, rfl, by simpa [Tm.ren, Tm.placeRef] using h⟩
  | handle b r cs => cases r <;> simp [Tm.ren, renRet, Tm.placeRef] at h
  | _ => simp [Tm.ren, Tm.placeRef] at h

/-! ### Any substitution -/

theorem Sim.all {L : Nat → Bool → Nat → Prop} {J : Bool → Nat → Prop} {σ : Nat → Tm}
    {M1 M2 : MCtx} (H : Sim L J σ M1 M2) : SimAll L J σ M1 M2 := by
  intro k
  induction k with
  | zero =>
      constructor
      · intro i m n h
        rcases H.val i m n h with hj | ⟨i', ht, hl⟩
        · exact .inl (shJ_zero.mpr hj)
        · exact .inr ⟨i', ht, shL_zero.mpr hl⟩
      · intro i c m n h
        rcases H.plc i c m n h with hj | ⟨i', ht, hl⟩
        · exact .inl (shJ_zero.mpr hj)
        · exact .inr ⟨i', ht, shL_zero.mpr hl⟩
  | succ k ih =>
      rw [padM_succ, padM_succ]
      constructor
      · intro i m n h
        cases i with
        | zero =>
            have h' : VarTouch (Entry.plain :: padM k M2) 0 m n := h
            exact absurd h' VarTouch_plain
        | succ i =>
            obtain ⟨n0, rfl, h0⟩ := Tm.touch_succ (t := upN k σ i) h
            rcases ih.val i m n0 h0 with ⟨n1, rfl, hj⟩ | ⟨i', ht, hl⟩
            · exact .inl ⟨n1, by omega, hj⟩
            · refine .inr ⟨i' + 1, VarTouch_cons.mpr ⟨i', rfl, ht⟩, ?_⟩
              rcases hl with ⟨hi, rfl⟩ | ⟨i0, n1, rfl, rfl, hl⟩
              · exact .inl ⟨by omega, rfl⟩
              · exact .inr ⟨i0, n1, by omega, by omega, hl⟩
      · intro i c m n h
        cases i with
        | zero =>
            have h' : Ref (Entry.plain :: padM k M2) c 0 m n := h
            obtain rfl := Ref_plain h'
            exact .inr ⟨0, ⟨h'.1, .inl rfl⟩, .inl ⟨by omega, rfl⟩⟩
        | succ i =>
            obtain ⟨j, hj, hr⟩ := Tm.placeRef_ren (t := upN k σ i) h
            obtain ⟨n0, rfl, hr0⟩ := Ref_cons.mp hr
            have h0 : (upN k σ i).placeRef (padM k M2) c m n0 := by rw [hj]; exact hr0
            rcases ih.plc i c m n0 h0 with ⟨n1, rfl, hj'⟩ | ⟨i', ht, hl⟩
            · exact .inl ⟨n1, by omega, hj'⟩
            · refine .inr ⟨i' + 1, Ref_cons.mpr ⟨i', rfl, ht⟩, ?_⟩
              rcases hl with ⟨hi, rfl⟩ | ⟨i0, n1, rfl, rfl, hl⟩
              · exact .inl ⟨by omega, rfl⟩
              · exact .inr ⟨i0, n1, by omega, by omega, hl⟩

theorem Tm.touch_subst0 {L : Nat → Bool → Nat → Prop} {J : Bool → Nat → Prop} {σ : Nat → Tm}
    {M1 M2 : MCtx} (H : Sim L J σ M1 M2) {t : Tm} {m : Bool} {n : Nat}
    (h : (t.subst σ).touch M2 m n) : J m n ∨ ∃ i, t.touch M1 m i ∧ L i m n := by
  have := Tm.touch_subst H.all t 0 m n (by simpa only [upN, padM_zero] using h)
  simpa only [shJ_zero, shL_zero, padM_zero] using this

end Proto.Nib
