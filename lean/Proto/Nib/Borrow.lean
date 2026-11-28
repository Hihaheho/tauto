import Proto.Nib.Touch

/-!
# The borrow check

`docs/design/ownership.md`「Borrows」,「Conflicts within one call」. `Bc`
checks each call: what one argument may write, no other argument and not
the function touches, unless one of the two is of a type that names no
place. Naming a variable of a borrow's type counts as touching it, and a
continuation's name as touching what the handled body touches.

* `Value.no_touch`: a value of a type that names no place touches nothing.
* `Bc.subst_gen`: a substitution keeps the check, when what it puts for
  two variables is apart where the term touches both.
-/

namespace Proto.Nib

/-! ## What a variable's type says it reaches -/

open Classical in
/-- What naming a variable of type `A` may reach: nothing if `A` names no
place, shared for `&T`, and anything otherwise. -/
noncomputable def Ty.mode (sg : Sig) (A : Ty) : Option Bool :=
  if Local sg A then (match A with | Ty.brw _ => some false | _ => some true) else none

noncomputable def Entry.ofTy (sg : Sig) (A : Ty) : Entry := ⟨A.mode sg, fun _ _ => False⟩

theorem Ty.mode_local {sg : Sig} {A : Ty} {c : Bool} (h : A.mode sg = some c) : Local sg A := by
  unfold Ty.mode at h
  by_cases hl : Local sg A
  · exact hl
  · simp [hl] at h

theorem Ty.mode_portable {sg : Sig} {A : Ty} (h : Portable sg A) : A.mode sg = none := by
  simp [Ty.mode, show ¬ Local sg A from h]

theorem Ty.mode_false {sg : Sig} {A : Ty} (h : A.mode sg = some false) : ∃ B, A = .brw B := by
  unfold Ty.mode at h
  by_cases hl : Local sg A
  · simp only [hl, ↓reduceIte] at h
    cases A <;> simp at h
    exact ⟨_, rfl⟩
  · simp [hl] at h

/-- The variables that reach something have types that name a place. -/
def MOk (sg : Sig) (Γ : Ctx) (M : MCtx) : Prop :=
  ∀ (i : Nat) (e : Entry) (c : Bool), M[i]? = some e → e.mode = some c →
    ∃ A, Γ[i]? = some A ∧ Local sg A

theorem MOk.app {sg : Sig} {Γ : Ctx} {M : MCtx} (h : MOk sg Γ M) {Θ : Ctx} {Ξ : MCtx} (hl : Θ.length = Ξ.length)
    (hΞ : ∀ (p : Nat) (e : Entry) (c : Bool), Ξ[p]? = some e → e.mode = some c →
      ∃ A, Θ[p]? = some A ∧ Local sg A) :
    MOk sg (Θ ++ Γ) (Ξ ++ M) := by
  intro i e c he hm
  by_cases hi : i < Ξ.length
  · rw [List.getElem?_append_left hi] at he
    obtain ⟨A, hA, hloc⟩ := hΞ i e c he hm
    exact ⟨A, by rw [List.getElem?_append_left (by omega)]; exact hA, hloc⟩
  · rw [List.getElem?_append_right (by omega)] at he
    obtain ⟨A, hA, hloc⟩ := h _ e c he hm
    exact ⟨A, by rw [List.getElem?_append_right (by omega), hl]; exact hA, hloc⟩

theorem MOk.pad {sg : Sig} {Γ : Ctx} {M : MCtx} (h : MOk sg Γ M) {Θ : Ctx} {k : Nat} (hl : Θ.length = k) :
    MOk sg (Θ ++ Γ) (padM k M) := by
  refine h.app (by simp [hl]) ?_
  intro p e c he hm
  have hp : p < k := by
    apply Classical.byContradiction
    intro hp
    rw [List.getElem?_eq_none (by simp; omega)] at he
    cases he
  simp only [List.getElem?_replicate, hp, ↓reduceIte, Option.some.injEq] at he
  subst he; cases hm

theorem MOk.mask {sg : Sig} {Γ : Ctx} {M : MCtx} (h : MOk sg Γ M) : MOk sg (Γ.map (Ty.mask sg)) M := by
  intro i e c he hm
  obtain ⟨A, hA, hloc⟩ := h i e c he hm
  exact ⟨.hidden, by simp [hA, Ty.mask_of_local hloc], .hidden⟩

theorem MOk.ofTys {sg : Sig} {Γ : Ctx} {M : MCtx} (h : MOk sg Γ M) (ps : List Ty) :
    MOk sg (ps ++ Γ) (ps.map (Entry.ofTy sg) ++ M) := by
  refine h.app (by simp) ?_
  intro p e c he hm
  simp only [List.getElem?_map, Option.map_eq_some_iff] at he
  obtain ⟨A, hA, rfl⟩ := he
  exact ⟨A, hA, Ty.mode_local hm⟩

/-- What a reference to `i` reaches, whatever it may do. -/
def Lnk (M : MCtx) (i : Nat) (m : Bool) (n : Nat) : Prop :=
  n = i ∨ ∃ e n', M[i]? = some e ∧ e.fp m n' ∧ n = n' + i + 1

/-- `n` is reached from a variable whose type names a place and is not
hidden. -/
def Src (sg : Sig) (Γ : Ctx) (M : MCtx) (m : Bool) (n : Nat) : Prop :=
  ∃ i B, Γ[i]? = some B ∧ Local sg B ∧ B ≠ .hidden ∧ Lnk M i m n

theorem Src.unpad {sg : Sig} {Γ : Ctx} {M : MCtx} {m : Bool} {n : Nat} {Θ : Ctx} {k : Nat} (hl : Θ.length = k)
    (h : Src sg (Θ ++ Γ) (padM k M) m (n + k)) : Src sg Γ M m n := by
  obtain ⟨i, B, hB, hloc, hne, hlk⟩ := h
  by_cases hi : i < k
  · rcases hlk with e | ⟨e, n', he, hf, -⟩
    · omega
    · rw [padM_get_lt M hi] at he
      cases he; exact hf.elim
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + k := ⟨i - k, by omega⟩
    rw [List.getElem?_append_right (by omega)] at hB
    refine ⟨j, B, by simpa [hl] using hB, hloc, hne, ?_⟩
    rcases hlk with e | ⟨e, n', he, hf, hn⟩
    · exact .inl (by omega)
    · rw [padM_get_ge] at he
      exact .inr ⟨e, n', he, hf, by omega⟩

theorem Src.mask_false {sg : Sig} {Γ : Ctx} {M : MCtx} {m : Bool} {n : Nat} (h : Src sg (Γ.map (Ty.mask sg)) M m n) : False := by
  obtain ⟨i, B, hB, hloc, hne, -⟩ := h
  exact (Ctx.mask_get hB hne).2 hloc

mutual
  /-- What a typed term touches is reached from a variable whose type names
  a place. -/
  theorem HasType.touch_src {sg Γ t A ρ} (h : HasType sg Γ t A ρ) :
      ∀ {M m n}, MOk sg Γ M → t.touch M m n → Src sg Γ M m n := by
    intro M m n hM ht
    match h with
    | .var hi hu =>
        obtain ⟨e, c, he, hm, hr⟩ := ht
        obtain ⟨A', hA', hloc⟩ := hM _ e c he hm
        rw [hi] at hA'; cases hA'
        exact ⟨_, _, hi, hloc, hu.ne_hidden, hr.2⟩
    | .int _ => exact ht.elim
    | .bool => exact ht.elim
    | .unit => exact ht.elim
    | .text => exact ht.elim
    | .dec => exact ht.elim
    | .flt => exact ht.elim
    | .flt32 => exact ht.elim
    | .prim _ => exact ht.elim
    | .lam (ps := ps) hb =>
        exact (Src.mask_false (Src.unpad rfl (HasType.touch_src hb (hM.mask.pad rfl) ht))).elim
    | .llam (ps := ps) hb => exact Src.unpad rfl (HasType.touch_src hb (hM.pad rfl) ht)
    | .app hf ha =>
        rcases ht with ht | ht
        · exact HasType.touch_src hf hM ht
        · exact HasTypes.touch_src ha hM ht
    | .lapp hf ha =>
        rcases ht with ht | ht
        · exact HasType.touch_src hf hM ht
        · exact HasTypes.touch_src ha hM ht
    | .ite hc h1 h2 =>
        rcases ht with ht | ht | ht
        · exact HasType.touch_src hc hM ht
        · exact HasType.touch_src h1 hM ht
        · exact HasType.touch_src h2 hM ht
    | .scope (A := A) hi _ _ hb _ =>
        rcases ht with ht | ht
        · exact HasType.touch_src hi hM ht
        · exact Src.unpad (Θ := [.place A]) rfl (HasType.touch_src hb (hM.pad (Θ := [.place A]) rfl) ht)
    | .get hi => exact ⟨_, _, hi, .place, Ty.place_ne_hidden _, ht.2⟩
    | .set hi _ hv =>
        rcases ht with ht | ht
        · exact ⟨_, _, hi, .place, Ty.place_ne_hidden _, ht.2⟩
        · exact HasType.touch_src hv hM ht
    | .ref _ _ => exact ht.elim
    | .tag h1 => exact HasType.touch_src h1 hM ht
    | .con _ _ hf => exact HasTypes.touch_src hf hM ht
    | .proj _ _ h1 => exact HasType.touch_src h1 hM ht
    | .perform _ _ _ ha => exact HasTypes.touch_src ha hM ht
    | .handleRet (B := B) hb hr _ _ hcl =>
        rcases ht with ht | ht | ht
        · exact HasType.touch_src hb hM ht
        · exact Src.unpad (Θ := [B]) rfl (HasType.touch_src hr (hM.pad (Θ := [B]) rfl) ht)
        · obtain ⟨c, hc, htc⟩ := Clauses.touch_iff.mp ht
          exact ClauseOk.touch_src (hcl c hc) hM htc
    | .handle hb _ _ hcl =>
        rcases ht with ht | ht
        · exact HasType.touch_src hb hM ht
        · obtain ⟨c, hc, htc⟩ := Clauses.touch_iff.mp ht
          exact ClauseOk.touch_src (hcl c hc) hM htc
    | .brw hi _ => exact ⟨_, _, hi, .place, Ty.place_ne_hidden _, ht.2⟩
    | .mbrw hi _ => exact ⟨_, _, hi, .place, Ty.place_ne_hidden _, ht.2⟩
    | .field _ _ hb => exact HasType.touch_src hb hM ht
    | .write hb hv =>
        rcases ht with ht | ht
        · exact HasType.touch_src hb hM ht
        · exact HasType.touch_src hv hM ht
    | .run hb _ => exact (Src.mask_false (HasType.touch_src hb hM.mask ht)).elim
    | .info hb => exact (Src.mask_false (HasType.touch_src hb hM.mask ht)).elim
    | .select _ _ _ _ hv _ hkt hcl _ =>
        rcases ht with ht | ht | ht
        · exact HasTypes.touch_src hv hM ht
        · exact HasType.touch_src hkt hM ht
        · obtain ⟨c, hc, htc⟩ := Clauses.touch_iff.mp ht
          exact ClauseOk.touch_src (hcl c hc) hM htc
    | .weaken h1 _ => exact HasType.touch_src h1 hM ht
    | .fits h1 _ => exact HasType.touch_src h1 hM ht
    | .tagged _ h1 => exact HasType.touch_src h1 hM ht

  theorem HasTypes.touch_src {sg Γ ts As ρ} (h : HasTypes sg Γ ts As ρ) :
      ∀ {M m n}, MOk sg Γ M → Tms.touch M m n ts → Src sg Γ M m n := by
    intro M m n hM ht
    match h with
    | .nil => exact ht.elim
    | .cons h1 hs =>
        rcases ht with ht | ht
        · exact HasType.touch_src h1 hM ht
        · exact HasTypes.touch_src hs hM ht

  theorem ClauseOk.touch_src {sg Γ T ρ c} (h : ClauseOk sg Γ T ρ c) :
      ∀ {M m n}, MOk sg Γ M → c.touch M m n → Src sg Γ M m n := by
    intro M m n hM ht
    match h with
    | .mk _ hp hb _ _ =>
        exact Src.unpad hp.length (HasType.touch_src hb (hM.pad hp.length) ht)
    | .guarded _ hp hg hb _ _ =>
        rcases ht with ht | ht
        · exact Src.unpad hp.length (HasType.touch_src hg (hM.pad hp.length) ht)
        · exact Src.unpad hp.length (HasType.touch_src hb (hM.pad hp.length) ht)
end

/-- A value of a type that names no place touches nothing. -/
theorem Value.no_touch {sg Γ v A ρ M m n} (hv : Value v) (h : HasType sg Γ v A ρ)
    (hp : Portable sg A) (hM : MOk sg Γ M) : ¬ v.touch M m n :=
  fun ht => Src.mask_false ((h.mask (.inl hv) hp).touch_src hM.mask ht)

/-- A value of a shared borrow's type writes nothing. -/
theorem Value.brw_no_write {sg Γ v A ρ M n} (hv : Value v) (h : HasType sg Γ v (.brw A) ρ) :
    ¬ v.touch M true n := by
  obtain ⟨j, π, B, rfl, -, -⟩ := hv.brw_inv h
  intro ht
  have := ht.1 rfl
  cases this


/-! ## Variables of binders with entries of their own -/

theorem Ref_app_ge {Ξ M : MCtx} {c : Bool} {j : Nat} {m : Bool} {n : Nat} :
    Ref (Ξ ++ M) c (j + Ξ.length) m n ↔ ∃ n0, n = n0 + Ξ.length ∧ Ref M c j m n0 := by
  have hg : (Ξ ++ M)[j + Ξ.length]? = M[j]? := by
    rw [List.getElem?_append_right (by omega)]; simp
  constructor
  · rintro ⟨hc, rfl | ⟨e', n', he, hf, rfl⟩⟩
    · exact ⟨j, rfl, hc, .inl rfl⟩
    · rw [hg] at he
      exact ⟨n' + j + 1, by omega, hc, .inr ⟨e', n', he, hf, rfl⟩⟩
  · rintro ⟨n0, rfl, hc, rfl | ⟨e', n', he, hf, rfl⟩⟩
    · exact ⟨hc, .inl rfl⟩
    · exact ⟨hc, .inr ⟨e', n', by rw [hg]; exact he, hf, by omega⟩⟩

theorem VarTouch_app_ge {Ξ M : MCtx} {j : Nat} {m : Bool} {n : Nat} :
    VarTouch (Ξ ++ M) (j + Ξ.length) m n ↔ ∃ n0, n = n0 + Ξ.length ∧ VarTouch M j m n0 := by
  have hg : (Ξ ++ M)[j + Ξ.length]? = M[j]? := by
    rw [List.getElem?_append_right (by omega)]; simp
  constructor
  · rintro ⟨e', c, he, hm, hr⟩
    obtain ⟨n0, rfl, hr'⟩ := Ref_app_ge.mp hr
    rw [hg] at he
    exact ⟨n0, rfl, e', c, he, hm, hr'⟩
  · rintro ⟨n0, rfl, e', c, he, hm, hr⟩
    exact ⟨e', c, by rw [hg]; exact he, hm, Ref_app_ge.mpr ⟨n0, rfl, hr⟩⟩

/-- What the entries `Ξ` reach outside themselves. -/
def FpOut (Ξ : MCtx) (m : Bool) (n : Nat) : Prop :=
  ∃ p e n', Ξ[p]? = some e ∧ e.fp m n' ∧ n = n' + p + 1

/-- What a term touches under binders with entries is a binder's variable,
what an entry reaches, or what it touches under binders that reach nothing. -/
theorem Tm.touch_real {Ξ M : MCtx} {t : Tm} {m : Bool} {n : Nat} (h : t.touch (Ξ ++ M) m n) :
    n < Ξ.length ∨ FpOut Ξ m n ∨ t.touch (padM Ξ.length M) m n := by
  have H : RSim (fun i' _ n => n = i') (fun m n => n < Ξ.length ∨ FpOut Ξ m n) id
      (padM Ξ.length M) (Ξ ++ M) := by
    constructor
    · intro i c m n hr
      by_cases hi : i < Ξ.length
      · rcases hr with ⟨-, rfl | ⟨e, n', he, hf, rfl⟩⟩
        · exact .inl (.inl hi)
        · rw [show id i = i from rfl, List.getElem?_append_left hi] at he
          exact .inl (.inr ⟨i, e, n', he, hf, rfl⟩)
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + Ξ.length := ⟨i - Ξ.length, by omega⟩
        obtain ⟨n0, rfl, hr'⟩ := Ref_app_ge.mp hr
        exact .inr ⟨n0 + Ξ.length, Ref_pad_ge.mpr ⟨n0, rfl, hr'⟩, rfl⟩
    · intro i m n hv
      by_cases hi : i < Ξ.length
      · obtain ⟨e0, c, -, -, hr⟩ := hv
        rcases hr with ⟨-, rfl | ⟨e, n', he, hf, rfl⟩⟩
        · exact .inl (.inl hi)
        · rw [show id i = i from rfl, List.getElem?_append_left hi] at he
          exact .inl (.inr ⟨i, e, n', he, hf, rfl⟩)
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + Ξ.length := ⟨i - Ξ.length, by omega⟩
        obtain ⟨n0, rfl, hv'⟩ := VarTouch_app_ge.mp hv
        exact .inr ⟨n0 + Ξ.length, VarTouch_pad_ge.mpr ⟨n0, rfl, hv'⟩, rfl⟩
  have h' : (t.ren id).touch (Ξ ++ M) m n := by rw [Tm.ren_id t (ξ := id) (fun _ => rfl)]; exact h
  rcases Tm.touch_ren H h' with hj | ⟨i, ht, rfl⟩
  · rcases hj with hj | hj
    · exact .inl hj
    · exact .inr (.inl hj)
  · exact .inr (.inr ht)

theorem shL_succ {k : Nat} {L : Nat → Bool → Nat → Prop} {i : Nat} {m : Bool} {n : Nat}
    (h : shL k L i m n) : shL (k + 1) L (i + 1) m (n + 1) := by
  rcases h with ⟨hi, rfl⟩ | ⟨i0, n0, rfl, rfl, hl⟩
  · exact .inl ⟨by omega, rfl⟩
  · exact .inr ⟨i0, n0, by omega, by omega, hl⟩

/-- The entries of binders before and after a substitution: the same modes,
and what an entry reaches after, it reached before, as `L` links them. -/
inductive ERel (L : Nat → Bool → Nat → Prop) : MCtx → MCtx → Prop where
  | nil : ERel L [] []
  | cons {e1 e2 : Entry} {Ξ1 Ξ2 : MCtx} : e2.mode = e1.mode →
      (∀ m n, e2.fp m n → ∃ i, e1.fp m i ∧ shL Ξ1.length L i m n) →
      ERel L Ξ1 Ξ2 → ERel L (e1 :: Ξ1) (e2 :: Ξ2)

theorem ERel.length {L : Nat → Bool → Nat → Prop} {Ξ1 Ξ2 : MCtx} (h : ERel L Ξ1 Ξ2) :
    Ξ2.length = Ξ1.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => simp [ih]

theorem ERel.same {L : Nat → Bool → Nat → Prop} : ∀ (Ξ : MCtx), (∀ e ∈ Ξ, ∀ m n, ¬ e.fp m n) →
    ERel L Ξ Ξ
  | [], _ => .nil
  | e :: Ξ, h => .cons rfl (fun m n hf => absurd hf (h e (by simp) m n))
      (ERel.same Ξ (fun e' he' => h e' (by simp [he'])))

theorem ERel.append {L : Nat → Bool → Nat → Prop} {Ξ1 Ξ2 : MCtx} (h : ERel L Ξ1 Ξ2) :
    ∀ (Ξ : MCtx), (∀ e ∈ Ξ, ∀ m n, ¬ e.fp m n) → ERel L (Ξ ++ Ξ1) (Ξ ++ Ξ2)
  | [], _ => h
  | e :: Ξ, hΞ => .cons rfl (fun m n hf => absurd hf (hΞ e (by simp) m n))
      (h.append Ξ (fun e' he' => hΞ e' (by simp [he'])))

theorem Sim.ext {L : Nat → Bool → Nat → Prop} {J : Bool → Nat → Prop} {σ : Nat → Tm}
    {M1 M2 : MCtx} (H : Sim L J σ M1 M2) {Ξ1 Ξ2 : MCtx} (hr : ERel L Ξ1 Ξ2) :
    Sim (shL Ξ1.length L) (shJ Ξ1.length J) (upN Ξ1.length σ) (Ξ1 ++ M1) (Ξ2 ++ M2) := by
  induction hr with
  | nil => simpa only [List.length_nil, List.nil_append, padM_zero] using H.all 0
  | @cons e1 e2 Ξ1 Ξ2 hmode hfp _ ih =>
      constructor
      · intro i m n h
        cases i with
        | zero =>
            have h' : VarTouch (e2 :: (Ξ2 ++ M2)) 0 m n := h
            obtain ⟨e, c, he, hm, hc, hl⟩ := h'
            simp only [List.getElem?_cons_zero, Option.some.injEq] at he
            subst he
            rcases hl with rfl | ⟨e', n', he', hf, rfl⟩
            · exact .inr ⟨0, ⟨e1, c, rfl, hmode ▸ hm, hc, .inl rfl⟩, .inl ⟨by simp, rfl⟩⟩
            · simp only [List.getElem?_cons_zero, Option.some.injEq] at he'
              subst he'
              obtain ⟨i, hf1, hl⟩ := hfp m n' hf
              exact .inr ⟨i + 1, ⟨e1, c, rfl, hmode ▸ hm, hc, .inr ⟨e1, i, rfl, hf1, rfl⟩⟩,
                shL_succ hl⟩
        | succ i =>
            obtain ⟨n0, rfl, h0⟩ := Tm.touch_succ (t := upN Ξ1.length σ i) h
            rcases ih.val i m n0 h0 with ⟨n1, rfl, hj⟩ | ⟨i', ht, hl⟩
            · exact .inl ⟨n1, by simp; omega, hj⟩
            · exact .inr ⟨i' + 1, VarTouch_cons.mpr ⟨i', rfl, ht⟩, shL_succ hl⟩
      · intro i c m n h
        cases i with
        | zero =>
            have h' : Ref (e2 :: (Ξ2 ++ M2)) c 0 m n := h
            obtain ⟨hc, hl⟩ := h'
            rcases hl with rfl | ⟨e', n', he', hf, rfl⟩
            · exact .inr ⟨0, ⟨hc, .inl rfl⟩, .inl ⟨by simp, rfl⟩⟩
            · simp only [List.getElem?_cons_zero, Option.some.injEq] at he'
              subst he'
              obtain ⟨i, hf1, hl⟩ := hfp m n' hf
              exact .inr ⟨i + 1, ⟨hc, .inr ⟨e1, i, rfl, hf1, rfl⟩⟩, shL_succ hl⟩
        | succ i =>
            obtain ⟨j, hj, hr'⟩ := Tm.placeRef_ren (t := upN Ξ1.length σ i) h
            obtain ⟨n0, rfl, hr0⟩ := Ref_cons.mp hr'
            have h0 : (upN Ξ1.length σ i).placeRef (Ξ2 ++ M2) c m n0 := by rw [hj]; exact hr0
            rcases ih.plc i c m n0 h0 with ⟨n1, rfl, hj'⟩ | ⟨i', ht, hl⟩
            · exact .inl ⟨n1, by simp; omega, hj'⟩
            · exact .inr ⟨i' + 1, Ref_cons.mpr ⟨i', rfl, ht⟩, shL_succ hl⟩

/-- `T` under `k` binders: the binders' variables, and `T`'s. -/
def shT (k : Nat) (T : Bool → Nat → Prop) (m : Bool) (i : Nat) : Prop :=
  i < k ∨ ∃ i0, i = i0 + k ∧ T m i0

theorem inj_sh {L : Nat → Bool → Nat → Prop} {T : Bool → Nat → Prop}
    (h : ∀ i j n, L i true n → L j false n → T true i → T false j → i = j) (k : Nat) :
    ∀ i j n, shL k L i true n → shL k L j false n → shT k T true i → shT k T false j → i = j := by
  rintro i j n (⟨hi, rfl⟩ | ⟨i0, n0, rfl, rfl, li⟩) (⟨hj, e⟩ | ⟨j0, n1, rfl, e, lj⟩) ti tj
  · exact e
  · omega
  · omega
  · have e' : n0 = n1 := by omega
    subst e'
    have t1 : T true i0 := by
      rcases ti with ti | ⟨i1, e1, t1⟩
      · omega
      · have : i0 = i1 := by omega
        subst this; exact t1
    have t2 : T false j0 := by
      rcases tj with tj | ⟨i1, e1, t1⟩
      · omega
      · have : j0 = i1 := by omega
        subst this; exact t1
    rw [h i0 j0 n0 li lj t1 t2]

/-! ## The check -/

/-- A term of a type that names no place: its value borrows nothing. -/
def Exempt (sg : Sig) (Γ : Ctx) (t : Tm) : Prop := ∃ A ρ, HasType sg Γ t A ρ ∧ Portable sg A

/-- What one may write, the other does not touch. -/
def RawAway (M : MCtx) (a b : Tm) : Prop :=
  ∀ n, (a.touch M true n → ¬ b.touch M false n) ∧ (a.touch M false n → ¬ b.touch M true n)

/-- Two parts of a call do not conflict: one of them gives a value that
borrows nothing, or what one may write the other does not touch. -/
def Away (sg : Sig) (Γ : Ctx) (M : MCtx) (a b : Tm) : Prop :=
  Exempt sg Γ a ∨ Exempt sg Γ b ∨ RawAway M a b

/-- A term without parts. -/
def Tm.Leaf : Tm → Prop
  | .int _ _ => True
  | .bool _ => True
  | .unit => True
  | .text _ => True
  | .dec _ => True
  | .flt _ => True
  | .flt32 _ => True
  | .prim _ _ _ => True
  | .ref _ _ _ => True
  | .brw _ _ => True
  | .mbrw _ _ => True
  | _ => False

mutual
  /-- The borrow check. `M` says what naming each variable reaches. -/
  inductive Bc (sg : Sig) : Ctx → MCtx → Tm → Prop where
    | leaf {Γ M t} : t.Leaf → Bc sg Γ M t
    | var {Γ M i A} : Γ[i]? = some A → A.Usable → Bc sg Γ M (.var i)
    | lam {Γ M κ ps b} :
        Bc sg (ps ++ Γ.map (Ty.mask sg)) (ps.map (Entry.ofTy sg) ++ M) b → Bc sg Γ M (.lam κ ps b)
    | llam {Γ M ps b} :
        Bc sg (ps ++ Γ) (ps.map (Entry.ofTy sg) ++ M) b → Bc sg Γ M (.llam ps b)
    /-- A call: the function and the arguments do not conflict, two by two. -/
    | app {Γ M f args} :
        Bc sg Γ M f → (∀ a, a ∈ args → Bc sg Γ M a) → (f :: args).Pairwise (Away sg Γ M) →
        Bc sg Γ M (.app f args)
    | ite {Γ M c t f} : Bc sg Γ M c → Bc sg Γ M t → Bc sg Γ M f → Bc sg Γ M (.ite c t f)
    | scope {Γ M A i b} :
        Bc sg Γ M i → Bc sg (.place A :: Γ) (Entry.plain :: M) b → Bc sg Γ M (.scope A i b)
    | get {Γ M c} : Bc sg Γ M (.get c)
    | set {Γ M c v} : Bc sg Γ M v → Bc sg Γ M (.set c v)
    | tag {Γ M a t} : Bc sg Γ M t → Bc sg Γ M (.tag a t)
    | proj {Γ M i t} : Bc sg Γ M t → Bc sg Γ M (.proj i t)
    | field {Γ M i b} : Bc sg Γ M b → Bc sg Γ M (.field i b)
    | write {Γ M b v} : Bc sg Γ M b → Bc sg Γ M v → Bc sg Γ M (.write b v)
    | con {Γ M d args c fs} : (∀ f, f ∈ fs → Bc sg Γ M f) → Bc sg Γ M (.con d args c fs)
    | perform {Γ M e args} : (∀ a, a ∈ args → Bc sg Γ M a) → Bc sg Γ M (.perform e args)
    /-- A handler: the `return` arm is a function called on the body's
    value, and in an arm the continuation reaches what the handler
    touches. -/
    | handle {Γ M b ret cls B ρb T ρ} :
        Bc sg Γ M b → HasType sg Γ b B ρb → RetOk sg Γ B ret T ρ →
        (∀ e, e ∈ ρb → Covers sg cls e ∨ e ∈ ρ) → (∀ c, c ∈ cls → ClauseOk sg Γ T ρ c) →
        (∀ r, ret = some r → Bc sg (B :: Γ) (Entry.ofTy sg B :: M) r) →
        (∀ r, ret = some r → Away sg Γ M b (.llam [B] r)) →
        (∀ c, c ∈ cls → BcClause sg Γ M T ρ ((Tm.handle b ret cls).touch M) c) →
        Bc sg Γ M (.handle b ret cls)
    | run {Γ M d n T ρ b} : Bc sg (Γ.map (Ty.mask sg)) M b → Bc sg Γ M (.run d n T ρ b)
    | info {Γ M T ρ b} : Bc sg (Γ.map (Ty.mask sg)) M b → Bc sg Γ M (.info T ρ b)
    | select {Γ M e vs k cls ps R T ρ ρv ρk} :
        sg.op e = some (ps, R) → (∀ p ∈ ps, Portable sg p) → Portable sg R →
        (∀ v ∈ vs, Value v) → HasTypes sg Γ vs ps ρv →
        Value k → HasType sg Γ k (.lfn [R] T ρ) ρk →
        (∀ c, c ∈ cls → ClauseOk sg Γ T ρ c) →
        (∀ v, v ∈ vs → Bc sg Γ M v) → Bc sg Γ M k →
        (∀ c, c ∈ cls → BcClause sg Γ M T ρ (k.touch M) c) →
        Bc sg Γ M (.select e vs k cls)

  /-- An arm: what its patterns bind borrows nothing, and its continuation
  reaches `fp`. -/
  inductive BcClause (sg : Sig) : Ctx → MCtx → Ty → Row → (Bool → Nat → Prop) → Clause → Prop where
    | mk {Γ M T ρ fp e pv pk g b ps R Δ Δk Mk} :
        sg.op e = some (ps, R) → PatsOk sg pv ps Δ →
        ((pk = .bind ∧ Δk = [.lfn [R] T ρ] ∧ Mk = [⟨some true, fp⟩]) ∨
          (pk = .wild ∧ Δk = [] ∧ Mk = [])) →
        Bc sg (Δ ++ Δk ++ Γ) (padM Δ.length (Mk ++ M)) b →
        (∀ g', g = some g' → Bc sg (Δ ++ Δk ++ Γ) (padM Δ.length (Mk ++ M)) g') →
        BcClause sg Γ M T ρ fp (.mk e (pv ++ [pk]) g b)
end


/-! ## Substitution keeps the check -/

/-- What a substitution needs to keep the check of a term that touches at
most `T`: it keeps types, what it puts for a variable reaches what the
variable did (`L`), two variables the term touches are not put for the same
place, and what it puts passes the check. -/
structure SubstBc (sg : Sig) (σ : Nat → Tm) (Γ1 Γ2 : Ctx) (M1 M2 : MCtx)
    (L : Nat → Bool → Nat → Prop) (T : Bool → Nat → Prop) : Prop where
  ok : SubstOk sg σ Γ1 Γ2
  sim : Sim L (fun _ _ => False) σ M1 M2
  inj : ∀ i j n, L i true n → L j false n → T true i → T false j → i = j
  bc : ∀ i A, Γ1[i]? = some A → A.Usable → Bc sg Γ2 M2 (σ i)

abbrev SFam := (Nat → Tm) → Ctx → Ctx → MCtx → MCtx → (Nat → Bool → Nat → Prop) →
  (Bool → Nat → Prop) → Prop

/-- A family of substitutions that stays one under binders and in a
first-class function's body. -/
structure SubstFam (sg : Sig) (G : SFam) : Prop where
  base : ∀ {σ Γ1 Γ2 M1 M2 L T}, G σ Γ1 Γ2 M1 M2 L T → SubstBc sg σ Γ1 Γ2 M1 M2 L T
  ext : ∀ {σ Γ1 Γ2 M1 M2 L T}, G σ Γ1 Γ2 M1 M2 L T → ∀ (Θ : Ctx) (Ξ1 Ξ2 : MCtx),
      Θ.length = Ξ1.length → ERel L Ξ1 Ξ2 →
      G (upN Ξ1.length σ) (Θ ++ Γ1) (Θ ++ Γ2) (Ξ1 ++ M1) (Ξ2 ++ M2) (shL Ξ1.length L)
        (shT Ξ1.length T)
  mask : ∀ {σ Γ1 Γ2 M1 M2 L T}, G σ Γ1 Γ2 M1 M2 L T →
      G σ (Γ1.map (Ty.mask sg)) (Γ2.map (Ty.mask sg)) M1 M2 L T

theorem Away.subst {sg : Sig} {σ : Nat → Tm} {Γ1 Γ2 : Ctx} {M1 M2 : MCtx}
    {L : Nat → Bool → Nat → Prop} {T : Bool → Nat → Prop} (S : SubstBc sg σ Γ1 Γ2 M1 M2 L T)
    {a b : Tm} (ha : ∀ m i, a.touch M1 m i → T m i) (hb : ∀ m i, b.touch M1 m i → T m i)
    (h : Away sg Γ1 M1 a b) : Away sg Γ2 M2 (a.subst σ) (b.subst σ) := by
  rcases h with ⟨A, ρ, ht, hp⟩ | ⟨A, ρ, ht, hp⟩ | hr
  · exact .inl ⟨A, ρ, ht.subst S.ok, hp⟩
  · exact .inr (.inl ⟨A, ρ, ht.subst S.ok, hp⟩)
  · refine .inr (.inr fun n => ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩)
    · rcases Tm.touch_subst0 S.sim h1 with hj | ⟨i, hi, li⟩
      · exact hj
      rcases Tm.touch_subst0 S.sim h2 with hj | ⟨j, hj', lj⟩
      · exact hj
      obtain rfl := S.inj i j n li lj (ha _ _ hi) (hb _ _ hj')
      exact (hr i).1 hi hj'
    · rcases Tm.touch_subst0 S.sim h1 with hj | ⟨i, hi, li⟩
      · exact hj
      rcases Tm.touch_subst0 S.sim h2 with hj | ⟨j, hj', lj⟩
      · exact hj
      obtain rfl := S.inj j i n lj li (hb _ _ hj') (ha _ _ hi)
      exact (hr j).2 hi hj'

theorem Tm.Leaf.subst {t : Tm} (h : t.Leaf) (σ : Nat → Tm) : (t.subst σ).Leaf := by
  cases t with
  | brw n π => simp only [Tm.subst]; cases σ n <;> simp [Tm.brwAt, Tm.Leaf]
  | mbrw n π => simp only [Tm.subst]; cases σ n <;> simp [Tm.mbrwAt, Tm.Leaf]
  | int _ _ => simp [Tm.subst, Tm.Leaf]
  | bool _ => simp [Tm.subst, Tm.Leaf]
  | unit => simp [Tm.subst, Tm.Leaf]
  | text _ => simp [Tm.subst, Tm.Leaf]
  | dec _ => simp [Tm.subst, Tm.Leaf]
  | flt _ => simp [Tm.subst, Tm.Leaf]
  | flt32 _ => simp [Tm.subst, Tm.Leaf]
  | prim _ _ _ => simp [Tm.subst, Tm.Leaf]
  | ref _ _ _ => simp [Tm.subst, Tm.Leaf]
  | _ => simp [Tm.Leaf] at h

theorem Tm.touch_handle {M : MCtx} {m : Bool} {n : Nat} {b : Tm} {ret : Option Tm} {cs : List Clause} :
    (Tm.handle b ret cs).touch M m n ↔
      b.touch M m n ∨ (∃ r, ret = some r ∧ r.touch (padM 1 M) m (n + 1)) ∨ Clauses.touch M m n cs := by
  cases ret <;> simp [Tm.touch]

theorem Tm.subst_handle_map (σ : Nat → Tm) (b : Tm) (ret : Option Tm) (cs : List Clause) :
    (Tm.handle b ret cs).subst σ =
      .handle (b.subst σ) (ret.map (·.subst (up σ))) (cs.map (·.subst σ)) := by
  cases ret <;> simp [Tm.subst]

theorem touch_shT {Ξ M1 : MCtx} {t : Tm} {m : Bool} {i k : Nat} {T : Bool → Nat → Prop}
    (hk : Ξ.length = k) (h : t.touch (Ξ ++ M1) m i) (hfp : ∀ n, FpOut Ξ m n → shT k T m n)
    (hpad : ∀ i0, t.touch (padM k M1) m (i0 + k) → T m i0) : shT k T m i := by
  subst hk
  rcases Tm.touch_real h with hlt | hf | hp
  · exact .inl hlt
  · exact hfp i hf
  · by_cases hi : i < Ξ.length
    · exact .inl hi
    · obtain ⟨i0, rfl⟩ : ∃ i0, i = i0 + Ξ.length := ⟨i - Ξ.length, by omega⟩
      exact .inr ⟨i0, rfl, hpad i0 hp⟩

theorem FpOut_ofTys {sg : Sig} {ps : List Ty} {m : Bool} {n : Nat} :
    ¬ FpOut (ps.map (Entry.ofTy sg)) m n := by
  rintro ⟨p, e, n', he, hf, -⟩
  simp only [List.getElem?_map, Option.map_eq_some_iff] at he
  obtain ⟨A, -, rfl⟩ := he
  exact hf

theorem ofTys_nofp {sg : Sig} (ps : List Ty) :
    ∀ e ∈ ps.map (Entry.ofTy sg), ∀ (m : Bool) (n : Nat), ¬ e.fp m n := by
  intro e he m n hf
  obtain ⟨A, -, rfl⟩ := List.mem_map.mp he
  exact hf

theorem Pat.count_snoc : ∀ (xs : List Pat) (p : Pat), Pat.count (xs ++ [p]) = Pat.count xs + p.binds
  | [], p => by simp [Pat.count]
  | x :: xs, p => by simp only [List.cons_append, Pat.count]; rw [Pat.count_snoc xs p]; omega

theorem touch_mem {M1 : MCtx} {T : Bool → Nat → Prop} {f : Tm} {args : List Tm} {a : Tm}
    (hm : a ∈ f :: args) (hT : ∀ m i, (Tm.app f args).touch M1 m i → T m i) :
    ∀ m i, a.touch M1 m i → T m i := by
  intro m i h
  rcases List.mem_cons.mp hm with rfl | hm
  · exact hT m i (.inl h)
  · exact hT m i (.inr (Tms.touch_iff.mpr ⟨a, hm, h⟩))

mutual
  /-- A substitution of a family keeps the check. -/
  theorem Bc.subst_gen {sg : Sig} {G : SFam} (hG : SubstFam sg G) {Γ1 : Ctx} {M1 : MCtx} {t : Tm}
      (h : Bc sg Γ1 M1 t) : ∀ {σ Γ2 M2 L T}, G σ Γ1 Γ2 M1 M2 L T →
        (∀ m i, t.touch M1 m i → T m i) → Bc sg Γ2 M2 (t.subst σ) := by
    intro σ Γ2 M2 L T g hT
    have S := hG.base g
    match h with
    | .leaf hl => exact .leaf (hl.subst σ)
    | .var hi hu => rw [Tm.subst]; exact S.bc _ _ hi hu
    | .lam (ps := ps) hb =>
        rw [Tm.subst]
        have g' := hG.ext (hG.mask g) ps (ps.map (Entry.ofTy sg)) (ps.map (Entry.ofTy sg))
          (by simp) (ERel.same _ (ofTys_nofp ps))
        simp only [List.length_map] at g'
        refine .lam (Bc.subst_gen hG hb g' ?_)
        intro m i hi
        exact touch_shT (by simp) hi (fun n hf => absurd hf FpOut_ofTys) (fun i0 hp => hT m i0 hp)
    | .llam (ps := ps) hb =>
        rw [Tm.subst]
        have g' := hG.ext g ps (ps.map (Entry.ofTy sg)) (ps.map (Entry.ofTy sg))
          (by simp) (ERel.same _ (ofTys_nofp ps))
        simp only [List.length_map] at g'
        refine .llam (Bc.subst_gen hG hb g' ?_)
        intro m i hi
        exact touch_shT (by simp) hi (fun n hf => absurd hf FpOut_ofTys) (fun i0 hp => hT m i0 hp)
    | .app (f := f) (args := args) hf ha hp =>
        rw [Tm.subst]
        refine .app (Bc.subst_gen hG hf g (fun m i h => hT m i (.inl h))) ?_ ?_
        · intro a' ha'
          obtain ⟨a, hm, rfl⟩ := List.mem_map.mp ha'
          exact Bc.subst_gen hG (ha a hm) g
            (fun m i h => hT m i (.inr (Tms.touch_iff.mpr ⟨a, hm, h⟩)))
        · have e : (f.subst σ :: args.map (·.subst σ)) = (f :: args).map (·.subst σ) := rfl
          rw [e, List.pairwise_map]
          refine hp.imp_of_mem ?_
          intro a b hma hmb hab
          exact hab.subst S (touch_mem hma hT) (touch_mem hmb hT)
    | .ite hc h1 h2 =>
        rw [Tm.subst]
        exact .ite (Bc.subst_gen hG hc g (fun m i h => hT m i (.inl h)))
          (Bc.subst_gen hG h1 g (fun m i h => hT m i (.inr (.inl h))))
          (Bc.subst_gen hG h2 g (fun m i h => hT m i (.inr (.inr h))))
    | .scope (A := A) hi hb =>
        rw [Tm.subst]
        have g' := hG.ext g [.place A] [Entry.plain] [Entry.plain] rfl
          (ERel.same _ (by simp [Entry.plain]))
        refine .scope (Bc.subst_gen hG hi g (fun m i h => hT m i (.inl h)))
          (Bc.subst_gen hG hb g' ?_)
        intro m i hi'
        cases i with
        | zero => exact .inl (by simp)
        | succ i0 => exact .inr ⟨i0, rfl, hT m i0 (.inr hi')⟩
    | .get => rw [Tm.subst]; exact .get
    | .set hv => rw [Tm.subst]; exact .set (Bc.subst_gen hG hv g (fun m i h => hT m i (.inr h)))
    | .tag h1 => rw [Tm.subst]; exact .tag (Bc.subst_gen hG h1 g hT)
    | .proj h1 => rw [Tm.subst]; exact .proj (Bc.subst_gen hG h1 g hT)
    | .field h1 => rw [Tm.subst]; exact .field (Bc.subst_gen hG h1 g hT)
    | .write h1 h2 =>
        rw [Tm.subst]
        exact .write (Bc.subst_gen hG h1 g (fun m i h => hT m i (.inl h)))
          (Bc.subst_gen hG h2 g (fun m i h => hT m i (.inr h)))
    | .con hf =>
        rw [Tm.subst]
        refine .con fun a' ha' => ?_
        obtain ⟨a, hm, rfl⟩ := List.mem_map.mp ha'
        exact Bc.subst_gen hG (hf a hm) g (fun m i h => hT m i (Tms.touch_iff.mpr ⟨a, hm, h⟩))
    | .perform hf =>
        rw [Tm.subst]
        refine .perform fun a' ha' => ?_
        obtain ⟨a, hm, rfl⟩ := List.mem_map.mp ha'
        exact Bc.subst_gen hG (hf a hm) g (fun m i h => hT m i (Tms.touch_iff.mpr ⟨a, hm, h⟩))
    | .handle (b := b) (ret := ret) (cls := cls) (B := B) (T := Th) (ρ := ρh) hb htb hret hrow hcl hr hra hc =>
        rw [Tm.subst_handle_map]
        have hb' := Bc.subst_gen hG hb g (fun m i h => hT m i (Tm.touch_handle.mpr (.inl h)))
        refine .handle (T := Th) (ρ := ρh) hb' (htb.subst S.ok) ?_
          (fun e he => (hrow e he).imp (Covers.subst σ) id)
          ?_ ?_ ?_ ?_
        · cases ret with
          | none => exact hret
          | some r =>
              obtain ⟨ρr, h1, h2⟩ := hret
              exact ⟨ρr, h1.subst (S.ok.up B), h2⟩
        · intro c hc'
          obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc'
          exact (hcl c0 hc0).subst S.ok
        · intro r' hr'
          obtain ⟨r0, rfl, rfl⟩ := Option.map_eq_some_iff.mp hr'
          have g' := hG.ext g [B] [Entry.ofTy sg B] [Entry.ofTy sg B] rfl
            (ERel.same _ (ofTys_nofp [B]))
          refine Bc.subst_gen hG (hr r0 rfl) g' ?_
          intro m i hi
          exact touch_shT (Ξ := [Entry.ofTy sg B]) rfl hi
            (fun n hf => absurd hf (FpOut_ofTys (ps := [B])))
            (fun i0 hp => hT m i0 (Tm.touch_handle.mpr (.inr (.inl ⟨r0, rfl, hp⟩))))
        · intro r' hr'
          obtain ⟨r0, rfl, rfl⟩ := Option.map_eq_some_iff.mp hr'
          have := (hra r0 rfl).subst S
            (fun m i h => hT m i (Tm.touch_handle.mpr (.inl h)))
            (fun m i (h : (Tm.llam [B] r0).touch M1 m i) => hT m i (Tm.touch_handle.mpr
              (.inr (.inl ⟨r0, rfl, by simpa [Tm.touch] using h⟩))))
          rw [Tm.subst] at this
          exact this
        · intro c hc'
          obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc'
          refine BcClause.subst_gen hG (hc c0 hc0) g
            (fun m i h => hT m i (Tm.touch_handle.mpr
              (.inr (.inr (Clauses.touch_iff.mpr ⟨c0, hc0, h⟩))))) hT ?_
          intro m n h
          rw [← Tm.subst_handle_map] at h
          rcases Tm.touch_subst0 S.sim h with hj | h
          · exact hj.elim
          · exact h
    | .run hb => rw [Tm.subst]; exact .run (Bc.subst_gen hG hb (hG.mask g) hT)
    | .info hb => rw [Tm.subst]; exact .info (Bc.subst_gen hG hb (hG.mask g) hT)
    | .select (vs := vs) (k := k) he hp hR hvs hv hk hkt hcl hbv hbk hc =>
        rw [Tm.subst]
        have hbrw : ∀ x ∈ vs ++ [k], BrwOk σ x := by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · obtain ⟨A', ρ', hx'⟩ := hv.mem_typed x hx; exact S.ok.brwOk hx'
          · simp at hx; subst hx; exact S.ok.brwOk hkt
        refine .select he hp hR (fun v hm => ?_) (hv.subst S.ok)
          (hk.subst σ (hbrw _ (by simp))) (hkt.subst S.ok) ?_ ?_
          (Bc.subst_gen hG hbk g (fun m i h => hT m i (.inr (.inl h)))) ?_
        · obtain ⟨v0, hv0, rfl⟩ := List.mem_map.mp hm
          exact (hvs v0 hv0).subst σ (hbrw v0 (by simp [hv0]))
        · intro c hc'
          obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc'
          exact (hcl c0 hc0).subst S.ok
        · intro a' ha'
          obtain ⟨a, hm, rfl⟩ := List.mem_map.mp ha'
          exact Bc.subst_gen hG (hbv a hm) g
            (fun m i h => hT m i (.inl (Tms.touch_iff.mpr ⟨a, hm, h⟩)))
        · intro c hc'
          obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc'
          refine BcClause.subst_gen hG (hc c0 hc0) g
            (fun m i h => hT m i (.inr (.inr (Clauses.touch_iff.mpr ⟨c0, hc0, h⟩))))
            (fun m i h => hT m i (.inr (.inl h))) ?_
          intro m n h
          rcases Tm.touch_subst0 S.sim h with hj | h
          · exact hj.elim
          · exact h

  theorem BcClause.subst_gen {sg : Sig} {G : SFam} (hG : SubstFam sg G) {Γ1 : Ctx} {M1 : MCtx}
      {Tr : Ty} {ρ : Row} {fp1 : Bool → Nat → Prop} {c : Clause}
      (h : BcClause sg Γ1 M1 Tr ρ fp1 c) : ∀ {σ Γ2 M2 L T fp2}, G σ Γ1 Γ2 M1 M2 L T →
        (∀ m i, c.touch M1 m i → T m i) → (∀ m i, fp1 m i → T m i) →
        (∀ m n, fp2 m n → ∃ i, fp1 m i ∧ L i m n) →
        BcClause sg Γ2 M2 Tr ρ fp2 (c.subst σ) := by
    intro σ Γ2 M2 L T fp2 g hT hfp hrel
    match h with
    | .mk (pv := pv) (pk := pk) (g := gd) (b := b) (R := R) (Δ := Δ) (Δk := Δk) (Mk := Mk)
        he hp hk hb hg =>
        obtain ⟨Mk2, hk2, hE, hlen, hcount, hfo⟩ : ∃ Mk2 : MCtx,
            ((pk = .bind ∧ Δk = [.lfn [R] Tr ρ] ∧ Mk2 = [⟨some true, fp2⟩]) ∨
              (pk = .wild ∧ Δk = [] ∧ Mk2 = [])) ∧ ERel L Mk Mk2 ∧ Mk.length = Δk.length ∧
            Pat.count (pv ++ [pk]) = Δ.length + Mk.length ∧
            (∀ m n, FpOut (List.replicate Δ.length Entry.plain ++ Mk) m n →
              ∃ n', n = n' + (Δ.length + Mk.length) ∧ fp1 m n') := by
          rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · refine ⟨[⟨some true, fp2⟩], .inl ⟨rfl, rfl, rfl⟩, ?_, rfl, ?_, ?_⟩
            · refine .cons rfl (fun m n hf => ?_) .nil
              obtain ⟨i, hi, hl⟩ := hrel m n hf
              exact ⟨i, hi, shL_zero.mpr hl⟩
            · rw [Pat.count_snoc, hp.length]; simp [Pat.binds]
            · rintro m n ⟨p, e, n', hpe, hf, rfl⟩
              by_cases hlt : p < Δ.length
              · rw [List.getElem?_append_left (by simpa using hlt)] at hpe
                simp only [List.getElem?_replicate, hlt, ↓reduceIte, Option.some.injEq] at hpe
                subst hpe; exact hf.elim
              · rw [List.getElem?_append_right (by simpa using hlt)] at hpe
                simp only [List.length_replicate] at hpe
                have hp0 : p - Δ.length = 0 := by
                  apply Classical.byContradiction
                  intro hne
                  rw [List.getElem?_eq_none (by simp; omega)] at hpe
                  cases hpe
                rw [hp0] at hpe
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hpe
                subst hpe
                exact ⟨n', by simp; omega, hf⟩
          · refine ⟨[], .inr ⟨rfl, rfl, rfl⟩, .nil, rfl, ?_, ?_⟩
            · rw [Pat.count_snoc, hp.length]; simp [Pat.binds]
            · rintro m n ⟨p, e, n', hpe, hf, rfl⟩
              simp only [List.append_nil] at hpe
              by_cases hlt : p < Δ.length
              · simp only [List.getElem?_replicate, hlt, ↓reduceIte, Option.some.injEq] at hpe
                subst hpe; exact hf.elim
              · simp [List.getElem?_replicate, hlt] at hpe
        have hpl : ∀ e ∈ List.replicate Δ.length Entry.plain, ∀ (m : Bool) (n : Nat), ¬ e.fp m n := by
          intro e he m n hf
          obtain ⟨-, rfl⟩ := List.mem_replicate.mp he
          exact hf
        have g' := hG.ext g (Δ ++ Δk) (List.replicate Δ.length Entry.plain ++ Mk)
          (List.replicate Δ.length Entry.plain ++ Mk2) (by simp [hlen]) (hE.append _ hpl)
        have hΞ : (List.replicate Δ.length Entry.plain ++ Mk).length = Pat.count (pv ++ [pk]) := by
          simp [hcount]
        rw [hΞ] at g'
        have e1 : padM Δ.length (Mk ++ M1) = (List.replicate Δ.length Entry.plain ++ Mk) ++ M1 := by
          simp [padM]
        have e2 : padM Δ.length (Mk2 ++ M2) = (List.replicate Δ.length Entry.plain ++ Mk2) ++ M2 := by
          simp [padM]
        have hT' : ∀ (u : Tm), (∀ m i0, u.touch (padM (Pat.count (pv ++ [pk])) M1) m
            (i0 + Pat.count (pv ++ [pk])) → T m i0) → ∀ m i,
            u.touch ((List.replicate Δ.length Entry.plain ++ Mk) ++ M1) m i →
            shT (Pat.count (pv ++ [pk])) T m i := by
          intro u hu m i hi
          refine touch_shT hΞ hi (fun n hf => ?_) (hu m)
          obtain ⟨n', rfl, hf1⟩ := hfo m n hf
          exact .inr ⟨n', by rw [hcount], hfp m n' hf1⟩
        rw [e1] at hb hg
        cases gd with
        | none =>
            rw [Clause.subst]
            refine .mk he hp hk2 ?_ (fun g' hg' => by cases hg')
            rw [e2]
            exact Bc.subst_gen hG hb g' (hT' b (fun m i0 h => hT m i0 h))
        | some g0 =>
            rw [Clause.subst]
            refine .mk he hp hk2 ?_ (fun g1 hg1 => ?_)
            · rw [e2]
              exact Bc.subst_gen hG hb g' (hT' b (fun m i0 h => hT m i0 (.inr h)))
            · cases hg1
              rw [e2]
              exact Bc.subst_gen hG (hg g0 rfl) g' (hT' g0 (fun m i0 h => hT m i0 (.inl h)))
end


/-! ## Renamings -/

theorem Sim.noJ {L : Nat → Bool → Nat → Prop} {σ : Nat → Tm} {M1 M2 : MCtx} {k : Nat}
    (H : Sim L (shJ k (fun _ _ => False)) σ M1 M2) : Sim L (fun _ _ => False) σ M1 M2 where
  val := fun i m n h => (H.val i m n h).elim (fun ⟨_, _, f⟩ => f.elim) .inr
  plc := fun i c m n h => (H.plc i c m n h).elim (fun ⟨_, _, f⟩ => f.elim) .inr

/-- The renamings that keep types. -/
def GRen (sg : Sig) : SFam := fun σ Γ1 Γ2 M1 M2 L T =>
  ∃ ξ : Nat → Nat, σ = (fun i => .var (ξ i)) ∧ RenOk ξ Γ1 Γ2 ∧
    Sim L (fun _ _ => False) σ M1 M2 ∧
    ∀ i j n, L i true n → L j false n → T true i → T false j → i = j

theorem GRen.fam (sg : Sig) : SubstFam sg (GRen sg) where
  base := by
    rintro σ Γ1 Γ2 M1 M2 L T ⟨ξ, rfl, r, hs, hi⟩
    refine ⟨?_, hs, hi, fun i A hA hu => .var (r i A hA hu.ne_hidden) hu⟩
    intro i A hA
    refine ⟨fun hu => ⟨.var (r i A hA hu.ne_hidden) hu, .inr ⟨_, rfl⟩⟩, fun B hB => ?_⟩
    subst hB
    exact ⟨ξ i, rfl, r i _ hA (Ty.place_ne_hidden _)⟩
  ext := by
    rintro σ Γ1 Γ2 M1 M2 L T ⟨ξ, rfl, r, hs, hi⟩ Θ Ξ1 Ξ2 hl hE
    refine ⟨upRN Ξ1.length ξ, upN_var_ren ξ _, ?_, (hs.ext hE).noJ, inj_sh hi _⟩
    rw [← hl]; exact r.upN Θ
  mask := by
    rintro σ Γ1 Γ2 M1 M2 L T ⟨ξ, rfl, r, hs, hi⟩
    exact ⟨ξ, rfl, r.mask sg, hs, hi⟩

/-- A term moved under more variables passes the check. -/
theorem Bc.weaken {sg : Sig} {Γ : Ctx} {M : MCtx} {t : Tm} (h : Bc sg Γ M t) (Θ : Ctx) (Ξ : MCtx)
    (hl : Θ.length = Ξ.length) : Bc sg (Θ ++ Γ) (Ξ ++ M) (t.ren (· + Ξ.length)) := by
  rw [Tm.ren_as_subst]
  refine Bc.subst_gen (GRen.fam sg) h (L := fun i' _ n => n = i' + Ξ.length)
    (T := fun _ _ => True) ⟨(· + Ξ.length), rfl, ?_, ⟨?_, ?_⟩, ?_⟩ (fun _ _ _ => trivial)
  · intro i A hi _
    show (Θ ++ Γ)[i + Ξ.length]? = some A
    rw [List.getElem?_append_right (by omega)]
    simpa [hl] using hi
  · intro i m n hv
    obtain ⟨n0, rfl, hv'⟩ := VarTouch_app_ge.mp (by simpa only [Tm.touch] using hv)
    exact .inr ⟨n0, hv', rfl⟩
  · intro i c m n hr
    obtain ⟨n0, rfl, hr'⟩ := Ref_app_ge.mp (by simpa only [Tm.placeRef] using hr)
    exact .inr ⟨n0, hr', rfl⟩
  · intro i j n hi hj _ _
    omega

/-! ## Values for variables -/

theorem HasTypes.mem_typed_in {sg : Sig} {Γ : Ctx} : ∀ {ts : List Tm} {As : List Ty} {ρ : Row},
    HasTypes sg Γ ts As ρ → ∀ t ∈ ts, ∃ A ∈ As, ∃ ρ', HasType sg Γ t A ρ'
  | _, _, _, .nil, _, h => by cases h
  | _, _, _, .cons ht hs, t, hm => by
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨_, by simp, _, ht⟩
      · obtain ⟨A, hA, ρ', h'⟩ := HasTypes.mem_typed_in hs t hm
        exact ⟨A, by simp [hA], ρ', h'⟩

/-- A value of a type that names no place passes the check in a
first-class function's body. -/
theorem Bc.mask_value {sg : Sig} {Γ : Ctx} {M : MCtx} {v : Tm} (hv : Value v) :
    ∀ {A : Ty} {ρ : Row}, HasType sg Γ v A ρ → Portable sg A → Bc sg Γ M v →
      Bc sg (Γ.map (Ty.mask sg)) M v := by
  induction hv with
  | int => intro _ _ _ _ _; exact .leaf trivial
  | bool => intro _ _ _ _ _; exact .leaf trivial
  | unit => intro _ _ _ _ _; exact .leaf trivial
  | text => intro _ _ _ _ _; exact .leaf trivial
  | dec => intro _ _ _ _ _; exact .leaf trivial
  | flt => intro _ _ _ _ _; exact .leaf trivial
  | flt32 => intro _ _ _ _ _; exact .leaf trivial
  | prim => intro _ _ _ _ _; exact .leaf trivial
  | brw => intro _ _ _ _ _; exact .leaf trivial
  | mbrw => intro _ _ _ _ _; exact .leaf trivial
  | lam =>
      intro A ρ _ _ hb
      cases hb with
      | leaf hl => exact hl.elim
      | lam hb => exact .lam (by rw [Ctx.mask_mask]; exact hb)
  | llam =>
      intro A ρ h hp _
      obtain ⟨A0, ρ0, hh, -, hc⟩ := h.head
      obtain ⟨-, B, ρl, rfl, -⟩ := hh
      exact (hc.portable hp .lfn).elim
  | info =>
      intro A ρ _ _ hb
      cases hb with
      | leaf hl => exact hl.elim
      | info hb => exact .info (by rw [Ctx.mask_mask]; exact hb)
  | con hfs ih =>
      intro A ρ h hp hb
      obtain ⟨A0, ρ0, hh, -, hc⟩ := h.head
      obtain ⟨cs, F, rfl, hd, hF, hft⟩ := hh
      have hp0 := hc.portable hp
      cases hb with
      | leaf hl => exact hl.elim
      | con hf =>
          refine .con fun f hm => ?_
          obtain ⟨B, hB, ρ', hfB⟩ := hft.mem_typed_in f hm
          exact ih f hm hfB (hp0.field hd (List.mem_of_getElem? hF) hB) (hf f hm)

theorem upN_low (σ : Nat → Tm) : ∀ {k i : Nat}, i < k → upN k σ i = .var i
  | 0, _, h => by omega
  | k + 1, 0, _ => rfl
  | k + 1, i + 1, h => by
      show (upN k σ i).ren Nat.succ = _
      rw [upN_low σ (k := k) (i := i) (by omega)]; simp [Tm.ren]

theorem upN_high (σ : Nat → Tm) : ∀ (k j : Nat), upN k σ (j + k) = (σ j).ren (· + k)
  | 0, j => by
      show σ j = _
      exact (Tm.ren_id (σ j) (fun _ => rfl)).symm
  | k + 1, j => by
      show (upN k σ (j + k)).ren Nat.succ = _
      rw [upN_high σ k j, Tm.ren_ren]
      rfl

/-- The substitutions that keep the check. -/
theorem SubstBc.fam (sg : Sig) : SubstFam sg (SubstBc sg) where
  base := fun g => g
  ext := by
    intro σ Γ1 Γ2 M1 M2 L T S Θ Ξ1 Ξ2 hl hE
    refine ⟨?_, (S.sim.ext hE).noJ, inj_sh S.inj _, ?_⟩
    · rw [← hl]; exact S.ok.upN Θ
    · intro i A hi hu
      by_cases hlt : i < Ξ1.length
      · rw [upN_low σ hlt]
        refine .var ?_ hu
        rw [List.getElem?_append_left (by omega)] at hi ⊢
        exact hi
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + Ξ1.length := ⟨i - Ξ1.length, by omega⟩
        rw [upN_high]
        rw [List.getElem?_append_right (by omega)] at hi
        have hj : Γ1[j]? = some A := by simpa [hl] using hi
        have := (S.bc j A hj hu).weaken Θ Ξ2 (by rw [hl, hE.length])
        rwa [hE.length] at this
  mask := by
    intro σ Γ1 Γ2 M1 M2 L T S
    refine ⟨S.ok.mask, S.sim, S.inj, ?_⟩
    intro i A hi hu
    obtain ⟨hΓ, hp⟩ := Ctx.mask_get hi hu.ne_hidden
    obtain ⟨ht, hvv⟩ := (S.ok i A hΓ).1 hu
    rcases hvv with hv | ⟨j, hj⟩
    · exact Bc.mask_value hv ht hp (S.bc i A hΓ hu)
    · rw [hj] at ht ⊢
      obtain ⟨A0, ρ0, hh, -, hc⟩ := ht.head
      obtain ⟨hj', hu', -⟩ := hh
      exact .var (Ctx.mask_get_portable hj' (hc.portable hp)) hu'

/-- A substitution that keeps the check, on a term. -/
theorem Bc.subst {sg : Sig} {Γ1 Γ2 : Ctx} {M1 M2 : MCtx} {t : Tm} {σ : Nat → Tm}
    {L : Nat → Bool → Nat → Prop} (h : Bc sg Γ1 M1 t)
    (S : SubstBc sg σ Γ1 Γ2 M1 M2 L (fun m i => t.touch M1 m i)) : Bc sg Γ2 M2 (t.subst σ) :=
  Bc.subst_gen (SubstBc.fam sg) h S (fun _ _ h => h)

theorem consAll_low : ∀ (vs : List Tm) (σ : Nat → Tm) (i : Nat) (v : Tm), vs[i]? = some v →
    consAll vs σ i = v
  | [], _, _, _, h => by simp at h
  | w :: vs, σ, 0, v, h => by simp at h; subst h; rfl
  | w :: vs, σ, i + 1, v, h => by
      show consAll vs σ i = v
      exact consAll_low vs σ i v (by simpa using h)

theorem consAll_high : ∀ (vs : List Tm) (σ : Nat → Tm) (j : Nat), consAll vs σ (j + vs.length) = σ j
  | [], _, _ => rfl
  | w :: vs, σ, j => by
      show consAll vs σ (j + vs.length) = σ j
      exact consAll_high vs σ j

/-- Values for the variables of binders keep the check of a body, when
each is what its binder's entry says, two of them are apart, and each is
apart from what the body touches outside the binders. -/
theorem Bc.subst_vals {sg : Sig} {Γ : Ctx} {M Ξ : MCtx} {ps : List Ty} {vs : List Tm} {ρ : Row}
    {t : Tm} (h : Bc sg (ps ++ Γ) (Ξ ++ M) t) (hty : HasTypes sg Γ vs ps ρ)
    (hval : ∀ v ∈ vs, Value v) (hlen : Ξ.length = vs.length) (hbc : ∀ v ∈ vs, Bc sg Γ M v)
    (hmode : ∀ (i : Nat) (v : Tm) (e : Entry) (m : Bool) (n : Nat), vs[i]? = some v → Ξ[i]? = some e → v.touch M m n →
      ∃ c, e.mode = some c ∧ (m = true → c = true))
    (hvv : ∀ (i j : Nat) (vi vj : Tm), i ≠ j → vs[i]? = some vi → vs[j]? = some vj → RawAway M vi vj)
    (hvt : ∀ (i : Nat) (v : Tm) (n : Nat), vs[i]? = some v →
      (v.touch M true n → ¬ t.touch (Ξ ++ M) false (n + vs.length)) ∧
      (v.touch M false n → ¬ t.touch (Ξ ++ M) true (n + vs.length))) :
    Bc sg Γ M (t.subst (consAll vs .var)) := by
  refine h.subst (L := fun i m n => (∃ v, vs[i]? = some v ∧ v.touch M m n) ∨ i = n + vs.length)
    ⟨(SubstOk.var sg Γ).consAll hty hval, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i m n ht
    by_cases hi : i < vs.length
    · obtain ⟨v, hv⟩ : ∃ v, vs[i]? = some v := ⟨vs[i], by simp [hi]⟩
      rw [consAll_low vs _ i v hv] at ht
      obtain ⟨e, he⟩ : ∃ e, Ξ[i]? = some e := ⟨Ξ[i]'(by omega), by simp [hlen, hi]⟩
      obtain ⟨c, hc, hmc⟩ := hmode i v e m n hv he ht
      exact .inr ⟨i, ⟨e, c, by rw [List.getElem?_append_left (by omega)]; exact he, hc, hmc,
        .inl rfl⟩, .inl ⟨v, hv, ht⟩⟩
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + vs.length := ⟨i - vs.length, by omega⟩
      rw [consAll_high] at ht
      refine .inr ⟨n + vs.length, ?_, .inr rfl⟩
      rw [← hlen]
      exact VarTouch_app_ge.mpr ⟨n, rfl, by simpa only [Tm.touch] using ht⟩
  · intro i c m n ht
    by_cases hi : i < vs.length
    · obtain ⟨v, hv⟩ : ∃ v, vs[i]? = some v := ⟨vs[i], by simp [hi]⟩
      rw [consAll_low vs _ i v hv] at ht
      have hvl := hval v (List.mem_of_getElem? hv)
      cases hvl <;> simp [Tm.placeRef] at ht
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + vs.length := ⟨i - vs.length, by omega⟩
      rw [consAll_high] at ht
      refine .inr ⟨n + vs.length, ?_, .inr rfl⟩
      rw [← hlen]
      exact Ref_app_ge.mpr ⟨n, rfl, by simpa only [Tm.placeRef] using ht⟩
  · rintro i j n (⟨vi, hvi, ti⟩ | rfl) (⟨vj, hvj, tj⟩ | rfl) hTi hTj
    · apply Classical.byContradiction
      intro hne
      exact (hvv i j vi vj hne hvi hvj n).1 ti tj
    · exact ((hvt i vi n hvi).1 ti hTj).elim
    · exact ((hvt j vj n hvj).2 tj hTi).elim
    · rfl
  · intro i A hi hu
    by_cases hlt : i < vs.length
    · obtain ⟨v, hv⟩ : ∃ v, vs[i]? = some v := ⟨vs[i], by simp [hlt]⟩
      rw [consAll_low vs _ i v hv]
      exact hbc v (List.mem_of_getElem? hv)
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + vs.length := ⟨i - vs.length, by omega⟩
      rw [consAll_high]
      rw [List.getElem?_append_right (by rw [hty.length]; omega)] at hi
      exact .var (by simpa [hty.length] using hi) hu

end Proto.Nib
