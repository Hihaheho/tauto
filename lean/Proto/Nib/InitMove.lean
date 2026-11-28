import Proto.Nib.Init

/-!
# Moving a checked term (`Proto/Nib/Init.lean`)

What the init check of a term gives for the term elsewhere:

* a value passes in any state that tracks the same places (`Init.value`);
* a term under more variables (`Init.ren_ins`);
* a term whose masked places are given any state (`Init.remask`);
* a term with values put for variables that are not tracked
  (`Init.subst_del`).
-/

namespace Proto.Nib

/-! ## Values -/

mutual
  /-- A value changes no place, and passes in any state that tracks the
  same places; its shadow is a value. -/
  theorem Init.value {os S v s S'} (h : Init os S v s S') (hv : Value v) :
      Value s ∧ ILe S' S ∧ ∀ T T0, SamePat T S → ILe T0 T → Init os T v s T0 := by
    match h with
    | .atom ha hle => exact ⟨hv, hle, fun T T0 _ h0 => .atom ha h0⟩
    | .lam hle hb =>
        exact ⟨.lam, hle, fun T T0 hp h0 =>
          .lam h0 (by rw [h0.mask_eq, hp.mask_eq, ← hle.mask_eq]; exact hb)⟩
    | .llam hle hb =>
        exact ⟨.llam, hle, fun T T0 hp h0 =>
          .llam h0 (by rw [h0.mask_eq, hp.mask_eq, ← hle.mask_eq]; exact hb)⟩
    | .info hle hb =>
        exact ⟨.info, hle, fun T T0 hp h0 =>
          .info h0 (by rw [h0.mask_eq, hp.mask_eq, ← hle.mask_eq]; exact hb)⟩
    | .con h1 =>
        obtain ⟨a, b, c⟩ := h1.values (by cases hv with | con h => exact h)
        exact ⟨.con a, b, fun T T0 hp h0 => .con (c T T0 hp h0)⟩
    | .app _ _ => cases hv
    | .block _ _ => cases hv
    | .lblock _ _ => cases hv
    | .ite _ _ _ => cases hv
    | .scopeD _ _ _ => cases hv
    | .scopeF _ _ _ => cases hv
    | .scopeE _ _ _ _ => cases hv
    | .getFree _ _ => cases hv
    | .getMove _ _ => cases hv
    | .setFree _ _ _ => cases hv
    | .setFill _ _ _ => cases hv
    | .tag _ => cases hv
    | .proj _ => cases hv
    | .perform _ => cases hv
    | .field _ => cases hv
    | .write _ _ => cases hv
    | .handle _ _ _ => cases hv
    | .handleRet _ _ _ _ => cases hv
    | .run _ _ => cases hv
    | .select _ _ _ _ => cases hv

  theorem Inits.values {os S vs ss S'} (h : Inits os S vs ss S') (hv : ∀ v ∈ vs, Value v) :
      (∀ s ∈ ss, Value s) ∧ ILe S' S ∧ ∀ T T0, SamePat T S → ILe T0 T → Inits os T vs ss T0 := by
    match h with
    | .nil hle => exact ⟨by simp, hle, fun T T0 _ h0 => .nil h0⟩
    | .cons h1 h2 =>
        obtain ⟨a1, b1, c1⟩ := h1.value (hv _ (by simp))
        obtain ⟨a2, b2, c2⟩ := h2.values (fun v hm => hv v (by simp [hm]))
        refine ⟨?_, b2.trans b1, fun T T0 hp h0 =>
          .cons (c1 T T hp (.refl T)) (c2 T T0 (hp.trans b1.pat.symm) h0)⟩
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · exact a1
        · exact a2 s hs
end

/-- A value with its shadow, in a state it leaves as it is. -/
def VI (os : OwnSig) (T : IState) (v sv : Tm) : Prop := Value v ∧ Init os T v sv T

theorem VI.shadow {os T v sv} (h : VI os T v sv) : Value sv := (h.2.value h.1).1

theorem VI.at {os T v sv} (h : VI os T v sv) {T' : IState} (hp : SamePat T' T) : VI os T' v sv :=
  ⟨h.1, (h.2.value h.1).2.2 T' T' hp (.refl _)⟩

theorem VI.out {os T v sv} (h : VI os T v sv) {T0 : IState} (h0 : ILe T0 T) : Init os T v sv T0 :=
  (h.2.value h.1).2.2 T T0 (.refl _) h0

theorem VI.of {os S v s S'} (h : Init os S v s S') (hv : Value v) : VI os S v s :=
  ⟨hv, (h.value hv).2.2 S S (.refl _) (.refl _)⟩

theorem VI.occ_le {os T v sv} (h : VI os T v sv) (a : Item) : sv.occ a ≤ v.occ a := h.2.occ_le a

/-- Values with their shadows. -/
inductive VIs (os : OwnSig) (T : IState) : List Tm → List Tm → Prop where
  | nil : VIs os T [] []
  | cons {v sv vs svs} : VI os T v sv → VIs os T vs svs → VIs os T (v :: vs) (sv :: svs)

theorem VIs.length {os T} : ∀ {vs svs}, VIs os T vs svs → svs.length = vs.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [VIs.length h]

theorem VIs.get {os T} : ∀ {vs svs}, VIs os T vs svs → ∀ {j : Nat} {v : Tm}, vs[j]? = some v →
    ∃ sv, svs[j]? = some sv ∧ VI os T v sv
  | _, _, .nil, j, v, h => by simp at h
  | _, _, .cons h1 h2, 0, v, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
      exact ⟨_, rfl, h1⟩
  | _, _, .cons h1 h2, j + 1, v, h => by
      simp only [List.getElem?_cons_succ] at h
      obtain ⟨sv, e, hv⟩ := VIs.get h2 h
      exact ⟨sv, by simpa using e, hv⟩

theorem VIs.get' {os T} : ∀ {vs svs}, VIs os T vs svs → ∀ {j : Nat} {sv : Tm}, svs[j]? = some sv →
    ∃ v, vs[j]? = some v ∧ VI os T v sv
  | _, _, .nil, j, v, h => by simp at h
  | _, _, .cons h1 h2, 0, v, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
      exact ⟨_, rfl, h1⟩
  | _, _, .cons h1 h2, j + 1, v, h => by
      simp only [List.getElem?_cons_succ] at h
      obtain ⟨sv, e, hv⟩ := VIs.get' h2 h
      exact ⟨sv, by simpa using e, hv⟩

theorem VIs.at {os T} {T' : IState} (hp : SamePat T' T) : ∀ {vs svs}, VIs os T vs svs → VIs os T' vs svs
  | _, _, .nil => .nil
  | _, _, .cons h1 h2 => .cons (h1.at hp) (VIs.at hp h2)

theorem VIs.values {os T} : ∀ {vs svs}, VIs os T vs svs → ∀ v ∈ vs, Value v
  | _, _, .nil, v, h => by simp at h
  | _, _, .cons h1 h2, v, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact h1.1
      · exact VIs.values h2 v h

theorem VIs.inits {os T} : ∀ {vs svs}, VIs os T vs svs → ∀ {T0}, ILe T0 T → Inits os T vs svs T0
  | _, _, .nil, _, h0 => .nil h0
  | _, _, .cons h1 h2, _, h0 => .cons h1.2 (VIs.inits h2 h0)

theorem VIs.append {os T} : ∀ {vs svs ws sws}, VIs os T vs svs → VIs os T ws sws →
    VIs os T (vs ++ ws) (svs ++ sws)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons h1 h2, h => .cons h1 (VIs.append h2 h)

theorem VIs.set {os T} : ∀ {vs svs}, VIs os T vs svs → ∀ {j : Nat} {v sv : Tm}, VI os T v sv →
    VIs os T (vs.set j v) (svs.set j sv)
  | _, _, .nil, _, _, _, _ => .nil
  | _, _, .cons h1 h2, 0, _, _, h => .cons h h2
  | _, _, .cons h1 h2, j + 1, _, _, h => .cons h1 (VIs.set h2 h)

theorem VIs.occ_le {os T} (a : Item) : ∀ {vs svs}, VIs os T vs svs → Tms.occ a svs ≤ Tms.occ a vs
  | _, _, .nil => Nat.le_refl _
  | _, _, .cons h1 h2 => by
      simp only [Tms.occ]; exact Nat.add_le_add (h1.occ_le a) (VIs.occ_le a h2)

/-- Checked values, one by one. -/
theorem Inits.vis {os S vs ss S'} (h : Inits os S vs ss S') (hv : ∀ v ∈ vs, Value v) :
    VIs os S vs ss := by
  match h with
  | .nil _ => exact .nil
  | .cons h1 h2 =>
      have b1 := (h1.value (hv _ (by simp))).2.1
      exact .cons (VI.of h1 (hv _ (by simp)))
        (VIs.at b1.pat.symm (h2.vis (fun v hm => hv v (by simp [hm]))))

/-! ## Under more variables -/

/-- The state with `m` variables put in at `k`, in the states `Q`. -/
def iins (k m : Nat) (Q S : IState) : IState :=
  fun i => if i < k then S i else if i < k + m then Q (i - k) else S (i - m)

theorem insR_lt {k m i : Nat} (h : i < k) : upRN k (· + m) i = i := upRN_lt k _ i h

theorem insR_ge {k m i : Nat} (h : k ≤ i) : upRN k (· + m) i = i + m := by
  have e : i = (i - k) + k := by omega
  rw [e, upRN_add]; omega

theorem upRN_upRN (ξ : Nat → Nat) (k : Nat) : ∀ n, upRN n (upRN k ξ) = upRN (k + n) ξ
  | 0 => rfl
  | n + 1 => by
      show upR (upRN n (upRN k ξ)) = upR (upRN (k + n) ξ)
      rw [upRN_upRN ξ k n]

theorem iins_at (k m : Nat) (Q S : IState) (i : Nat) : iins k m Q S (upRN k (· + m) i) = S i := by
  by_cases h : i < k
  · rw [insR_lt h]; simp [iins, h]
  · rw [insR_ge (by omega)]
    have h1 : ¬ i + m < k := by omega
    have h2 : ¬ i + m < k + m := by omega
    simp [iins, h1, h2]

theorem ILe.iins {S' S : IState} (h : ILe S' S) (k m : Nat) (Q : IState) :
    ILe (iins k m Q S') (iins k m Q S) := by
  intro i; simp only [Proto.Nib.iins]; split
  · exact h i
  · split
    · exact .inl rfl
    · exact h _

theorem iins_imask (k m : Nat) (Q S : IState) : imask (iins k m Q S) = iins k m (imask Q) (imask S) := by
  funext i; simp only [imask, iins]; split
  · rfl
  · split <;> rfl

theorem iins_ipad (k m n : Nat) (Q S : IState) : ipad n (iins k m Q S) = iins (k + n) m Q (ipad n S) := by
  funext i; simp only [ipad, iins]
  by_cases h1 : i < n
  · have : i < k + n := by omega
    simp [h1, this]
  · by_cases h2 : i - n < k
    · have : i < k + n := by omega
      simp [h1, h2, this]
    · have a : ¬ i < k + n := by omega
      by_cases h3 : i - n < k + m
      · have b : i < k + n + m := by omega
        have c : i - n - k = i - (k + n) := by omega
        simp [h1, h2, a, h3, b, c]
      · have b : ¬ i < k + n + m := by omega
        have c : ¬ i - m < n := by omega
        have d : i - n - m = i - m - n := by omega
        simp [h1, h2, a, h3, b, c, d]

theorem iins_icons (k m : Nat) (Q S : IState) (x : Option PSt) :
    icons x (iins k m Q S) = iins (k + 1) m Q (icons x S) := by
  funext i
  cases i with
  | zero => simp [icons, iins]
  | succ i =>
      simp only [icons, iins]
      by_cases h1 : i < k
      · have : i + 1 < k + 1 := by omega
        simp [h1, this]
      · have a : ¬ i + 1 < k + 1 := by omega
        by_cases h2 : i < k + m
        · have b : i + 1 < k + 1 + m := by omega
          have c : i + 1 - (k + 1) = i - k := by omega
          simp [h1, a, h2, b, c]
        · have b : ¬ i + 1 < k + 1 + m := by omega
          have c : i + 1 - m = (i - m) + 1 := by omega
          simp [h1, a, h2, b, c]

theorem iins_itail (k m : Nat) (Q S : IState) : itail (iins (k + 1) m Q S) = iins k m Q (itail S) := by
  have := iins_icons k m Q (itail S) (S 0)
  have e : icons (S 0) (itail S) = S := by funext i; cases i <;> rfl
  rw [e] at this
  rw [← this]; rfl

theorem ipad_idrop_low {n : Nat} {S : IState} (h : ∀ i, i < n → S i = none) : ipad n (idrop n S) = S := by
  funext i; simp only [ipad, idrop]; split
  · rename_i hi; exact (h i hi).symm
  · congr 1; omega

theorem iins_idrop (k m n : Nat) (Q S : IState) :
    idrop n (iins (k + n) m Q S) = iins k m Q (idrop n S) := by
  funext i; simp only [idrop, iins]
  by_cases h1 : i < k
  · have : i + n < k + n := by omega
    simp [h1, this]
  · have a : ¬ i + n < k + n := by omega
    by_cases h2 : i < k + m
    · have b : i + n < k + n + m := by omega
      have c : i + n - (k + n) = i - k := by omega
      simp [h1, a, h2, b, c]
    · have b : ¬ i + n < k + n + m := by omega
      have c : i + n - m = i - m + n := by omega
      simp [h1, a, h2, b, c]

theorem iins_iset (k m : Nat) (Q S : IState) (i : Nat) (x : Option PSt) :
    iset (iins k m Q S) (upRN k (· + m) i) x = iins k m Q (iset S i x) := by
  funext j
  by_cases hj : j = upRN k (· + m) i
  · subst hj; rw [iins_at]; simp [iset]
  · simp only [iset, hj, if_false, iins]
    by_cases h1 : j < k
    · have : j ≠ i := by intro e; subst e; exact hj (insR_lt h1).symm
      simp [h1, this]
    · by_cases h2 : j < k + m
      · simp [h1, h2]
      · have : j - m ≠ i := by
          intro e; apply hj; rw [insR_ge (by omega)]; omega
        simp [h1, h2, this]

theorem Tm.IsAtom.ren {t : Tm} (h : t.IsAtom) (ξ : Nat → Nat) : (t.ren ξ).IsAtom := by
  cases t <;> simp_all [Tm.IsAtom, Tm.ren]

theorem Tm.ren_eq_var {c : Tm} {ξ : Nat → Nat} {i : Nat} (e : c.ren ξ = .var i) :
    ∃ j, c = .var j ∧ ξ j = i := by
  cases c <;> simp [Tm.ren] at e
  exact ⟨_, rfl, e⟩

mutual
  /-- A checked term under `m` more variables, in any states. -/
  theorem Init.ren_ins {os S t s S'} (h : Init os S t s S') : ∀ k m Q,
      Init os (iins k m Q S) (t.ren (upRN k (· + m))) (s.ren (upRN k (· + m))) (iins k m Q S') := by
    intro k m Q
    match h with
    | .atom ha hle => exact .atom (ha.ren _) (hle.iins k m Q)
    | .lam (ps := ps) hle hb =>
        have hb' := hb.ren_ins (k + ps.length) m (imask Q)
        rw [← upRN_upRN, ← iins_ipad, ← iins_imask] at hb'
        simp only [Tm.ren]
        exact .lam (hle.iins k m Q) hb'
    | .llam (ps := ps) hle hb =>
        have hb' := hb.ren_ins (k + ps.length) m (imask Q)
        rw [← upRN_upRN, ← iins_ipad, ← iins_imask] at hb'
        simp only [Tm.ren]
        exact .llam (hle.iins k m Q) hb'
    | .app h1 h2 =>
        simp only [Tm.ren]
        exact .app (h1.ren_ins k m Q) (h2.ren_ins k m Q)
    | .block (ps := ps) h1 h2 =>
        have h2' := h2.ren_ins (k + ps.length) m Q
        rw [← upRN_upRN, ← iins_ipad] at h2'
        simp only [Tm.ren]
        rw [← iins_idrop]
        exact .block (h1.ren_ins k m Q) h2'
    | .lblock (ps := ps) h1 h2 =>
        have h2' := h2.ren_ins (k + ps.length) m Q
        rw [← upRN_upRN, ← iins_ipad] at h2'
        simp only [Tm.ren]
        rw [← iins_idrop]
        exact .lblock (h1.ren_ins k m Q) h2'
    | .ite h1 h2 h3 =>
        simp only [Tm.ren]
        exact .ite (h1.ren_ins k m Q) (h2.ren_ins k m Q) (h3.ren_ins k m Q)
    | .scopeD h1 hd h2 =>
        have h2' := h2.ren_ins (k + 1) m Q
        rw [← iins_icons] at h2'
        simp only [Tm.ren]
        rw [← iins_itail]
        exact .scopeD (h1.ren_ins k m Q) hd h2'
    | .scopeF h1 hd h2 =>
        have h2' := h2.ren_ins (k + 1) m Q
        rw [← iins_icons] at h2'
        simp only [Tm.ren]
        rw [← iins_itail]
        exact .scopeF (h1.ren_ins k m Q) hd h2'
    | .scopeE h1 hv hd h2 =>
        have h2' := h2.ren_ins (k + 1) m Q
        rw [← iins_icons] at h2'
        simp only [Tm.ren]
        rw [← iins_itail]
        exact .scopeE (h1.ren_ins k m Q) (hv.ren _) hd h2'
    | .getFree h1 hc =>
        simp only [Tm.ren]
        refine .getFree (h1.ren_ins k m Q) ?_
        intro i e
        obtain ⟨j, rfl, rfl⟩ := Tm.ren_eq_var e
        rw [iins_at]; exact hc j rfl
    | .getMove hle hf =>
        simp only [Tm.ren]
        rw [← iins_iset]
        exact .getMove (hle.iins k m Q) (by rw [iins_at]; exact hf)
    | .setFree h1 h2 hc =>
        simp only [Tm.ren]
        refine .setFree (h1.ren_ins k m Q) (h2.ren_ins k m Q) ?_
        intro i e
        obtain ⟨j, rfl, rfl⟩ := Tm.ren_eq_var e
        rw [iins_at]; exact hc j rfl
    | .setFill h1 hs hm =>
        simp only [Tm.ren]
        rw [← iins_iset]
        exact .setFill (h1.ren_ins k m Q) (by rw [iins_at]; exact hs) hm
    | .tag h1 => simp only [Tm.ren]; exact .tag (h1.ren_ins k m Q)
    | .con h1 => simp only [Tm.ren]; exact .con (h1.ren_ins k m Q)
    | .proj h1 => simp only [Tm.ren]; exact .proj (h1.ren_ins k m Q)
    | .perform h1 => simp only [Tm.ren]; exact .perform (h1.ren_ins k m Q)
    | .field h1 => simp only [Tm.ren]; exact .field (h1.ren_ins k m Q)
    | .write h1 h2 => simp only [Tm.ren]; exact .write (h1.ren_ins k m Q) (h2.ren_ins k m Q)
    | .handle hle hb hc =>
        have hb' := hb.ren_ins k m (imask Q)
        have hc' := hc.ren_ins k m (imask Q)
        rw [← iins_imask] at hb' hc'
        simp only [Tm.ren_handle, renRet]
        exact .handle (hle.iins k m Q) hb' hc'
    | .handleRet hle hb hr hc =>
        have hb' := hb.ren_ins k m (imask Q)
        have hr' := hr.ren_ins (k + 1) m (imask Q)
        have hc' := hc.ren_ins k m (imask Q)
        rw [← iins_imask] at hb' hc'
        rw [← iins_icons, ← iins_imask] at hr'
        simp only [Tm.ren_handle, renRet]
        exact .handleRet (hle.iins k m Q) hb' hr' hc'
    | .run hle hb =>
        have hb' := hb.ren_ins k m (imask Q)
        rw [← iins_imask] at hb'
        simp only [Tm.ren]
        exact .run (hle.iins k m Q) hb'
    | .info hle hb =>
        have hb' := hb.ren_ins k m (imask Q)
        rw [← iins_imask] at hb'
        simp only [Tm.ren]
        exact .info (hle.iins k m Q) hb'
    | .select hle hv hk hc =>
        have hv' := hv.ren_ins k m (imask Q)
        have hk' := hk.ren_ins k m (imask Q)
        have hc' := hc.ren_ins k m (imask Q)
        rw [← iins_imask] at hv' hk' hc'
        simp only [Tm.ren]
        exact .select (hle.iins k m Q) hv' hk' hc'

  theorem Inits.ren_ins {os S ts ss S'} (h : Inits os S ts ss S') : ∀ k m Q,
      Inits os (iins k m Q S) (ts.map (·.ren (upRN k (· + m)))) (ss.map (·.ren (upRN k (· + m))))
        (iins k m Q S') := by
    intro k m Q
    match h with
    | .nil hle => exact .nil (hle.iins k m Q)
    | .cons h1 h2 => exact .cons (h1.ren_ins k m Q) (h2.ren_ins k m Q)

  theorem InitCl.ren_ins {os M c c'} (h : InitCl os M c c') : ∀ k m Q,
      InitCl os (iins k m Q M) (c.ren (upRN k (· + m))) (c'.ren (upRN k (· + m))) := by
    intro k m Q
    match h with
    | .plain (ps := ps) hb =>
        have hb' := hb.ren_ins (k + Pat.count ps) m Q
        rw [← upRN_upRN, ← iins_ipad] at hb'
        simp only [Clause.ren]
        exact .plain hb'
    | .guard (ps := ps) hg hb =>
        have hb' := hb.ren_ins (k + Pat.count ps) m Q
        have hg' := hg.ren_ins (k + Pat.count ps) m Q
        rw [← upRN_upRN, ← iins_ipad] at hb' hg'
        simp only [Clause.ren]
        exact .guard hg' hb'

  theorem InitCls.ren_ins {os M cs cs'} (h : InitCls os M cs cs') : ∀ k m Q,
      InitCls os (iins k m Q M) (cs.map (·.ren (upRN k (· + m)))) (cs'.map (·.ren (upRN k (· + m)))) := by
    intro k m Q
    match h with
    | .nil => exact .nil
    | .cons h1 h2 => exact .cons (h1.ren_ins k m Q) (h2.ren_ins k m Q)
end

theorem iins_zero_self (n : Nat) (H : IState) : iins 0 n H (idrop n H) = H := by
  funext i; simp only [iins, idrop]
  by_cases h : i < n
  · simp [h]
  · have : i - n + n = i := by omega
    simp [h, this]

/-- A value where `n` more variables are around. -/
theorem VI.push {os P v sv} (h : VI os P v sv) {n : Nat} {H : IState}
    (hp : SamePat (idrop n H) P) : VI os H (v.ren (· + n)) (sv.ren (· + n)) := by
  have h1 := (h.at hp).2.ren_ins 0 n H
  rw [iins_zero_self] at h1
  exact ⟨h.1.ren _, h1⟩

/-! ## Masked places, in any state -/

/-- `T` is `S` but for its masked places. -/
def Agree (S T : IState) : Prop := ∀ i, S i ≠ some .masked → T i = S i

/-- The state after a term that ran from `S` to `S'`, run from `T`: the
masked places are as they were. -/
def remask (S T S' : IState) : IState := fun i => if S i = some .masked then T i else S' i

theorem remask_le {S S0 T : IState} (hle : ILe S0 S) (hA : Agree S T) : ILe (remask S T S0) T := by
  intro i; simp only [remask]; split
  · exact .inl rfl
  · rename_i h; rw [hA i h]; exact hle i

theorem remask_agree {S S1 : IState} (T : IState) (hs : SameShape S1 S) : Agree S1 (remask S T S1) := by
  intro i h
  have : S i ≠ some .masked := fun e => h ((hs i).2.2 e)
  simp [remask, this]

theorem remask_remask {S S1 : IState} (T S2 : IState) (hs : SameShape S1 S) :
    remask S1 (remask S T S1) S2 = remask S T S2 := by
  funext i; simp only [remask]
  by_cases h : S i = some .masked
  · simp [h, (hs i).2.2 h]
  · have : S1 i ≠ some .masked := fun e => h ((hs i).2.1 e)
    simp [h, this]

theorem Agree.imask {S S0 T : IState} (hA : Agree S T) (hle : ILe S0 S) :
    Agree (imask S0) (imask (remask S T S0)) := by
  intro i h
  have h0 : S0 i = none := by
    cases e : S0 i with
    | none => rfl
    | some st => simp [Proto.Nib.imask, e] at h
  have hS : S i = none := hle.none_of h0
  have : S i ≠ some .masked := by rw [hS]; simp
  simp [Proto.Nib.imask, remask, this, h0]

theorem Agree.ipad {S T : IState} (hA : Agree S T) (n : Nat) : Agree (ipad n S) (ipad n T) := by
  intro i h; simp only [Proto.Nib.ipad] at h ⊢; split
  · rfl
  · rename_i hi; simp only [hi, if_false] at h; exact hA _ h

theorem Agree.icons {S T : IState} (hA : Agree S T) (x : Option PSt) : Agree (icons x S) (icons x T) := by
  intro i h
  cases i with
  | zero => rfl
  | succ i => exact hA i h

theorem idrop_remask (n : Nat) (S T X : IState) :
    idrop n (remask (ipad n S) (ipad n T) X) = remask S T (idrop n X) := by
  funext i
  have h : ¬ i + n < n := by omega
  simp [idrop, remask, ipad, h]

theorem remask_iset {S : IState} (T S0 : IState) {i : Nat} (x : Option PSt) (h : S i ≠ some .masked) :
    remask S T (iset S0 i x) = iset (remask S T S0) i x := by
  funext j; simp only [remask, iset]
  by_cases hj : j = i
  · subst hj; simp [h]
  · simp [hj]

mutual
  /-- The masked places of a checked term are not looked at: they may be
  in any state, tracked or not. -/
  theorem Init.remask {os S t s S'} (h : Init os S t s S') : ∀ T, Agree S T →
      Init os T t s (remask S T S') := by
    intro T hA
    match h with
    | .atom ha hle => exact .atom ha (remask_le hle hA)
    | .lam hle hb => exact .lam (remask_le hle hA) (hb.remask _ ((hA.imask hle).ipad _))
    | .llam hle hb => exact .llam (remask_le hle hA) (hb.remask _ ((hA.imask hle).ipad _))
    | .app (S1 := S1) (S2 := S2) h1 h2 =>
        have a := h1.remask T hA
        have b := h2.remask _ (remask_agree T h1.shape)
        rw [remask_remask T S2 h1.shape] at b
        exact .app a b
    | .block (S1 := S1) (X := X) (ps := ps) h1 h2 =>
        have a := h1.remask T hA
        have b := h2.remask _ ((remask_agree T h1.shape).ipad ps.length)
        have e : Proto.Nib.remask S T (idrop ps.length X) =
            idrop ps.length (Proto.Nib.remask (ipad ps.length S1)
              (ipad ps.length (Proto.Nib.remask S T S1)) X) := by
          rw [idrop_remask, remask_remask T _ h1.shape]
        rw [e]; exact .block a b
    | .lblock (S1 := S1) (X := X) (ps := ps) h1 h2 =>
        have a := h1.remask T hA
        have b := h2.remask _ ((remask_agree T h1.shape).ipad ps.length)
        have e : Proto.Nib.remask S T (idrop ps.length X) =
            idrop ps.length (Proto.Nib.remask (ipad ps.length S1)
              (ipad ps.length (Proto.Nib.remask S T S1)) X) := by
          rw [idrop_remask, remask_remask T _ h1.shape]
        rw [e]; exact .lblock a b
    | .ite (S2 := S2) h1 h2 h3 =>
        have a := h1.remask T hA
        have b := h2.remask _ (remask_agree T h1.shape)
        have c := h3.remask _ (remask_agree T h1.shape)
        rw [remask_remask T S2 h1.shape] at b c
        exact .ite a b c
    | .scopeD (S1 := S1) (X := X) h1 hd h2 =>
        have a := h1.remask T hA
        have b := h2.remask _ ((remask_agree T h1.shape).icons none)
        have e : Proto.Nib.remask S T (itail X) =
            itail (Proto.Nib.remask (icons none S1) (icons none (Proto.Nib.remask S T S1)) X) := by
          rw [← remask_remask T (itail X) h1.shape]; rfl
        rw [e]; exact .scopeD a hd b
    | .scopeF (S1 := S1) (X := X) h1 hd h2 =>
        have a := h1.remask T hA
        have b := h2.remask _ ((remask_agree T h1.shape).icons (some .full))
        have e : Proto.Nib.remask S T (itail X) =
            itail (Proto.Nib.remask (icons (some .full) S1)
              (icons (some .full) (Proto.Nib.remask S T S1)) X) := by
          rw [← remask_remask T (itail X) h1.shape]; rfl
        rw [e]; exact .scopeF a hd b
    | .scopeE (S1 := S1) (X := X) h1 hv hd h2 =>
        have a := h1.remask T hA
        have b := h2.remask _ ((remask_agree T h1.shape).icons (some .empty))
        have e : Proto.Nib.remask S T (itail X) =
            itail (Proto.Nib.remask (icons (some .empty) S1)
              (icons (some .empty) (Proto.Nib.remask S T S1)) X) := by
          rw [← remask_remask T (itail X) h1.shape]; rfl
        rw [e]; exact .scopeE a hv hd b
    | .getFree h1 hc =>
        refine .getFree (h1.remask T hA) (fun i e => ?_)
        rw [hA i (by rw [hc i e]; simp)]; exact hc i e
    | .getMove (S0 := S0) (i := i) hle hf =>
        have hS : S i = some .full := by
          rcases hle i with e | ⟨e, _⟩
          · rw [← e]; exact hf
          · rw [hf] at e; cases e
        have hm : S i ≠ some .masked := by rw [hS]; simp
        rw [remask_iset T S0 _ hm]
        exact .getMove (remask_le hle hA) (by simp [Proto.Nib.remask, hm, hf])
    | .setFree (S2 := S2) h1 h2 hc =>
        have a := h1.remask T hA
        have b := h2.remask _ (remask_agree T h1.shape)
        rw [remask_remask T S2 h1.shape] at b
        refine .setFree a b (fun i e => ?_)
        rw [hA i (by rw [hc i e]; simp)]; exact hc i e
    | .setFill (S1 := S1) (i := i) (st := st) h1 hs hm =>
        have hS : S i ≠ some .masked := by
          intro e
          have := (h1.shape i).2.2 e
          rw [hs] at this; cases this; exact hm rfl
        rw [remask_iset T S1 _ hS]
        exact .setFill (h1.remask T hA) (by simp [Proto.Nib.remask, hS, hs]) hm
    | .tag h1 => exact .tag (h1.remask T hA)
    | .con h1 => exact .con (h1.remask T hA)
    | .proj h1 => exact .proj (h1.remask T hA)
    | .perform h1 => exact .perform (h1.remask T hA)
    | .field h1 => exact .field (h1.remask T hA)
    | .write (S2 := S2) h1 h2 =>
        have a := h1.remask T hA
        have b := h2.remask _ (remask_agree T h1.shape)
        rw [remask_remask T S2 h1.shape] at b
        exact .write a b
    | .handle hle hb hc =>
        exact .handle (remask_le hle hA) (hb.remask _ (hA.imask hle)) (hc.remask _ (hA.imask hle))
    | .handleRet hle hb hr hc =>
        exact .handleRet (remask_le hle hA) (hb.remask _ (hA.imask hle))
          (hr.remask _ ((hA.imask hle).icons none)) (hc.remask _ (hA.imask hle))
    | .run hle hb => exact .run (remask_le hle hA) (hb.remask _ (hA.imask hle))
    | .info hle hb => exact .info (remask_le hle hA) (hb.remask _ (hA.imask hle))
    | .select hle hv hk hc =>
        exact .select (remask_le hle hA) (hv.remask _ (hA.imask hle)) (hk.remask _ (hA.imask hle))
          (hc.remask _ (hA.imask hle))

  theorem Inits.remask {os S ts ss S'} (h : Inits os S ts ss S') : ∀ T, Agree S T →
      Inits os T ts ss (remask S T S') := by
    intro T hA
    match h with
    | .nil hle => exact .nil (remask_le hle hA)
    | .cons (S2 := S2) h1 h2 =>
        have a := h1.remask T hA
        have b := h2.remask _ (remask_agree T h1.shape)
        rw [remask_remask T S2 h1.shape] at b
        exact .cons a b

  theorem InitCl.remask {os M c c'} (h : InitCl os M c c') : ∀ M', Agree M M' → InitCl os M' c c' := by
    intro M' hA
    match h with
    | .plain hb => exact .plain (hb.remask _ (hA.ipad _))
    | .guard hg hb => exact .guard (hg.remask _ (hA.ipad _)) (hb.remask _ (hA.ipad _))

  theorem InitCls.remask {os M cs cs'} (h : InitCls os M cs cs') : ∀ M', Agree M M' →
      InitCls os M' cs cs' := by
    intro M' hA
    match h with
    | .nil => exact .nil
    | .cons h1 h2 => exact .cons (h1.remask M' hA) (h2.remask M' hA)
end

theorem agree_of_mask {S0 T : IState} (hp : SamePat T S0) : Agree (imask S0) T := by
  intro i h
  have := hp i
  cases e : S0 i with
  | none => rw [e] at this; simp only [imask, e, Option.map_none]; cases hT : T i <;> simp_all
  | some st => simp [imask, e] at h

theorem remask_of_mask {S0 T Y : IState} (hp : SamePat T S0) (hs : SameShape Y (imask S0)) :
    remask (imask S0) T Y = T := by
  funext i; simp only [remask]; split
  · rfl
  · rename_i h
    have h0 : imask S0 i = none := by
      cases e : S0 i with
      | none => simp [imask, e]
      | some st => simp [imask, e] at h
    rw [(hs i).1.2 h0, ← h0]; exact (agree_of_mask hp i h).symm

/-- What is checked with the places masked passes where they are in any
state, and leaves them as they are. -/
theorem Init.unmask {os S0 t s Y} (h : Init os (imask S0) t s Y) {T : IState} (hp : SamePat T S0) :
    Init os T t s T := by
  have := h.remask T (agree_of_mask hp)
  rwa [remask_of_mask hp h.shape] at this

theorem Inits.unmask {os S0 ts ss Y} (h : Inits os (imask S0) ts ss Y) {T : IState} (hp : SamePat T S0) :
    Inits os T ts ss T := by
  have := h.remask T (agree_of_mask hp)
  rwa [remask_of_mask hp h.shape] at this

/-! ## Values for variables -/

/-- The state without the `n` variables from `k`. -/
def idel (k n : Nat) (S : IState) : IState := fun i => if i < k then S i else S (i + n)

theorem ILe.idel {S' S : IState} (h : ILe S' S) (k n : Nat) : ILe (idel k n S') (idel k n S) := by
  intro i; simp only [Proto.Nib.idel]; split
  · exact h i
  · exact h _

theorem idel_imask (k n : Nat) (S : IState) : imask (idel k n S) = idel k n (imask S) := by
  funext i; simp only [imask, idel]; split <;> rfl

theorem idel_ipad (k n m : Nat) (S : IState) : ipad m (idel k n S) = idel (k + m) n (ipad m S) := by
  funext i; simp only [ipad, idel]
  by_cases h1 : i < m
  · have : i < k + m := by omega
    simp [h1, this]
  · by_cases h2 : i - m < k
    · have : i < k + m := by omega
      simp [h1, h2, this]
    · have a : ¬ i < k + m := by omega
      have b : ¬ i + n < m := by omega
      have c : i - m + n = i + n - m := by omega
      simp [h1, h2, a, b, c]

theorem idel_icons (k n : Nat) (S : IState) (x : Option PSt) :
    icons x (idel k n S) = idel (k + 1) n (icons x S) := by
  funext i
  cases i with
  | zero => simp [icons, idel]
  | succ i =>
      simp only [icons, idel]
      by_cases h1 : i < k
      · have : i + 1 < k + 1 := by omega
        simp [h1, this]
      · have a : ¬ i + 1 < k + 1 := by omega
        have c : i + 1 + n = (i + n) + 1 := by omega
        simp [h1, a, c]

theorem idel_itail (k n : Nat) (S : IState) : itail (idel (k + 1) n S) = idel k n (itail S) := by
  have := idel_icons k n (itail S) (S 0)
  have e : icons (S 0) (itail S) = S := by funext i; cases i <;> rfl
  rw [e] at this
  rw [← this]; rfl

theorem idel_idrop (k n m : Nat) (S : IState) : idrop m (idel (k + m) n S) = idel k n (idrop m S) := by
  funext i; simp only [idrop, idel]
  by_cases h1 : i < k
  · have : i + m < k + m := by omega
    simp [h1, this]
  · have a : ¬ i + m < k + m := by omega
    have c : i + m + n = i + n + m := by omega
    simp [h1, a, c]

theorem idrop_idel (k n : Nat) (S : IState) : idrop k (idel k n S) = idrop (k + n) S := by
  funext i
  have a : ¬ i + k < k := by omega
  have c : i + k + n = i + (k + n) := by omega
  simp [idrop, idel, a, c]

theorem idel_iset_low (k n : Nat) (S : IState) {i : Nat} (x : Option PSt) (h : i < k) :
    idel k n (iset S i x) = iset (idel k n S) i x := by
  funext j; simp only [idel, iset]
  by_cases h1 : j < k
  · simp [h1]
  · have a : j + n ≠ i := by omega
    have b : j ≠ i := by omega
    simp [h1, a, b]

theorem idel_iset_high (k n : Nat) (S : IState) (j : Nat) (x : Option PSt) :
    idel k n (iset S (j + n + k) x) = iset (idel k n S) (j + k) x := by
  funext i; simp only [idel, iset]
  by_cases h1 : i < k
  · have a : i ≠ j + n + k := by omega
    have b : i ≠ j + k := by omega
    simp [h1, a, b]
  · by_cases h2 : i = j + k
    · subst h2
      have : j + k + n = j + n + k := by omega
      simp [h1, this]
    · have a : i + n ≠ j + n + k := by omega
      simp [h1, h2, a]

/-- What `upN k (consAll vs var)` puts for a variable: itself below `k`,
a value in the segment, a variable `vs.length` lower above it. -/
theorem subDel_cases (k : Nat) (vs svs : List Tm) (hl : svs.length = vs.length) (i : Nat) :
    (i < k ∧ upN k (consAll vs .var) i = .var i ∧ upN k (consAll svs .var) i = .var i) ∨
    (∃ j v, i = j + k ∧ vs[j]? = some v ∧ upN k (consAll vs .var) i = v.ren (· + k) ∧
      ∀ sv, svs[j]? = some sv → upN k (consAll svs .var) i = sv.ren (· + k)) ∨
    (∃ j, i = j + vs.length + k ∧ upN k (consAll vs .var) i = .var (j + k) ∧
      upN k (consAll svs .var) i = .var (j + k)) := by
  by_cases h1 : i < k
  · exact .inl ⟨h1, upN_low _ h1, upN_low _ h1⟩
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + k := ⟨i - k, by omega⟩
    by_cases h2 : j < vs.length
    · refine .inr (.inl ⟨j, vs[j], rfl, by simp, ?_, ?_⟩)
      · rw [upN_high, consAll_low vs _ j vs[j] (by simp)]
      · intro sv hsv
        rw [upN_high, consAll_low svs _ j sv hsv]
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + vs.length := ⟨j - vs.length, by omega⟩
      refine .inr (.inr ⟨j', rfl, ?_, ?_⟩)
      · rw [upN_high, consAll_high]; simp [Tm.ren]
      · rw [upN_high, ← hl, consAll_high]; simp [Tm.ren]

/-- Values for the `vs.length` variables from `k`, which are not tracked. -/
structure SubOk (os : OwnSig) (k : Nat) (vs svs : List Tm) (S : IState) : Prop where
  seg : ∀ j, k ≤ j → j < k + vs.length → S j = none
  vals : ∃ P, SamePat (idrop (k + vs.length) S) P ∧ VIs os P vs svs

theorem SubOk.shape {os k vs svs S S1} (h : SubOk os k vs svs S) (hs : SameShape S1 S) :
    SubOk os k vs svs S1 := by
  obtain ⟨P, hp, hv⟩ := h.vals
  exact ⟨fun j a b => (hs j).1.2 (h.seg j a b), P,
    SamePat.trans (fun i => hs.pat (i + (k + vs.length))) hp, hv⟩

theorem SubOk.imask {os k vs svs S} (h : SubOk os k vs svs S) : SubOk os k vs svs (imask S) := by
  obtain ⟨P, hp, hv⟩ := h.vals
  refine ⟨fun j a b => by simp [Proto.Nib.imask, h.seg j a b], P, ?_, hv⟩
  exact SamePat.trans (fun i => imask_pat S (i + (k + vs.length))) hp

theorem upN_upN' (σ : Nat → Tm) (k n : Nat) : upN n (upN k σ) = upN (k + n) σ := by
  rw [upN_upN, Nat.add_comm]

theorem SubOk.icons {os k vs svs S} (h : SubOk os k vs svs S) (x : Option PSt) :
    SubOk os (k + 1) vs svs (icons x S) := by
  obtain ⟨P, hp, hv⟩ := h.vals
  refine ⟨?_, P, ?_, hv⟩
  · intro j a b
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    exact h.seg j' (by omega) (by omega)
  · intro i
    have := hp i
    simp only [idrop] at this ⊢
    have e : i + (k + 1 + vs.length) = (i + (k + vs.length)) + 1 := by omega
    rw [e]; exact this

theorem SubOk.ipad {os k vs svs S} (h : SubOk os k vs svs S) (m : Nat) :
    SubOk os (k + m) vs svs (ipad m S) := by
  obtain ⟨P, hp, hv⟩ := h.vals
  refine ⟨?_, P, ?_, hv⟩
  · intro j a b
    have h1 : ¬ j < m := by omega
    simp only [Proto.Nib.ipad, h1, if_false]
    exact h.seg _ (by omega) (by omega)
  · intro i
    have := hp i
    simp only [idrop, Proto.Nib.ipad] at this ⊢
    have h1 : ¬ i + (k + m + vs.length) < m := by omega
    have e : i + (k + m + vs.length) - m = i + (k + vs.length) := by omega
    simp only [h1, if_false, e]; exact this

theorem Value.brwAt {v : Tm} (h : Value v) (π : List Nat) : v.brwAt π = .unit := by
  cases h <;> rfl

theorem Value.mbrwAt {v : Tm} (h : Value v) (π : List Nat) : v.mbrwAt π = .unit := by
  cases h <;> rfl

theorem Tm.subst_eq_var {c : Tm} {σ : Nat → Tm} {i : Nat} (e : c.subst σ = .var i) :
    ∃ j, c = .var j := by
  cases c with
  | var j => exact ⟨j, rfl⟩
  | brw n π =>
      simp only [Tm.subst] at e
      cases h : σ n <;> simp [h, Tm.brwAt] at e
  | mbrw n π =>
      simp only [Tm.subst] at e
      cases h : σ n <;> simp [h, Tm.mbrwAt] at e
  | handle b r cs => cases r <;> simp [Tm.subst] at e
  | _ => simp [Tm.subst] at e

/-- A variable under the substitution, as a checked term. -/
theorem SubOk.var {os k vs svs S S0} (h : SubOk os k vs svs S) (hle : ILe S0 S) (i : Nat) :
    Init os (idel k vs.length S) (upN k (consAll vs .var) i) (upN k (consAll svs .var) i)
      (idel k vs.length S0) := by
  obtain ⟨P, hp, hv⟩ := h.vals
  rcases subDel_cases k vs svs hv.length i with ⟨_, e1, e2⟩ | ⟨j, v, rfl, hj, e1, e2⟩ | ⟨j, rfl, e1, e2⟩
  · rw [e1, e2]; exact .atom trivial (hle.idel _ _)
  · obtain ⟨sv, hsv, hvi⟩ := hv.get hj
    rw [e1, e2 sv hsv]
    have := hvi.push (n := k) (H := idel k vs.length S) (by rw [idrop_idel]; exact hp)
    exact this.out (hle.idel _ _)
  · rw [e1, e2]; exact .atom trivial (hle.idel _ _)

theorem SubOk.brw {os k vs svs S S0} (h : SubOk os k vs svs S) (hle : ILe S0 S) (i : Nat) (π : List Nat) :
    Init os (idel k vs.length S) ((upN k (consAll vs .var) i).brwAt π)
      ((upN k (consAll svs .var) i).brwAt π) (idel k vs.length S0) ∧
    Init os (idel k vs.length S) ((upN k (consAll vs .var) i).mbrwAt π)
      ((upN k (consAll svs .var) i).mbrwAt π) (idel k vs.length S0) := by
  obtain ⟨P, hp, hv⟩ := h.vals
  rcases subDel_cases k vs svs hv.length i with ⟨_, e1, e2⟩ | ⟨j, v, rfl, hj, e1, e2⟩ | ⟨j, rfl, e1, e2⟩
  · rw [e1, e2]; exact ⟨.atom trivial (hle.idel _ _), .atom trivial (hle.idel _ _)⟩
  · obtain ⟨sv, hsv, hvi⟩ := hv.get hj
    rw [e1, e2 sv hsv, (hvi.1.ren _).brwAt, (hvi.shadow.ren _).brwAt, (hvi.1.ren _).mbrwAt,
      (hvi.shadow.ren _).mbrwAt]
    exact ⟨.atom trivial (hle.idel _ _), .atom trivial (hle.idel _ _)⟩
  · rw [e1, e2]; exact ⟨.atom trivial (hle.idel _ _), .atom trivial (hle.idel _ _)⟩

/-- A tracked place's variable is not in the segment, and stays a variable. -/
theorem SubOk.place {os k vs svs S} (h : SubOk os k vs svs S) {i : Nat} (hi : S i ≠ none) :
    ∃ i', upN k (consAll vs .var) i = .var i' ∧ upN k (consAll svs .var) i = .var i' ∧
      (∀ x S0, idel k vs.length (iset S0 i x) = iset (idel k vs.length S0) i' x) ∧
      ∀ S0 : IState, idel k vs.length S0 i' = S0 i := by
  obtain ⟨P, hp, hv⟩ := h.vals
  rcases subDel_cases k vs svs hv.length i with ⟨hk, e1, e2⟩ | ⟨j, v, rfl, hj, e1, e2⟩ | ⟨j, rfl, e1, e2⟩
  · exact ⟨i, e1, e2, fun x S0 => idel_iset_low k _ S0 x hk, fun S0 => by simp [idel, hk]⟩
  · have := (List.getElem?_eq_some_iff.mp hj).1
    exact absurd (h.seg (j + k) (by omega) (by omega)) hi
  · refine ⟨j + k, e1, e2, fun x S0 => idel_iset_high k _ S0 j x, fun S0 => ?_⟩
    have a : ¬ j + k < k := by omega
    have c : j + k + vs.length = j + vs.length + k := by omega
    simp [idel, a, c]

/-- An untracked variable under the substitution names no tracked place. -/
theorem SubOk.free {os k vs svs S} (h : SubOk os k vs svs S) {c : Tm} {i' : Nat}
    (hc : ∀ i, c = .var i → S i = none) (e : c.subst (upN k (consAll vs .var)) = .var i') :
    idel k vs.length S i' = none := by
  obtain ⟨i, rfl⟩ := Tm.subst_eq_var e
  simp only [Tm.subst] at e
  obtain ⟨P, hp, hv⟩ := h.vals
  rcases subDel_cases k vs svs hv.length i with ⟨hk, e1, _⟩ | ⟨j, v, rfl, hj, e1, _⟩ | ⟨j, rfl, e1, _⟩
  · rw [e1] at e; cases e; simp only [idel, hk, if_true]; exact hc _ rfl
  · rw [e1] at e
    have hvv := ((hv.get hj).choose_spec.2.1).ren (· + k)
    rw [e] at hvv; cases hvv
  · rw [e1] at e; cases e
    have a : ¬ j + k < k := by omega
    have c : j + k + vs.length = j + vs.length + k := by omega
    simp only [idel, a, if_false, c]; exact hc _ rfl

theorem ILe.ne_none {S' S : IState} (h : ILe S' S) {i : Nat} {st : PSt} (e : S' i = some st) :
    S i ≠ none := by
  intro e2
  rcases h i with e3 | ⟨_, e3⟩
  · rw [e, e2] at e3; cases e3
  · rw [e2] at e3; cases e3

mutual
  /-- Values put for variables that are not tracked: the term passes
  without them. -/
  theorem Init.subst_del {os S t s S'} (h : Init os S t s S') : ∀ k vs svs, SubOk os k vs svs S →
      Init os (idel k vs.length S) (t.subst (upN k (consAll vs .var)))
        (s.subst (upN k (consAll svs .var))) (idel k vs.length S') := by
    intro k vs svs hK
    match h with
    | .atom (t := t) ha hle =>
        cases t with
        | var i => simp only [Tm.subst]; exact hK.var hle i
        | brw i π => simp only [Tm.subst]; exact (hK.brw hle i π).1
        | mbrw i π => simp only [Tm.subst]; exact (hK.brw hle i π).2
        | int _ _ => simp only [Tm.subst]; exact .atom trivial (hle.idel _ _)
        | bool _ => simp only [Tm.subst]; exact .atom trivial (hle.idel _ _)
        | unit => simp only [Tm.subst]; exact .atom trivial (hle.idel _ _)
        | text _ => simp only [Tm.subst]; exact .atom trivial (hle.idel _ _)
        | dec _ => simp only [Tm.subst]; exact .atom trivial (hle.idel _ _)
        | flt _ => simp only [Tm.subst]; exact .atom trivial (hle.idel _ _)
        | flt32 _ => simp only [Tm.subst]; exact .atom trivial (hle.idel _ _)
        | prim _ _ _ => simp only [Tm.subst]; exact .atom trivial (hle.idel _ _)
        | ref _ _ _ => simp only [Tm.subst]; exact .atom trivial (hle.idel _ _)
        | _ => exact absurd ha (by simp [Tm.IsAtom])
    | .lam (ps := ps) hle hb =>
        have hb' := hb.subst_del (k + ps.length) vs svs (((hK.shape hle.shape).imask).ipad _)
        rw [← upN_upN', ← upN_upN', ← idel_ipad, ← idel_imask] at hb'
        simp only [Tm.subst]
        exact .lam (hle.idel _ _) hb'
    | .llam (ps := ps) hle hb =>
        have hb' := hb.subst_del (k + ps.length) vs svs (((hK.shape hle.shape).imask).ipad _)
        rw [← upN_upN', ← upN_upN', ← idel_ipad, ← idel_imask] at hb'
        simp only [Tm.subst]
        exact .llam (hle.idel _ _) hb'
    | .app h1 h2 =>
        simp only [Tm.subst]
        exact .app (h1.subst_del k vs svs hK) (h2.subst_del k vs svs (hK.shape h1.shape))
    | .block (ps := ps) h1 h2 =>
        have h2' := h2.subst_del (k + ps.length) vs svs ((hK.shape h1.shape).ipad _)
        rw [← upN_upN', ← upN_upN', ← idel_ipad] at h2'
        simp only [Tm.subst]
        rw [← idel_idrop]
        exact .block (h1.subst_del k vs svs hK) h2'
    | .lblock (ps := ps) h1 h2 =>
        have h2' := h2.subst_del (k + ps.length) vs svs ((hK.shape h1.shape).ipad _)
        rw [← upN_upN', ← upN_upN', ← idel_ipad] at h2'
        simp only [Tm.subst]
        rw [← idel_idrop]
        exact .lblock (h1.subst_del k vs svs hK) h2'
    | .ite h1 h2 h3 =>
        simp only [Tm.subst]
        exact .ite (h1.subst_del k vs svs hK) (h2.subst_del k vs svs (hK.shape h1.shape))
          (h3.subst_del k vs svs (hK.shape h1.shape))
    | .scopeD h1 hd h2 =>
        have h2' := h2.subst_del (k + 1) vs svs ((hK.shape h1.shape).icons _)
        rw [← idel_icons] at h2'
        simp only [Tm.subst]
        rw [← idel_itail]
        exact .scopeD (h1.subst_del k vs svs hK) hd h2'
    | .scopeF h1 hd h2 =>
        have h2' := h2.subst_del (k + 1) vs svs ((hK.shape h1.shape).icons _)
        rw [← idel_icons] at h2'
        simp only [Tm.subst]
        rw [← idel_itail]
        exact .scopeF (h1.subst_del k vs svs hK) hd h2'
    | .scopeE h1 hv hd h2 =>
        have h2' := h2.subst_del (k + 1) vs svs ((hK.shape h1.shape).icons _)
        rw [← idel_icons] at h2'
        simp only [Tm.subst]
        rw [← idel_itail]
        exact .scopeE (h1.subst_del k vs svs hK) (hv.subst_any _) hd h2'
    | .getFree h1 hc =>
        simp only [Tm.subst]
        exact .getFree (h1.subst_del k vs svs hK) (fun i e => hK.free hc e)
    | .getMove (S0 := S0) (i := i) hle hf =>
        obtain ⟨i', e1, e2, e3, e4⟩ := hK.place (hle.ne_none hf)
        simp only [Tm.subst]
        rw [e1, e2, e3]
        exact .getMove (hle.idel _ _) (by rw [e4]; exact hf)
    | .setFree h1 h2 hc =>
        simp only [Tm.subst]
        exact .setFree (h1.subst_del k vs svs hK) (h2.subst_del k vs svs (hK.shape h1.shape))
          (fun i e => hK.free hc e)
    | .setFill (S1 := S1) (i := i) h1 hs hm =>
        obtain ⟨i', e1, e2, e3, e4⟩ := hK.place (S := S) (i := i) (by
          intro e
          have := (h1.shape i).1.2 e
          rw [hs] at this; cases this)
        simp only [Tm.subst]
        rw [e1, e2, e3]
        exact .setFill (h1.subst_del k vs svs hK) (by rw [e4]; exact hs) hm
    | .tag h1 => simp only [Tm.subst]; exact .tag (h1.subst_del k vs svs hK)
    | .con h1 => simp only [Tm.subst]; exact .con (h1.subst_del k vs svs hK)
    | .proj h1 => simp only [Tm.subst]; exact .proj (h1.subst_del k vs svs hK)
    | .perform h1 => simp only [Tm.subst]; exact .perform (h1.subst_del k vs svs hK)
    | .field h1 => simp only [Tm.subst]; exact .field (h1.subst_del k vs svs hK)
    | .write h1 h2 =>
        simp only [Tm.subst]
        exact .write (h1.subst_del k vs svs hK) (h2.subst_del k vs svs (hK.shape h1.shape))
    | .handle hle hb hc =>
        have hM := (hK.shape hle.shape).imask
        have hb' := hb.subst_del k vs svs hM
        have hc' := hc.subst_del k vs svs hM
        rw [← idel_imask] at hb' hc'
        simp only [Tm.subst]
        exact .handle (hle.idel _ _) hb' hc'
    | .handleRet hle hb hr hc =>
        have hM := (hK.shape hle.shape).imask
        have hb' := hb.subst_del k vs svs hM
        have hr' := hr.subst_del (k + 1) vs svs (hM.icons none)
        have hc' := hc.subst_del k vs svs hM
        rw [← idel_imask] at hb' hc'
        rw [← idel_icons, ← idel_imask] at hr'
        simp only [Tm.subst]
        exact .handleRet (hle.idel _ _) hb' hr' hc'
    | .run hle hb =>
        have hb' := hb.subst_del k vs svs (hK.shape hle.shape).imask
        rw [← idel_imask] at hb'
        simp only [Tm.subst]
        exact .run (hle.idel _ _) hb'
    | .info hle hb =>
        have hb' := hb.subst_del k vs svs (hK.shape hle.shape).imask
        rw [← idel_imask] at hb'
        simp only [Tm.subst]
        exact .info (hle.idel _ _) hb'
    | .select hle hv hk hc =>
        have hM := (hK.shape hle.shape).imask
        have hv' := hv.subst_del k vs svs hM
        have hk' := hk.subst_del k vs svs hM
        have hc' := hc.subst_del k vs svs hM
        rw [← idel_imask] at hv' hk' hc'
        simp only [Tm.subst]
        exact .select (hle.idel _ _) hv' hk' hc'

  theorem Inits.subst_del {os S ts ss S'} (h : Inits os S ts ss S') : ∀ k vs svs, SubOk os k vs svs S →
      Inits os (idel k vs.length S) (ts.map (·.subst (upN k (consAll vs .var))))
        (ss.map (·.subst (upN k (consAll svs .var)))) (idel k vs.length S') := by
    intro k vs svs hK
    match h with
    | .nil hle => exact .nil (hle.idel _ _)
    | .cons h1 h2 =>
        exact .cons (h1.subst_del k vs svs hK) (h2.subst_del k vs svs (hK.shape h1.shape))

  theorem InitCl.subst_del {os M c c'} (h : InitCl os M c c') : ∀ k vs svs, SubOk os k vs svs M →
      InitCl os (idel k vs.length M) (c.subst (upN k (consAll vs .var)))
        (c'.subst (upN k (consAll svs .var))) := by
    intro k vs svs hK
    match h with
    | .plain (ps := ps) hb =>
        have hb' := hb.subst_del (k + Pat.count ps) vs svs (hK.ipad _)
        rw [← upN_upN', ← upN_upN', ← idel_ipad] at hb'
        simp only [Clause.subst]
        exact .plain hb'
    | .guard (ps := ps) hg hb =>
        have hb' := hb.subst_del (k + Pat.count ps) vs svs (hK.ipad _)
        have hg' := hg.subst_del (k + Pat.count ps) vs svs (hK.ipad _)
        rw [← upN_upN', ← upN_upN', ← idel_ipad] at hb' hg'
        simp only [Clause.subst]
        exact .guard hg' hb'

  theorem InitCls.subst_del {os M cs cs'} (h : InitCls os M cs cs') : ∀ k vs svs, SubOk os k vs svs M →
      InitCls os (idel k vs.length M) (cs.map (·.subst (upN k (consAll vs .var))))
        (cs'.map (·.subst (upN k (consAll svs .var)))) := by
    intro k vs svs hK
    match h with
    | .nil => exact .nil
    | .cons h1 h2 => exact .cons (h1.subst_del k vs svs hK) (h2.subst_del k vs svs hK)
end

end Proto.Nib
