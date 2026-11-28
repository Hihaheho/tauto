import Proto.Nib.InitMove

/-!
# The init check, around a hole (`Proto/Nib/Init.lean`)

What the check of a term in frames gives for the term in their hole, and
what it takes to put another term there (`plug_init_inv`); values moved out
of places (`VI.lower`); a function's body run where it is called
(`Init.run_body`).
-/

namespace Proto.Nib

/-! ## A body, run in place -/

theorem idel_zero (n : Nat) (S : IState) : idel 0 n S = idrop n S := by
  funext i; simp [idel, idrop]

/-- A body checked with the places around it masked runs where they are in
any state, with values for its parameters. -/
theorem Init.run_body {os n S1 S2 b b' X vs svs} (hb : Init os (ipad n (imask S1)) b b' X)
    (hp : SamePat S2 S1) (hn : vs.length = n) (hvs : VIs os S2 vs svs) :
    Init os S2 (b.subst (consAll vs .var)) (b'.subst (consAll svs .var)) S2 := by
  subst hn
  have h1 := hb.remask _ ((agree_of_mask hp).ipad vs.length)
  have hK : SubOk os 0 vs svs (ipad vs.length S2) := by
    refine ⟨fun j _ hj => ?_, S2, ?_, hvs⟩
    · have : j < vs.length := by omega
      simp [ipad, this]
    · rw [Nat.zero_add, idrop_ipad]; exact .refl _
  have h2 := h1.subst_del 0 vs svs hK
  have e1 : idel 0 vs.length (ipad vs.length S2) = S2 := by rw [idel_zero, idrop_ipad]
  have e2 : idel 0 vs.length (Proto.Nib.remask (ipad vs.length (imask S1)) (ipad vs.length S2) X) = S2 := by
    rw [idel_zero, idrop_remask]
    refine remask_of_mask hp ?_
    have := hb.shape.idrop vs.length
    rwa [idrop_ipad] at this
  rw [e1, e2] at h2
  exact h2

theorem ipad_zero (S : IState) : ipad 0 S = S := by
  funext i; simp [ipad]

theorem ipad_one (S : IState) : ipad 1 S = icons none S := by
  funext i; cases i <;> simp [ipad, icons]

/-! ## Values, out of places -/

theorem VIs.units (os : OwnSig) (T : IState) : ∀ n, VIs os T (List.replicate n .unit) (List.replicate n .unit)
  | 0 => .nil
  | n + 1 => .cons ⟨.unit, .atom trivial (.refl T)⟩ (VIs.units os T n)

theorem consAll_units_occ (n : Nat) (d c : Nat) (i : Nat) :
    (consAll (List.replicate n Tm.unit) .var i).occ (.tok d c) = 0 := by
  by_cases h : i < n
  · rw [consAll_lt _ _ i .unit (by simp [h])]; rfl
  · rw [consAll_ge _ _ i (by simp; omega)]; simp [Tm.occ]

/-- A value that names no variable, moved out of `n` variables: it passes
where the places it does not track stay untracked. -/
theorem VI.lower {os H v s} (h : VI os H v s) (hc : ∀ ξ, v.ren ξ = v) {n : Nat} {T : IState}
    (hT : ∀ i, H (i + n) = none → T i = none) :
    ∃ s', VI os T v s' ∧ ∀ d c, s'.occ (.tok d c) ≤ s.occ (.tok d c) := by
  have h0 := h.at (imask_pat H)
  have hA : Agree (imask H) (ipad n T) := by
    intro i hi
    have h0 : H i = none := by
      cases e : H i with
      | none => rfl
      | some st => simp [imask, e] at hi
    simp only [imask, h0, Option.map_none, ipad]
    split
    · rfl
    · have e : i = (i - n) + n := by omega
      rw [e] at h0; exact hT _ h0
  have h1 := VI.of (h0.2.remask _ hA) h.1
  have hK : SubOk os 0 (List.replicate n .unit) (List.replicate n .unit) (ipad n T) := by
    refine ⟨fun j _ hj => ?_, T, ?_, VIs.units os T n⟩
    · have : j < n := by simpa using hj
      simp [ipad, this]
    · simp only [List.length_replicate, Nat.zero_add]; rw [idrop_ipad]; exact .refl _
  have h2 := h1.2.subst_del 0 _ _ hK
  simp only [List.length_replicate] at h2
  rw [idel_zero, idrop_ipad] at h2
  have ev : v.subst (upN 0 (consAll (List.replicate n .unit) .var)) = v := by
    show v.subst (consAll (List.replicate n .unit) .var) = v
    conv => lhs; rw [← hc (· + n)]
    rw [Tm.subst_ren]
    have : (consAll (List.replicate n Tm.unit) Tm.var ∘ fun x => x + n) = Tm.var := by
      funext i
      have := consAll_high (List.replicate n Tm.unit) .var i
      simpa using this
    rw [this, Tm.subst_var]
  rw [ev] at h2
  refine ⟨_, VI.of h2 h.1, fun d c => ?_⟩
  have key := Tm.occ_subst_le d c s (consAll (List.replicate n .unit) .var) []
    (fun i => by rw [consAll_units_occ]; exact Nat.zero_le _)
  show (s.subst (consAll (List.replicate n .unit) .var)).occ (.tok d c) ≤ _
  simpa [dot] using key

theorem VIs.lower {os H} {n : Nat} {T : IState} (hT : ∀ i, H (i + n) = none → T i = none) :
    ∀ {vs svs}, VIs os H vs svs → (∀ v ∈ vs, ∀ ξ, v.ren ξ = v) →
      ∃ svs', VIs os T vs svs' ∧ ∀ d c, Tms.occ (.tok d c) svs' ≤ Tms.occ (.tok d c) svs
  | _, _, .nil, _ => ⟨[], .nil, fun _ _ => Nat.le_refl _⟩
  | _, _, .cons h1 h2, hc => by
      obtain ⟨s', a, b⟩ := h1.lower (hc _ (by simp)) hT
      obtain ⟨ss', a2, b2⟩ := VIs.lower hT h2 (fun v hv => hc v (by simp [hv]))
      exact ⟨s' :: ss', .cons a a2, fun d c => by
        simp only [Tms.occ]; exact Nat.add_le_add (b d c) (b2 d c)⟩

/-! ## Parts of values -/

theorem VI.con_inv {os T d args c fs s} (h : VI os T (.con d args c fs) s) :
    ∃ fs', s = .con d args c fs' ∧ VIs os T fs fs' := by
  obtain ⟨hv, hi⟩ := h
  cases hi with
  | atom ha _ => exact ha.elim
  | con h1 => exact ⟨_, rfl, h1.vis (by cases hv with | con h => exact h)⟩

theorem VIs.con {os T d args c fs fs'} (h : VIs os T fs fs') : VI os T (.con d args c fs) (.con d args c fs') :=
  ⟨.con h.values, .con (h.inits (.refl T))⟩

theorem VI.getAt {os T} : ∀ (π : List Nat) {w sw u : Tm}, VI os T w sw → w.getAt π = some u →
    ∃ su, VI os T u su
  | [], w, sw, u, hw, h => by
      simp only [Tm.getAt, Option.some.injEq] at h; subst h; exact ⟨sw, hw⟩
  | i :: π, w, sw, u, hw, h => by
      cases w with
      | con d args c fs =>
          obtain ⟨fs', rfl, hfs⟩ := hw.con_inv
          simp only [Tm.getAt] at h
          cases hi : fs[i]? with
          | none => simp [hi] at h
          | some w1 =>
              simp only [hi, Option.bind_some] at h
              obtain ⟨sw1, _, h1⟩ := hfs.get hi
              exact VI.getAt π h1 h
      | _ => simp [Tm.getAt] at h

theorem VI.setAt {os T} : ∀ (π : List Nat) {w sw v sv w' : Tm}, VI os T w sw → VI os T v sv →
    w.setAt π v = some w' → ∃ sw', VI os T w' sw' ∧ ∀ a, sw'.occ a ≤ sw.occ a + sv.occ a
  | [], w, sw, v, sv, w', _, hv, h => by
      simp only [Tm.setAt, Option.some.injEq] at h; subst h
      exact ⟨sv, hv, fun a => by omega⟩
  | i :: π, w, sw, v, sv, w', hw, hv, h => by
      cases w with
      | con d args c fs =>
          obtain ⟨fs', rfl, hfs⟩ := hw.con_inv
          simp only [Tm.setAt] at h
          cases hi : fs[i]? with
          | none => simp [hi] at h
          | some w1 =>
              simp only [hi] at h
              cases h1 : w1.setAt π v with
              | none => simp [h1] at h
              | some w1' =>
                  simp only [h1, Option.map_some, Option.some.injEq] at h; subst h
                  obtain ⟨sw1, hsw1, hw1⟩ := hfs.get hi
                  obtain ⟨sw1', hw1', hle⟩ := VI.setAt π hw1 hv h1
                  refine ⟨.con d args c (fs'.set i sw1'), (hfs.set hw1').con, fun a => ?_⟩
                  have := Tms.occ_set_le (a := a) (k := sv.occ a) (hle a) hsw1
                  simp only [Tm.occ]; omega
      | _ => simp [Tm.setAt] at h

mutual
  /-- What a pattern takes from a checked value is checked values, whose
  shadows hold no more than the value's. -/
  theorem Pat.take_vi {os T} : ∀ (p : Pat) {v sv : Tm} {bs : List Tm}, VI os T v sv →
      p.take v = some bs → ∃ sbs, VIs os T bs sbs ∧ ∀ a, Tms.occ a sbs ≤ sv.occ a
    | .bind, v, sv, bs, hv, h => by
        simp only [Pat.take, Option.some.injEq] at h; subst h
        exact ⟨[sv], .cons hv .nil, fun a => by simp [Tms.occ]⟩
    | .wild, _, _, bs, _, h => by
        simp only [Pat.take, Option.some.injEq] at h; subst h
        exact ⟨[], .nil, fun a => by simp [Tms.occ]⟩
    | .int _ _, _, _, bs, _, h => by
        simp only [Pat.take] at h; split at h <;> cases h
        exact ⟨[], .nil, fun a => by simp [Tms.occ]⟩
    | .bool _, _, _, bs, _, h => by
        simp only [Pat.take] at h; split at h <;> cases h
        exact ⟨[], .nil, fun a => by simp [Tms.occ]⟩
    | .text _, _, _, bs, _, h => by
        simp only [Pat.take] at h; split at h <;> cases h
        exact ⟨[], .nil, fun a => by simp [Tms.occ]⟩
    | .narrow _, v, sv, bs, hv, h => by
        obtain rfl := Pat.take_narrow h
        exact ⟨[sv], .cons hv .nil, fun a => by simp [Tms.occ]⟩
    | .con d c ps, v, sv, bs, hv, h => by
        cases v with
        | con d' args c' fs =>
            obtain ⟨fs', rfl, hfs⟩ := hv.con_inv
            simp only [Pat.take, Tm.conView] at h
            split at h
            · obtain ⟨sbs, h1, h2⟩ := Pat.takeAll_vi ps hfs h
              exact ⟨sbs, h1, fun a => by have := h2 a; simp only [Tm.occ]; omega⟩
            · cases h
        | _ => simp [Pat.take, Tm.conView] at h

  theorem Pat.takeAll_vi {os T} : ∀ (ps : List Pat) {vs svs bs : List Tm}, VIs os T vs svs →
      Pat.takeAll ps vs = some bs → ∃ sbs, VIs os T bs sbs ∧ ∀ a, Tms.occ a sbs ≤ Tms.occ a svs
    | [], _, _, bs, .nil, h => by
        simp only [Pat.takeAll, Option.some.injEq] at h; subst h
        exact ⟨[], .nil, fun _ => Nat.le_refl _⟩
    | p :: ps, _, _, bs, .cons hv hvs, h => by
        simp only [Pat.takeAll] at h
        split at h
        · rename_i x y hx hy
          cases h
          obtain ⟨sx, a1, b1⟩ := Pat.take_vi p hv hx
          obtain ⟨sy, a2, b2⟩ := Pat.takeAll_vi ps hvs hy
          exact ⟨sx ++ sy, a1.append a2, fun a => by
            have := b1 a; have := b2 a
            simp only [Tms.occ_append, Tms.occ]; omega⟩
        · cases h
    | [], _, _, bs, .cons _ _, h => by simp [Pat.takeAll] at h
    | _ :: _, _, _, bs, .nil, h => by simp [Pat.takeAll] at h
end

/-- Shadows of values put for variables bring an owned opaque value at most
as often as they hold it. -/
theorem shadow_subst_occ_le {os sg T} {bs sbs : List Tm} {Γ₁ : Ctx} {C₁ : Flags} {Γ : Ctx} {C : Flags}
    {b b' : Tm} {d c : Nat} (hσ : SubstLin os sg (Nib.consAll bs .var) Γ₁ C₁ Γ C)
    (hU : ∀ j, j < bs.length → UseOk os Γ₁ C₁ j b) (ha : Owned os Γ C (.tok d c))
    (hb : ∀ a, b'.occ a ≤ b.occ a) (hbs : VIs os T bs sbs) :
    (b'.subst (Nib.consAll sbs .var)).occ (.tok d c) ≤ b'.occ (.tok d c) + Tms.occ (.tok d c) sbs := by
  have key := Tm.occ_subst_le d c b' (Nib.consAll sbs .var) (sbs.map (·.occ (.tok d c)))
    (fun i => Nat.le_of_eq (consAll_occ_tok sbs (.tok d c) trivial i))
  refine Nat.le_trans key (Nat.add_le_add_left ?_ _)
  rw [← Tms.occ_sum]
  apply dot_le_sum
  intro k hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_map] at hk
  cases hsb : sbs[k]? with
  | none => rw [hsb] at hk; simp at hk
  | some sw =>
      rw [hsb] at hk
      have hk' : 0 < sw.occ (.tok d c) := by simpa using hk
      obtain ⟨w, hw, hvi⟩ := hbs.get' hsb
      have hw' := hvi.occ_le (.tok d c)
      refine Nat.le_trans (hb _) ((hU k (List.getElem?_eq_some_iff.mp hw).1).le_one ?_)
      apply Classical.byContradiction
      intro hno
      have := (hσ k).2.1 hno _ ha
      rw [consAll_lt bs _ k w hw] at this
      simp only [Item.up_zero] at this
      omega

/-! ## Frames -/

/-- The place a `set` frame assigns is named by a variable. -/
def Frame.Plain : Frame → Prop
  | .setR c => ∃ i, c = .var i
  | _ => True

theorem Frame.Plain.ren {F : Frame} (h : F.Plain) (ξ : Nat → Nat) : (F.ren ξ).Plain := by
  cases F <;> try trivial
  case setR c => obtain ⟨i, rfl⟩ := h; exact ⟨ξ i, by simp [Tm.ren]⟩

theorem renE_plain : ∀ (ξ : Nat → Nat) (E : List Frame), (∀ F ∈ E, F.Plain) → ∀ F ∈ renE ξ E, F.Plain
  | _, [], _ => by simp [renE]
  | ξ, G :: E, h => by
      intro F hF
      simp only [renE, List.mem_cons] at hF
      rcases hF with rfl | hF
      · exact (h G List.mem_cons_self).ren ξ
      · exact renE_plain _ E (fun F hF => h F (List.mem_cons_of_mem _ hF)) F hF

theorem Frame.lin_plain {os sg Γ C t} (F : Frame) (h : Lin os sg Γ C (F.plug t)) : F.Plain := by
  cases F <;> try trivial
  case setR c =>
    simp only [Frame.plug] at h
    cases h with
    | set _ _ _ => exact ⟨_, rfl⟩

theorem plug_lin_plain {os sg} : ∀ (E : List Frame) {Γ C t}, ¬ Value t → (∀ i, t ≠ .var i) →
    Lin os sg Γ C (plug E t) → ∀ F ∈ E, F.Plain
  | [], _, _, _, _, _, _ => by simp
  | F :: E, _, _, _, htv, htx, h => by
      intro G hG
      rcases List.mem_cons.mp hG with rfl | hG
      · exact Frame.lin_plain _ h
      · exact plug_lin_plain E htv htx (F.lin_inv (plug_not_value E htv) (plug_not_var E htx) h) G hG

/-- What the check of a term `pl t` around a hole gives: the hole's term
`t` passes from `H` to `H'` with shadow `u`; the whole shadow is `g u`;
another term that passes from `H` to `H'` may take the hole, also when a
place around is in another state that is not masked. `dep` places are
between. -/
structure HoleInv (os : OwnSig) (dep : Nat) (pl : Tm → Tm) (S : IState) (s : Tm) (S' H : IState)
    (t u : Tm) (H' : IState) (g : Tm → Tm) : Prop where
  hole : Init os H t u H'
  shadow : s = g u
  occ : ∀ u2 d c, (g u2).occ (.tok d c) = (g .unit).occ (.tok d c) + u2.occ (.tok d c)
  same : ∀ t2 u2, Init os H t2 u2 H' → Init os S (pl t2) (g u2) S'
  set : ∀ j st st' t2 u2, H (j + dep) = some st → st ≠ .masked → st' ≠ .masked →
    Init os (iset H (j + dep) (some st')) t2 u2 H' → Init os (iset S j (some st')) (pl t2) (g u2) S'
  rel : ∀ j, H (j + dep) = S j ∨ H (j + dep) = imask S j

theorem samePat_iset {S : IState} {j : Nat} {st : PSt} (st' : PSt) (h : S j = some st) :
    SamePat (iset S j (some st')) S := by
  intro i; simp only [iset]; split
  · rename_i e; subst e; simp [h]
  · rfl

theorem samePat_none {T S : IState} (hp : SamePat T S) {i : Nat} (h : S i = none) : T i = none := by
  have := hp i
  rw [h] at this
  cases e : T i <;> simp_all

theorem iset_icons_succ (x : Option PSt) (S : IState) (j : Nat) (y : Option PSt) :
    iset (icons x S) (j + 1) y = icons x (iset S j y) := by
  funext i; cases i <;> simp [iset, icons]

theorem HoleInv.plain {os pl S s S' t u H' g} (hole : Init os S t u H') (shadow : s = g u)
    (occ : ∀ u2 d c, (g u2).occ (.tok d c) = (g .unit).occ (.tok d c) + u2.occ (.tok d c))
    (re : ∀ T, SamePat T S → ∀ t2 u2, Init os T t2 u2 H' → Init os T (pl t2) (g u2) S') :
    HoleInv os 0 pl S s S' S t u H' g :=
  ⟨hole, shadow, occ, re S (.refl S),
    fun _ _ st' t2 u2 hj _ _ h => re _ (samePat_iset st' hj) t2 u2 h, fun _ => .inl rfl⟩

theorem HoleInv.masked {os pl S s S' t u H' g} (hole : Init os (imask S) t u H') (shadow : s = g u)
    (occ : ∀ u2 d c, (g u2).occ (.tok d c) = (g .unit).occ (.tok d c) + u2.occ (.tok d c))
    (same : ∀ t2 u2, Init os (imask S) t2 u2 H' → Init os S (pl t2) (g u2) S') :
    HoleInv os 0 pl S s S' (imask S) t u H' g :=
  ⟨hole, shadow, occ, same, fun j st _ _ _ hj hm _ _ => by
    exfalso
    have hj : imask S j = some st := hj
    cases e : S j with
    | none => simp [imask, e] at hj
    | some x => simp [imask, e] at hj; exact hm hj.symm, fun _ => .inr rfl⟩

theorem VIs.inits_app {os T} : ∀ {vs svs ts ss S'}, VIs os T vs svs → Inits os T ts ss S' →
    Inits os T (vs ++ ts) (svs ++ ss) S'
  | _, _, _, _, _, .nil, h => h
  | _, _, _, _, _, .cons h1 h2, h => .cons h1.2 (VIs.inits_app h2 h)

/-- Checked parts, the first of them values: the part after them. -/
theorem Inits.split {os} : ∀ {vs : List Tm} {S t rest ss S'}, (∀ v ∈ vs, Value v) →
    Inits os S (vs ++ t :: rest) ss S' →
    ∃ svs u srest H', ss = svs ++ u :: srest ∧ VIs os S vs svs ∧ Init os S t u H' ∧
      Inits os H' rest srest S'
  | [], _, _, _, _, _, _, h => by
      cases h with
      | cons h1 h2 => exact ⟨[], _, _, _, rfl, .nil, h1, h2⟩
  | v :: vs, _, _, _, _, _, hv, h => by
      cases h with
      | cons h1 h2 =>
          have hle := (h1.value (hv v (by simp))).2.1
          obtain ⟨svs, u, srest, H', rfl, hvs, ht, hr⟩ :=
            Inits.split (fun w hw => hv w (by simp [hw])) (h2.mono hle)
          exact ⟨_ :: svs, u, srest, H', rfl, .cons (VI.of h1 (hv v (by simp))) hvs, ht, hr⟩

local macro "occ_tac" : tactic =>
  `(tactic| (intro u2 d c; simp only [Tm.occ, Tms.occ_append, Tms.occ, Item.up]; try omega))

/-- The check of a term in a frame, at its hole. -/
theorem Frame.init_inv {os} {F : Frame} {t S s S'} (hF : F.Ok) (hP : F.Plain) (htv : ¬ Value t)
    (h : Init os S (F.plug t) s S') : ∃ H u H' g, HoleInv os F.depth F.plug S s S' H t u H' g := by
  cases F with
  | appF args =>
      have h : Init os S (.app t args) s S' := h
      match h with
      | .atom ha _ => exact ha.elim
      | .app (args' := args') h1 h2 =>
          exact ⟨_, _, _, fun u => .app u args', .plain h1 rfl (by occ_tac)
            (fun T _ t2 u2 h => .app h h2)⟩
      | .block _ _ => exact absurd .lam htv
      | .lblock _ _ => exact absurd .llam htv
  | argF f vs rest =>
      have h : Init os S (.app f (vs ++ t :: rest)) s S' := h
      match h with
      | .atom ha _ => exact ha.elim
      | .app (f' := f') h1 h2 =>
          have hf := VI.of h1 hF.1
          obtain ⟨svs, u, srest, H', rfl, hvs, ht, hr⟩ :=
            Inits.split hF.2 (h2.mono (h1.value hF.1).2.1)
          exact ⟨_, _, _, fun u => .app f' (svs ++ u :: srest), .plain ht rfl (by occ_tac)
            (fun T hp t2 u2 h => .app (hf.at hp).2 ((hvs.at hp).inits_app (.cons h hr)))⟩
      | .block (κ := κ) (ps := ps) (b' := b') h1 h2 =>
          obtain ⟨svs, u, srest, H', rfl, hvs, ht, hr⟩ := Inits.split hF.2 h1
          exact ⟨_, _, _, fun u => .app (.lam κ ps b') (svs ++ u :: srest), .plain ht rfl (by occ_tac)
            (fun T hp t2 u2 h => .block ((hvs.at hp).inits_app (.cons h hr)) h2)⟩
      | .lblock (ps := ps) (b' := b') h1 h2 =>
          obtain ⟨svs, u, srest, H', rfl, hvs, ht, hr⟩ := Inits.split hF.2 h1
          exact ⟨_, _, _, fun u => .app (.llam ps b') (svs ++ u :: srest), .plain ht rfl (by occ_tac)
            (fun T hp t2 u2 h => .lblock ((hvs.at hp).inits_app (.cons h hr)) h2)⟩
  | iteF a b =>
      have h : Init os S (.ite t a b) s S' := h
      match h with
      | .atom ha _ => exact ha.elim
      | .ite (t' := a') (f' := b') h1 h2 h3 =>
          exact ⟨_, _, _, fun u => .ite u a' b', .plain h1 rfl (by occ_tac)
            (fun T _ t2 u2 h => .ite h h2 h3)⟩
  | scopeI A b =>
      have h : Init os S (.scope A t b) s S' := h
      match h with
      | .atom ha _ => exact ha.elim
      | .scopeD (b' := b') h1 hd h2 =>
          exact ⟨_, _, _, fun u => .scope A u b', .plain h1 rfl (by occ_tac)
            (fun T _ t2 u2 h => .scopeD h hd h2)⟩
      | .scopeF (b' := b') h1 hd h2 =>
          exact ⟨_, _, _, fun u => .scope A u b', .plain h1 rfl (by occ_tac)
            (fun T _ t2 u2 h => .scopeF h hd h2)⟩
      | .scopeE _ hv _ _ => exact absurd hv htv
  | scopeB A i =>
      have h : Init os S (.scope A i t) s S' := h
      have hF : Value i := hF
      match h with
      | .atom ha _ => exact ha.elim
      | .scopeD (i' := si) (X := X) h1 hd h2 =>
          have hi := VI.of h1 hF
          have hb := h2.mono (((h1.value hF).2.1).icons none)
          refine ⟨icons none S, _, X, fun u => .scope A si u, hb, rfl, by occ_tac, ?_, ?_, fun j => .inl rfl⟩
          · intro t2 u2 h; exact .scopeD hi.2 hd h
          · intro j st st' t2 u2 hj _ _ h
            have hj : S j = some st := hj
            rw [show j + Frame.depth (.scopeB A i) = j + 1 from rfl, iset_icons_succ] at h
            exact .scopeD (hi.at (samePat_iset st' hj)).2 hd h
      | .scopeF (i' := si) (X := X) h1 hd h2 =>
          have hi := VI.of h1 hF
          have hb := h2.mono (((h1.value hF).2.1).icons (some .full))
          refine ⟨icons (some .full) S, _, X, fun u => .scope A si u, hb, rfl, by occ_tac, ?_, ?_,
            fun j => .inl rfl⟩
          · intro t2 u2 h; exact .scopeF hi.2 hd h
          · intro j st st' t2 u2 hj _ _ h
            have hj : S j = some st := hj
            rw [show j + Frame.depth (.scopeB A i) = j + 1 from rfl, iset_icons_succ] at h
            exact .scopeF (hi.at (samePat_iset st' hj)).2 hd h
      | .scopeE (i' := si) (X := X) h1 hv hd h2 =>
          have hi := VI.of h1 hF
          have hb := h2.mono (((h1.value hF).2.1).icons (some .empty))
          refine ⟨icons (some .empty) S, _, X, fun u => .scope A .unit u, hb, rfl, by occ_tac, ?_, ?_,
            fun j => .inl rfl⟩
          · intro t2 u2 h; exact .scopeE hi.2 hv hd h
          · intro j st st' t2 u2 hj _ _ h
            have hj : S j = some st := hj
            rw [show j + Frame.depth (.scopeB A i) = j + 1 from rfl, iset_icons_succ] at h
            exact .scopeE (hi.at (samePat_iset st' hj)).2 hv hd h
  | setR c =>
      obtain ⟨i, rfl⟩ := hP
      have h : Init os S (.set (.var i) t) s S' := h
      match h with
      | .atom ha _ => exact ha.elim
      | .setFree h1 h2 hc =>
          cases h1 with
          | atom _ hle =>
              exact ⟨_, _, _, fun u => .set (.var i) u, .plain (h2.mono hle) rfl (by occ_tac)
                (fun T hp t2 u2 h => .setFree (.atom trivial (.refl T)) h
                  (fun i' e => samePat_none hp (hc i' e)))⟩
      | .setFill h1 hs hm =>
          exact ⟨_, _, _, fun u => .set (.var i) u, .plain h1 rfl (by occ_tac)
            (fun T _ t2 u2 h => .setFill h hs hm)⟩
  | perfF e vs rest =>
      have h : Init os S (.perform e (vs ++ t :: rest)) s S' := h
      match h with
      | .atom ha _ => exact ha.elim
      | .perform h1 =>
          obtain ⟨svs, u, srest, H', rfl, hvs, ht, hr⟩ := Inits.split hF h1
          exact ⟨_, _, _, fun u => .perform e (svs ++ u :: srest), .plain ht rfl (by occ_tac)
            (fun T hp t2 u2 h => .perform ((hvs.at hp).inits_app (.cons h hr)))⟩
  | handleF r cls =>
      cases r with
      | none =>
          have h : Init os S (.handle t none cls) s S' := h
          match h with
          | .atom ha _ => exact ha.elim
          | .handle (cls' := cls') hle hb hc =>
              rw [hle.mask_eq] at hb
              exact ⟨_, _, _, fun u => .handle u none cls', .masked hb rfl (by occ_tac)
                (fun t2 u2 h => .handle hle (by rw [hle.mask_eq]; exact h) hc)⟩
      | some r =>
          have h : Init os S (.handle t (some r) cls) s S' := h
          match h with
          | .atom ha _ => exact ha.elim
          | .handleRet (r' := r') (cls' := cls') hle hb hr hc =>
              rw [hle.mask_eq] at hb
              exact ⟨_, _, _, fun u => .handle u (some r') cls', .masked hb rfl (by occ_tac)
                (fun t2 u2 h => .handleRet hle (by rw [hle.mask_eq]; exact h) hr hc)⟩
  | runF d n T ρ =>
      have h : Init os S (.run d n T ρ t) s S' := h
      match h with
      | .atom ha _ => exact ha.elim
      | .run hle hb =>
          rw [hle.mask_eq] at hb
          exact ⟨_, _, _, fun u => .run d n T ρ u, .masked hb rfl (by occ_tac)
            (fun t2 u2 h => .run hle (by rw [hle.mask_eq]; exact h))⟩
  | tagF a =>
      have h : Init os S (.tag a t) s S' := h
      match h with
      | .atom ha _ => exact ha.elim
      | .tag h1 =>
          exact ⟨_, _, _, fun u => .tag a u, .plain h1 rfl (by occ_tac) (fun T _ t2 u2 h => .tag h)⟩
  | conF d args c vs rest =>
      have h : Init os S (.con d args c (vs ++ t :: rest)) s S' := h
      match h with
      | .atom ha _ => exact ha.elim
      | .con h1 =>
          obtain ⟨svs, u, srest, H', rfl, hvs, ht, hr⟩ := Inits.split hF h1
          exact ⟨_, _, _, fun u => .con d args c (svs ++ u :: srest), .plain ht rfl (by occ_tac)
            (fun T hp t2 u2 h => .con ((hvs.at hp).inits_app (.cons h hr)))⟩
  | projF i =>
      have h : Init os S (.proj i t) s S' := h
      match h with
      | .atom ha _ => exact ha.elim
      | .proj h1 =>
          exact ⟨_, _, _, fun u => .proj i u, .plain h1 rfl (by occ_tac) (fun T _ t2 u2 h => .proj h)⟩
  | fieldF i =>
      have h : Init os S (.field i t) s S' := h
      match h with
      | .atom ha _ => exact ha.elim
      | .field h1 =>
          exact ⟨_, _, _, fun u => .field i u, .plain h1 rfl (by occ_tac) (fun T _ t2 u2 h => .field h)⟩
  | writeL v =>
      have h : Init os S (.write t v) s S' := h
      match h with
      | .atom ha _ => exact ha.elim
      | .write (v' := v') h1 h2 =>
          exact ⟨_, _, _, fun u => .write u v', .plain h1 rfl (by occ_tac)
            (fun T _ t2 u2 h => .write h h2)⟩
  | writeR b =>
      have h : Init os S (.write b t) s S' := h
      have hF : Value b := hF
      match h with
      | .atom ha _ => exact ha.elim
      | .write (b' := b') h1 h2 =>
          have hb := VI.of h1 hF
          exact ⟨_, _, _, fun u => .write b' u, .plain (h2.mono (h1.value hF).2.1) rfl (by occ_tac)
            (fun T hp t2 u2 h => .write (hb.at hp).2 h)⟩

theorem HoleInv.comp {os d1 d2 pl1 pl2 S s S' H1 u1 H1' g1 H t u H' g2}
    (h1 : HoleInv os d1 pl1 S s S' H1 (pl2 t) u1 H1' g1)
    (h2 : HoleInv os d2 pl2 H1 u1 H1' H t u H' g2) :
    HoleInv os (d1 + d2) (fun x => pl1 (pl2 x)) S s S' H t u H' (fun x => g1 (g2 x)) := by
  refine ⟨h2.hole, by rw [h1.shadow, h2.shadow], ?_, fun t2 u2 h => h1.same _ _ (h2.same _ _ h), ?_, ?_⟩
  · intro u2 d c
    have a := h1.occ (g2 u2) d c
    have b := h2.occ u2 d c
    have e := h1.occ (g2 .unit) d c
    show (g1 (g2 u2)).occ _ = (g1 (g2 .unit)).occ _ + _
    omega
  · intro j st st' t2 u2 hj hm hm' h
    rw [← Nat.add_assoc] at hj h
    have hH1 : H1 (j + d1) = some st := by
      rcases h2.rel (j + d1) with e | e
      · rw [← e]; exact hj
      · rw [hj] at e
        cases e1 : H1 (j + d1) with
        | none => simp [imask, e1] at e
        | some x => simp [imask, e1] at e; exact absurd e hm
    exact h1.set j st st' _ _ hH1 hm hm' (h2.set (j + d1) st st' t2 u2 hj hm hm' h)
  · intro j
    rw [← Nat.add_assoc]
    rcases h2.rel (j + d1) with e | e <;> rcases h1.rel j with e' | e'
    · exact .inl (e.trans e')
    · exact .inr (e.trans e')
    · refine .inr (e.trans ?_)
      show (H1 (j + d1)).map _ = (S j).map _
      rw [e']
    · refine .inr (e.trans ?_)
      show (H1 (j + d1)).map _ = (S j).map _
      rw [e']
      show ((S j).map _).map _ = (S j).map _
      cases S j <;> rfl

/-- The check of a term in frames, at their hole. -/
theorem plug_init_inv {os} : ∀ (E : List Frame) {t S s S'}, (∀ F ∈ E, F.Ok) → (∀ F ∈ E, F.Plain) →
    ¬ Value t → Init os S (plug E t) s S' →
    ∃ H u H' g, HoleInv os (depth E) (plug E) S s S' H t u H' g
  | [], t, S, s, S', _, _, _, h =>
      ⟨S, s, S', id, h, rfl, by intro u2 d c; simp [Tm.occ], fun _ _ h => h,
        fun _ _ _ _ _ _ _ _ h => h, fun _ => .inl rfl⟩
  | F :: E, t, S, s, S', hok, hpl, htv, h => by
      obtain ⟨H1, u1, H1', g1, a⟩ := Frame.init_inv (hok F List.mem_cons_self) (hpl F List.mem_cons_self)
        (plug_not_value E htv) (show Init os S (F.plug (plug E t)) s S' from h)
      obtain ⟨H, u, H', g2, b⟩ := plug_init_inv E (fun G hG => hok G (List.mem_cons_of_mem _ hG))
        (fun G hG => hpl G (List.mem_cons_of_mem _ hG)) htv a.hole
      exact ⟨H, u, H', _, a.comp b⟩

theorem HoleInv.pat {os dep pl S s S' H t u H' g} (hv : HoleInv os dep pl S s S' H t u H' g) :
    SamePat (idrop dep H) S := by
  intro j
  show (H (j + dep)).isSome = (S j).isSome
  rcases hv.rel j with e | e
  · rw [e]
  · rw [e]; exact imask_pat S j

/-- The state at the hole of the place of a `scope` around the frames. -/
theorem HoleInv.at0 {os dep pl x S1 s S' H t u H' g}
    (hv : HoleInv os dep pl (icons x S1) s S' H t u H' g) :
    H dep = x ∨ H dep = x.map (fun _ => PSt.masked) := by
  have := hv.rel 0
  rwa [Nat.zero_add] at this

theorem HoleInv.pat_body {os dep pl x S1 s S' H t u H' g}
    (hv : HoleInv os dep pl (icons x S1) s S' H t u H' g) : SamePat (idrop (dep + 1) H) S1 := by
  intro j
  have := hv.pat (j + 1)
  simp only [idrop] at this ⊢
  rw [show j + (dep + 1) = j + 1 + dep by omega]; exact this

theorem iset_icons_zero (x y : Option PSt) (S : IState) : iset (icons x S) 0 y = icons y S := by
  funext i; cases i <;> simp [iset, icons]

theorem ILe.iset_same {H1 H : IState} (h : ILe H1 H) {d : Nat} {x : Option PSt} (hd : H d = x) :
    ILe (Proto.Nib.iset H1 d x) H := by
  intro j; simp only [Proto.Nib.iset]; split
  · rename_i e; subst e; exact .inl hd.symm
  · exact h j

theorem iins_zero_one (S : IState) : iins 0 1 (fun _ => none) S = icons none S := by
  funext i; cases i <;> simp [iins, icons]

theorem imask_icons_none (S : IState) : imask (icons none S) = icons none (imask S) := by
  funext i; cases i <;> rfl

/-- A function's body run where it is called, with values for its
parameters. -/
theorem Init.run_block {os n S1 b b' X vs svs} (hb : Init os (ipad n S1) b b' X) (hn : vs.length = n)
    (hvs : VIs os S1 vs svs) :
    Init os S1 (b.subst (consAll vs .var)) (b'.subst (consAll svs .var)) (idrop n X) := by
  subst hn
  have hK : SubOk os 0 vs svs (ipad vs.length S1) := by
    refine ⟨fun j _ hj => ?_, S1, ?_, hvs⟩
    · have : j < vs.length := by omega
      simp [ipad, this]
    · rw [Nat.zero_add, idrop_ipad]; exact .refl _
  have h2 := hb.subst_del 0 vs svs hK
  rw [idel_zero, idel_zero, idrop_ipad] at h2
  exact h2

end Proto.Nib
