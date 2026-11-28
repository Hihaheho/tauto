import Proto.Nib.InitFrame

/-!
# T2 with affine `var`s (`docs/design/ownership.md`「Soundness」)

A step keeps the init check, and the shadow of the term (the term without
the values of emptied places) holds an owned opaque value at most as often
as before (`init_step`). So an owned opaque value that is in at most `n`
places of a checked program is, emptied places apart, in at most `n` places
after any number of steps (`owned_unique`).
-/

namespace Proto.Nib

theorem Init.app_prim_inv {os S p T ρ args s S'} (h : Init os S (.app (.prim p T ρ) args) s S') :
    ∃ S1 args', s = .app (.prim p T ρ) args' ∧ ILe S1 S ∧ Inits os S1 args args' S' := by
  cases h with
  | atom ha _ => exact ha.elim
  | app h1 h2 =>
      cases h1 with
      | atom _ hle => exact ⟨_, _, rfl, hle, h2⟩

/-- A field read through a borrow is of a duplicable value. -/
theorem field_noOwned {os sg Γ C A i ρi π d0 args0 c0 fs j v} (ho : OwnSigOk os sg) (hi : Value i)
    (ht : HasType sg Γ i A ρi) (hiL : Lin os sg Γ C i)
    (hget : i.getAt π = some (.con d0 args0 c0 fs)) (hj : fs[j]? = some v) (E : List Frame) {C' : Flags}
    (hl : Lin os sg (lctxE sg E (.place A :: Γ)) C' (.field j (.brw (depth E) π))) :
    NoOwned os Γ C v := by
  cases hl with
  | field hbL hdF hFC hbt hdup =>
      obtain ⟨A1, ρ2, ⟨B1, B1', rfl, hn, hπ, -⟩, -, hch1⟩ := hbt.head
      cases hch1.eq (by simp [Plain]) (by simp [Plain]) (by simp [IsFn])
      have hg := lctxE_get (sg := sg) E (.place A :: Γ) 0
      rw [Nat.zero_add] at hg
      rw [hg] at hn
      simp only [List.getElem?_cons_zero, Option.some.injEq, Ty.place.injEq] at hn
      subst hn
      obtain ⟨u, ρu, hu, huv, hut⟩ := Value.getAt_ty π hi ht hπ
      rw [hget] at hu; cases hu
      obtain ⟨A3, ρ3, ⟨cs, F', rfl, hd', hc', hf⟩, -, hch3⟩ := hut.head
      cases hch3.eq (by simp [Plain]) (by simp [Plain]) (by simp [IsFn])
      rw [hdF] at hd'; cases hd'
      have hF := List.mem_of_getElem? hc'
      simp only [List.mem_singleton] at hF
      subst hF
      obtain ⟨ρv, hvt⟩ := hf.get hj (by rw [fieldsOf, List.getElem?_map, hFC]; rfl)
      have hv : Value v := by cases huv with | con hfs => exact hfs _ (List.mem_of_getElem? hj)
      have hvL : Lin os sg Γ C v := by
        have hc := Lin.getAt π hiL hget
        cases hc with | con hfs _ => exact hfs.mem (List.mem_of_getElem? hj)
      exact hv.noOwned ho hvt hdup hvL

theorem vals1 {a : Tm} (ha : Value a) : ∀ v ∈ [a], Value v := by
  intro v hv; simp at hv; subst hv; exact ha

theorem vals2 {a b : Tm} (ha : Value a) (hb : Value b) : ∀ v ∈ [a, b], Value v := by
  intro v hv; simp at hv; rcases hv with rfl | rfl
  · exact ha
  · exact hb

local macro "vals" : tactic =>
  `(tactic| first
    | exact vals2 (by constructor) (by constructor)
    | exact vals1 (by constructor))

local macro "prim_lit" : tactic =>
  `(tactic| (
      intro Γ C X ρ S s S' _ _ _ hi
      obtain ⟨S1, args', rfl, hle, hargs⟩ := hi.app_prim_inv
      have hle2 := (hargs.values (by vals)).2.1
      exact ⟨_, .atom trivial (hle2.trans hle), fun _ _ _ => by simp [Tm.occ]⟩))

local macro "prim_fault" : tactic =>
  `(tactic| (
      intro Γ C X ρ S s S' _ _ _ hi
      obtain ⟨S1, args', rfl, hle, hargs⟩ := hi.app_prim_inv
      have hle2 := (hargs.values (by vals)).2.1
      exact ⟨_, .perform (.nil (hle2.trans hle)), fun _ _ _ => by simp [Tm.occ, Tms.occ]⟩))

/-- A step keeps the init check, and the shadow holds an owned opaque value
at most as often as before. -/
theorem init_step {os sg} (ho : OwnSigOk os sg) (hb : Builtins sg) (hsig : SigOk sg)
    (hd : DefsOk sg) (hdl : DefsLin os sg) (hdi : DefsInit os sg) {t t'} (hs : Step sg t t') :
    ∀ {Γ C X ρ S s S'}, PlaceCtx os Γ C → HasType sg Γ t X ρ → Lin os sg Γ C t → Init os S t s S' →
      ∃ s', Init os S t' s' S' ∧
        ∀ d c, os.token d ∧ ¬ (os.dataKind d).dup → s'.occ (.tok d c) ≤ s.occ (.tok d c) := by
  induction hs with
  | @beta κ ps b vs hv hlen =>
      intro Γ C X ρ S s S' hpc h hl hi
      obtain ⟨A, ρ0, ⟨κ', ps', ρf, ρa, ρl, hf, hat, rfl⟩, -, -⟩ := h.head
      rcases hf with hf | hf
      · obtain ⟨A', ρ1, ⟨rfl, B, ρl', rfl, -⟩, _, hfs⟩ := hf.head
        obtain ⟨f1, -, -⟩ := hfs.fn
        have hbL : Lins os sg Γ C vs ∧
            ∀ j, j < ps.length → UseOk os (ps ++ Γ) (Flags.byType ps ++ C) j b := by
          cases hl with
          | app hf' ha' _ => cases hf' with | lam _ hu _ => exact ⟨ha', hu⟩
          | block _ hu ha' _ => exact ⟨ha', hu⟩
        obtain ⟨hσL, -⟩ := subst_vals ho hpc hbL.1 hv hat f1
        match hi with
        | .atom ha _ => exact ha.elim
        | .app (S1 := S1) (args' := vs') h1 h2 =>
            cases h1 with
            | atom ha _ => exact ha.elim
            | lam hle hb0 =>
                have hvis := h2.vis hv
                have hle2 := (h2.values hv).2.1
                refine ⟨_, (hb0.run_body hle2.pat hlen (hvis.at hle2.pat)).mono (hle2.trans hle),
                  fun d c ha => ?_⟩
                have := shadow_subst_occ_le (c := c) hσL (fun j hj => hbL.2 j (by omega)) ha
                  (fun a => hb0.occ_le a) hvis
                simp only [Tm.occ, Item.up]; omega
        | .block (S1 := S1) (args' := vs') h1 h2 =>
            have hvis := h1.vis hv
            have hle1 := (h1.values hv).2.1
            refine ⟨_, (h2.run_block hlen (hvis.at hle1.pat)).mono hle1, fun d c ha => ?_⟩
            have := shadow_subst_occ_le (c := c) hσL (fun j hj => hbL.2 j (by omega)) ha
              (fun a => h2.occ_le a) hvis
            simp only [Tm.occ, Item.up]; omega
      · obtain ⟨A', ρ1, ⟨rfl, B, ρl', rfl, -⟩, _, hfs⟩ := hf.head
        exact hfs.fn_lfn.elim
  | @lbeta ps b vs hv hlen =>
      intro Γ C X ρ S s S' hpc h hl hi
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
        match hi with
        | .atom ha _ => exact ha.elim
        | .app (S1 := S1) (args' := vs') h1 h2 =>
            cases h1 with
            | atom ha _ => exact ha.elim
            | llam hle hb0 =>
                have hvis := h2.vis hv
                have hle2 := (h2.values hv).2.1
                refine ⟨_, (hb0.run_body hle2.pat hlen (hvis.at hle2.pat)).mono (hle2.trans hle),
                  fun d c ha => ?_⟩
                have := shadow_subst_occ_le (c := c) hσL (fun j hj => hbL.2 j (by omega)) ha
                  (fun a => hb0.occ_le a) hvis
                simp only [Tm.occ, Item.up]; omega
        | .lblock (S1 := S1) (args' := vs') h1 h2 =>
            have hvis := h1.vis hv
            have hle1 := (h1.values hv).2.1
            refine ⟨_, (h2.run_block hlen (hvis.at hle1.pat)).mono hle1, fun d c ha => ?_⟩
            have := shadow_subst_occ_le (c := c) hσL (fun j hj => hbL.2 j (by omega)) ha
              (fun a => h2.occ_le a) hvis
            simp only [Tm.occ, Item.up]; omega
  | @budget T ρ0 w n f hf =>
      intro Γ C X ρ S s S' _ _ _ hi
      obtain ⟨S1, args', rfl, hle, hargs⟩ := hi.app_prim_inv
      have hvals : ∀ v ∈ [Tm.int w n, f], Value v := by
        intro v hv; simp at hv; rcases hv with rfl | rfl
        · exact .int
        · exact hf
      have hle2 := (hargs.values hvals).2.1
      cases hargs.vis hvals with
      | cons h1 hv2 =>
          cases hv2 with
          | cons h2 hv3 =>
              cases hv3
              have hp : SamePat (imask S') S1 := (imask_pat S').trans hle2.pat
              exact ⟨_, .run (hle2.trans hle) (.app (h2.at hp).2 (.nil (.refl _))), fun d c _ => by
                simp only [Tm.occ, Tms.occ]; omega⟩
  | @budgetDrop T ρ0 w n f hf =>
      intro Γ C X ρ S s S' _ _ _ hi
      obtain ⟨S1, args', rfl, hle, hargs⟩ := hi.app_prim_inv
      have hvals : ∀ v ∈ [Tm.int w n, f], Value v := by
        intro v hv; simp at hv; rcases hv with rfl | rfl
        · exact .int
        · exact hf
      have hle2 := (hargs.values hvals).2.1
      cases hargs.vis hvals with
      | cons h1 hv2 =>
          cases hv2 with
          | cons h2 hv3 =>
              cases hv3
              have hp : SamePat (imask S') S1 := (imask_pat S').trans hle2.pat
              exact ⟨_, .run (hle2.trans hle) (.app (h2.at hp).2 (.nil (.refl _))), fun d c _ => by
                simp only [Tm.occ, Tms.occ]; omega⟩
  | arith => prim_lit
  | decArith => prim_lit
  | floatArith => prim_lit
  | float32Arith => prim_lit
  | arithFault => prim_fault
  | decFault => prim_fault
  | floatFault => prim_fault
  | float32Fault => prim_fault
  | toDecimal => prim_lit
  | concat => prim_lit
  | reborrow => prim_lit
  | reborrowMut => prim_lit
  | @vcall d' ps T ρ0 b i o vs w hdef hrun hbv hw =>
      intro Γ C X ρ S s S' _ _ _ hi
      obtain ⟨S1, args', rfl, hle, hargs⟩ := hi.app_prim_inv
      have hvals : ∀ v ∈ vs, Value v := fun v hv => (hbv v hv).value
      have hle2 := (hargs.values hvals).2.1
      obtain ⟨sw, hsw, hvi⟩ := (hargs.vis hvals).get hw
      have h1 : Init os S w sw S' := (hvi.out hle2).mono hle
      have hocc : ∀ d c, sw.occ (.tok d c) ≤ Tms.occ (.tok d c) args' :=
        fun d c => Tms.occ_mem_le (List.mem_of_getElem? hsw)
      cases o with
      | none => exact ⟨_, h1, fun d c _ => by have := hocc d c; simp only [Tm.pick, Tm.occ]; omega⟩
      | some k =>
          exact ⟨_, .proj h1, fun d c _ => by have := hocc d c; simp only [Tm.pick, Tm.occ]; omega⟩
  | @more T ρ0 T' ρ' b w m =>
      intro Γ C X ρ S s S' _ _ _ hi
      obtain ⟨S1, args', rfl, hle, hargs⟩ := hi.app_prim_inv
      cases hargs with
      | cons hinfo hrest =>
          cases hinfo with
          | atom ha _ => exact ha.elim
          | info hle0 hb0 =>
              have hle2 := (hrest.values (by vals)).2.1
              rw [← hle2.mask_eq] at hb0
              exact ⟨_, .run (hle2.trans (hle0.trans hle)) hb0, fun d c _ => by
                simp only [Tm.occ, Tms.occ]; omega⟩
  | @unbounded T ρ0 T' ρ' b =>
      intro Γ C X ρ S s S' _ _ _ hi
      obtain ⟨S1, args', rfl, hle, hargs⟩ := hi.app_prim_inv
      cases hargs with
      | cons hinfo hrest =>
          cases hinfo with
          | atom ha _ => exact ha.elim
          | info hle0 hb0 =>
              cases hrest with
              | nil hle2 =>
                  exact ⟨_, (hb0.unmask hle2.pat).mono (hle2.trans (hle0.trans hle)), fun d c _ => by
                    simp only [Tm.occ, Tms.occ]; omega⟩
  | iteT =>
      intro Γ C X ρ S s S' _ _ _ hi
      match hi with
      | .atom ha _ => exact ha.elim
      | .ite h1 h2 h3 =>
          cases h1 with
          | atom _ hle => exact ⟨_, h2.mono hle, fun d c _ => by simp only [Tm.occ]; omega⟩
  | iteF =>
      intro Γ C X ρ S s S' _ _ _ hi
      match hi with
      | .atom ha _ => exact ha.elim
      | .ite h1 h2 h3 =>
          cases h1 with
          | atom _ hle => exact ⟨_, h3.mono hle, fun d c _ => by simp only [Tm.occ]; omega⟩
  | @exit A i v hi hv =>
      intro Γ C X ρ S s S' hpc h _ hin
      have hc := exit_closed hpc.2 h hv
      have key : ∀ {x S1 si sv X0}, Init os S i si S1 → Init os (icons x S1) v sv X0 →
          ∃ s', Init os S (v.lower 1) s' (itail X0) ∧
            ∀ d c, s'.occ (.tok d c) ≤ sv.occ (.tok d c) := by
        intro x S1 si sv X0 h1 h2
        have hvi := VI.of h2 hv
        obtain ⟨s', hvi', hocc⟩ := hvi.lower hc (n := 1) (T := S)
          (fun j e => (h1.shape j).1.1 e)
        have hle : ILe (itail X0) S :=
          ((h2.value hv).2.1.itail).trans (h1.value hi).2.1
        refine ⟨s', ?_, hocc⟩
        show Init os S (v.ren (· - 1)) s' (itail X0)
        rw [hc]; exact hvi'.out hle
      match hin with
      | .atom ha _ => exact ha.elim
      | .scopeD h1 _ h2 =>
          obtain ⟨s', a, b⟩ := key h1 h2
          exact ⟨s', a, fun d c _ => by have := b d c; simp only [Tm.occ, Item.up]; omega⟩
      | .scopeF h1 _ h2 =>
          obtain ⟨s', a, b⟩ := key h1 h2
          exact ⟨s', a, fun d c _ => by have := b d c; simp only [Tm.occ, Item.up]; omega⟩
      | .scopeE h1 _ _ h2 =>
          obtain ⟨s', a, b⟩ := key h1 h2
          exact ⟨s', a, fun d c _ => by have := b d c; simp only [Tm.occ, Item.up]; omega⟩
  | @get A i E hi hE =>
      intro Γ C X ρ S s S' hpc h hl hin
      have hnv : ¬ Value (Tm.get (.var (depth E))) := by intro h; cases h
      have hnx : ∀ j, Tm.get (.var (depth E)) ≠ .var j := by intro j h; cases h
      obtain ⟨B, ρ0, ⟨ρi, ρb, ht, -, hp, -, -, rfl⟩, -, -⟩ := h.head
      cases hl with
      | scope hiL hk hkq hbL _ _ =>
          have hplain := plug_lin_plain E hnv hnx hbL
          match hin with
          | .atom ha _ => exact ha.elim
          | .scopeD (i' := si) (b' := b') h1 hd h2 =>
              obtain ⟨H, u, H', g, hv⟩ := plug_init_inv E hE hplain hnv h2
              have hvi := VI.of h1 hi
              have hpush := hvi.push (n := depth E + 1) (H := H) (hv.pat_body.trans h1.shape.pat)
              have hH : H (depth E) = none := by rcases hv.at0 with e | e <;> simpa using e
              obtain rfl := hv.shadow
              cases hv.hole with
              | atom ha _ => exact ha.elim
              | getFree hc0 _ =>
                  cases hc0 with
                  | atom _ hle =>
                      refine ⟨_, .scopeD h1 hd (hv.same _ _ (hpush.out hle)), fun d c ha => ?_⟩
                      have h0 := hi.noOwned ho ht hd hiL _ (show Owned os Γ C (.tok d c) from ha)
                      simp only [Item.up_zero] at h0
                      have h1' := hvi.occ_le (.tok d c)
                      have e1 := hv.occ (si.ren (· + (depth E + 1))) d c
                      have e2 := hv.occ (.get (.var (depth E))) d c
                      simp only [Tm.occ, Item.up, Tm.occ_ren_tok] at e1 e2 ⊢
                      omega
              | getMove hle hf =>
                  have : H (depth E) = some .full := by
                    rcases hle (depth E) with e | ⟨e, _⟩
                    · rw [← e]; exact hf
                    · rw [hf] at e; cases e
                  rw [hH] at this; cases this
          | .scopeF (i' := si) (b' := b') (S1 := S1) h1 hd h2 =>
              obtain ⟨H, u, H', g, hv⟩ := plug_init_inv E hE hplain hnv h2
              have hvi := VI.of h1 hi
              have hpush := hvi.push (n := depth E + 1) (H := H) (hv.pat_body.trans h1.shape.pat)
              obtain rfl := hv.shadow
              cases hv.hole with
              | atom ha _ => exact ha.elim
              | getFree hc0 hcond =>
                  have hH := hcond _ rfl
                  rcases hv.at0 with e | e <;> rw [hH] at e <;> cases e
              | getMove hle hf =>
                  have hHd : H (depth E) = some .full := by
                    rcases hle (depth E) with e | ⟨e, _⟩
                    · rw [← e]; exact hf
                    · rw [hf] at e; cases e
                  have hnew := (hpush.at (samePat_iset .empty hHd)).out (hle.iset (depth E) (some .empty))
                  have hbody := hv.set 0 .full .empty _ _ (by rw [Nat.zero_add]; exact hHd)
                    (by intro e; cases e) (by intro e; cases e) (by rw [Nat.zero_add]; exact hnew)
                  rw [iset_icons_zero] at hbody
                  refine ⟨_, .scopeE h1 hi hd hbody, fun d c _ => ?_⟩
                  have e1 := hv.occ (si.ren (· + (depth E + 1))) d c
                  have e2 := hv.occ (.get (.var (depth E))) d c
                  simp only [Tm.occ, Item.up, Tm.occ_ren_tok] at e1 e2 ⊢
                  omega
          | .scopeE (i' := si) (b' := b') h1 _ hd h2 =>
              obtain ⟨H, u, H', g, hv⟩ := plug_init_inv E hE hplain hnv h2
              cases hv.hole with
              | atom ha _ => exact ha.elim
              | getFree hc0 hcond =>
                  have hH := hcond _ rfl
                  rcases hv.at0 with e | e <;> rw [hH] at e <;> cases e
              | getMove hle hf =>
                  have hHd : H (depth E) = some .full := by
                    rcases hle (depth E) with e | ⟨e, _⟩
                    · rw [← e]; exact hf
                    · rw [hf] at e; cases e
                  rcases hv.at0 with e | e <;> rw [hHd] at e <;> cases e
  | @set A i E v hi hE hv =>
      intro Γ C X ρ S s S' hpc h hl hin
      have hnv : ¬ Value (Tm.set (.var (depth E)) v) := by intro h; cases h
      have hnx : ∀ j, Tm.set (.var (depth E)) v ≠ .var j := by intro j h; cases h
      have hc := set_closed hpc.2 h hv
      have hlow : v.lower (depth E + 1) = v := hc _
      cases hl with
      | scope hiL hk hkq hbL _ _ =>
          have hplain := plug_lin_plain E hnv hnx hbL
          rw [hlow]
          -- the value, out of the places, with the state it is checked in
          have lower : ∀ {x S1 si b' X0 H u H' g v' H1}, Init os S i si S1 →
              HoleInv os (depth E) (plug E) (icons x S1) b' X0 H (.set (.var (depth E)) v) u H' g →
              Init os H v v' H1 →
              ∃ s', Init os S v s' S1 ∧ ∀ d c, s'.occ (.tok d c) ≤ v'.occ (.tok d c) := by
            intro x S1 si b' X0 H u H' g v' H1 h1 hvE h2
            obtain ⟨s', hvi', hocc⟩ := (VI.of h2 hv).lower hc (n := depth E + 1) (T := S)
              (fun j e => samePat_none (h1.shape.pat.symm.trans hvE.pat_body.symm) (by
                simpa [idrop] using e))
            exact ⟨s', hvi'.out (h1.value hi).2.1, hocc⟩
          match hin with
          | .atom ha _ => exact ha.elim
          | .scopeD (i' := si) (b' := b') h1 hd h2 =>
              obtain ⟨H, u, H', g, hvE⟩ := plug_init_inv E hE hplain hnv h2
              have hH : H (depth E) = none := by rcases hvE.at0 with e | e <;> simpa using e
              obtain rfl := hvE.shadow
              have e2 := hvE.occ u
              cases hvE.hole with
              | atom ha _ => exact ha.elim
              | setFree hc0 h2' _ =>
                  cases hc0 with
                  | atom _ hle =>
                      obtain ⟨s', hs', hocc⟩ := lower h1 hvE (h2'.mono hle)
                      have hout : ILe H' H := ((h2'.value hv).2.1).trans hle
                      refine ⟨_, .scopeD hs' hd (hvE.same _ _ (.atom trivial hout)), fun d c _ => ?_⟩
                      have := hocc d c
                      have e1 := hvE.occ .unit d c
                      have e2 := e2 d c
                      simp only [Tm.occ, Item.up] at e1 e2 ⊢
                      omega
              | setFill h1' hs _ =>
                  have := (h1'.shape (depth E)).1.2 hH
                  rw [hs] at this; cases this
          | .scopeF (i' := si) (b' := b') h1 hd h2 =>
              obtain ⟨H, u, H', g, hvE⟩ := plug_init_inv E hE hplain hnv h2
              obtain rfl := hvE.shadow
              have e2 := hvE.occ u
              cases hvE.hole with
              | atom ha _ => exact ha.elim
              | setFree hc0 h2' hcond =>
                  have hH := hcond _ rfl
                  rcases hvE.at0 with e | e <;> rw [hH] at e <;> cases e
              | setFill h1' hs hm =>
                  obtain ⟨s', hs', hocc⟩ := lower h1 hvE h1'
                  have hHd : H (depth E) = some .full := by
                    rcases hvE.at0 with e | e
                    · exact e
                    · have := (h1'.shape (depth E)).2.2 e
                      rw [hs] at this; cases this; exact absurd rfl hm
                  have hout := ((h1'.value hv).2.1).iset_same hHd
                  refine ⟨_, .scopeF hs' hd (hvE.same _ _ (.atom trivial hout)), fun d c _ => ?_⟩
                  have := hocc d c
                  have e1 := hvE.occ .unit d c
                  have e2 := e2 d c
                  simp only [Tm.occ, Item.up] at e1 e2 ⊢
                  omega
          | .scopeE (i' := si) (b' := b') h1 _ hd h2 =>
              obtain ⟨H, u, H', g, hvE⟩ := plug_init_inv E hE hplain hnv h2
              obtain rfl := hvE.shadow
              have e2 := hvE.occ u
              cases hvE.hole with
              | atom ha _ => exact ha.elim
              | setFree hc0 h2' hcond =>
                  have hH := hcond _ rfl
                  rcases hvE.at0 with e | e <;> rw [hH] at e <;> cases e
              | setFill h1' hs hm =>
                  obtain ⟨s', hs', hocc⟩ := lower h1 hvE h1'
                  have hHd : H (depth E) = some .empty := by
                    rcases hvE.at0 with e | e
                    · exact e
                    · have := (h1'.shape (depth E)).2.2 e
                      rw [hs] at this; cases this; exact absurd rfl hm
                  have hbody := hvE.set 0 .empty .full .unit .unit (by rw [Nat.zero_add]; exact hHd)
                    (by intro e; cases e) (by intro e; cases e)
                    (by rw [Nat.zero_add]; exact .atom trivial (((h1'.value hv).2.1).iset _ _))
                  rw [iset_icons_zero] at hbody
                  refine ⟨_, .scopeF hs' hd hbody, fun d c _ => ?_⟩
                  have := hocc d c
                  have e1 := hvE.occ .unit d c
                  have e2 := e2 d c
                  simp only [Tm.occ, Item.up] at e1 e2 ⊢
                  omega
  | @ref d' ts rs A b hdef =>
      intro Γ C X ρ S s S' _ _ _ hi
      cases hi with
      | atom _ hle =>
          obtain ⟨X0, h0⟩ := hdi d' A b hdef (instOf ts rs)
          have h1 := h0.remask S' (fun i hi => absurd rfl hi)
          have e : remask (fun _ => some PSt.masked) S' X0 = S' := by funext i; simp [remask]
          rw [e] at h1
          refine ⟨_, h1.mono hle, fun d c ha => ?_⟩
          have := (hdl d' A b hdef).2 _ (show Owned os [] [] (.tok d c) from ha)
          simp only [Item.up_zero] at this
          rw [Tm.occ_inst, this]; exact Nat.zero_le _
  | untag =>
      intro Γ C X ρ S s S' _ _ _ hi
      match hi with
      | .atom ha _ => exact ha.elim
      | .tag h1 => exact ⟨_, h1, fun d c _ => by simp [Tm.occ]⟩
  | @proj i d' args c' fs v hvs hi' =>
      intro Γ C X ρ S s S' _ _ _ hi
      match hi with
      | .atom ha _ => exact ha.elim
      | .proj h1 =>
          cases h1 with
          | atom ha _ => exact ha.elim
          | con h2 =>
              obtain ⟨sv, hsv, hvi⟩ := (h2.vis hvs).get hi'
              refine ⟨_, hvi.out (h2.values hvs).2.1, fun d c _ => ?_⟩
              have := Tms.occ_mem_le (a := .tok d c) (List.mem_of_getElem? hsv)
              simp only [Tm.occ]; omega
  | @ret v r cls hv =>
      intro Γ C X ρ S s S' hpc _ hl hi
      cases hl with
      | handleRet hbL hbt hr hU _ _ _ _ =>
          obtain ⟨hσL, -⟩ := subst_vals ho hpc (.cons hbL .nil) (by simpa using hv) (.cons hbt .nil)
            (FitsStars.refl _)
          match hi with
          | .atom ha _ => exact ha.elim
          | .handleRet hle hb0 hr0 _ =>
              have hvi := (VI.of hb0 hv).at (imask_pat S').symm
              have hvis : VIs os S' [v] [_] := .cons hvi .nil
              rw [← ipad_one] at hr0
              refine ⟨_, (hr0.run_body (.refl _) rfl hvis).mono hle, fun d c ha => ?_⟩
              have := shadow_subst_occ_le (c := c) hσL (fun j hj => by
                have : j = 0 := by simpa using hj
                subst this; exact hU) ha (fun a => hr0.occ_le a) hvis
              simp only [Tm.occ, Tms.occ, Item.up] at this ⊢; omega
  | noRet =>
      intro Γ C X ρ S s S' _ _ _ hi
      match hi with
      | .atom ha _ => exact ha.elim
      | .handle hle hb0 _ =>
          exact ⟨_, (hb0.unmask (.refl _)).mono hle, fun d c _ => by simp only [Tm.occ]; omega⟩
  | @capture E e vs ret cls ps R hE hv hno hin he =>
      intro Γ C X ρ S s S' hpc h hl hi
      have hb0 : Lin os sg Γ C (plug E (.perform e vs)) ∧ ∃ T0 ρ0,
          HasType sg Γ (.handle (plug E (.perform e vs)) ret cls) T0 ρ0 ∧
            ∀ c ∈ cls, LinClause os sg Γ C T0 ρ0 c := by
        cases ret with
        | none => cases hl with | handle hb0 ht hc => exact ⟨hb0, _, _, ht, hc⟩
        | some r => cases hl with | handleRet hb0 _ _ _ _ _ ht hc => exact ⟨hb0, _, _, ht, hc⟩
      obtain ⟨hb0, T0, ρ0, hT, hc⟩ := hb0
      have hnv : ¬ Value (Tm.perform e vs) := by intro h; cases h
      have hnx : ∀ i, Tm.perform e vs ≠ .var i := by intro i h; cases h
      obtain ⟨T1, ρ1, ⟨B, ρb, hbody, hr, hrow, hcl⟩, hs1, hx⟩ := hT.head
      obtain ⟨H0, ρh, hg, -⟩ := replace E hnv hbody
      obtain ⟨A0, ρ2, ⟨ps', ρa, he', hpp, hR, hvsT, rfl⟩, -, -⟩ := hg.head
      rw [he] at he'; cases he'
      have hvc : ∀ w ∈ vs, ∀ ξ, w.ren ξ = w := by
        intro w hw
        obtain ⟨B', ρ', hB', hwt⟩ := hvsT.mem hw
        exact hwt.closed_of_places (ctxOf_local E hpc.2.local) (hv w hw) (hpp B' hB')
      have hlow : vs.map (Tm.lower (depth E)) = vs := by
        conv => rhs; rw [← List.map_id vs]
        exact List.map_congr_left (fun w hw => hvc w hw _)
      have hplain := plug_lin_plain E hnv hnx hb0
      rw [hlow]
      -- the body, under the continuation's parameter, with the parameter in its hole
      have body : ∀ {bs X0}, Init os (imask S') (plug E (.perform e vs)) bs X0 →
          ∃ svs gk X1, VIs os (imask S') vs svs ∧
            Init os (icons none (imask S')) (plug (renE Nat.succ E) (.var (depth E))) gk X1 ∧
            ∀ d c, Tms.occ (.tok d c) svs + gk.occ (.tok d c) ≤ bs.occ (.tok d c) := by
        intro bs X0 hbd
        have hR := hbd.ren_ins 0 1 (fun _ => none)
        rw [iins_zero_one] at hR
        have e1 : (plug E (.perform e vs)).ren (upRN 0 (· + 1)) =
            plug (renE Nat.succ E) (.perform e vs) := by
          show (plug E (.perform e vs)).ren Nat.succ = _
          rw [plug_ren]; simp only [Tm.ren]
          congr 2
          conv => rhs; rw [← List.map_id vs]
          exact List.map_congr_left (fun w hw => hvc w hw _)
        rw [e1] at hR
        obtain ⟨H, u, H', g, hv2⟩ := plug_init_inv (renE Nat.succ E) (renE_ok _ E hE)
          (renE_plain _ E hplain) hnv hR
        have hdep := depth_renE Nat.succ E
        have e3 := hv2.occ u
        have hsh := hv2.shadow
        cases hv2.hole with
        | atom ha _ => exact ha.elim
        | perform h1 =>
            have hvis := h1.vis hv
            have hle := (h1.values hv).2.1
            obtain ⟨svs, hsv, hocc⟩ := VIs.lower (os := os) (H := H) (n := depth E + 1) (T := imask S')
              (fun j e => by
                have := samePat_none hv2.pat_body.symm (i := j) (by
                  simpa [idrop, hdep] using e)
                exact this) hvis hvc
            have hbody := hv2.same (.var (depth E)) (.var (depth E)) (.atom trivial hle)
            refine ⟨svs, _, _, hsv, hbody, fun d c => ?_⟩
            have e2 := hv2.occ (.var (depth E)) d c
            have e3 := e3 d c
            have e4 := congrArg (Tm.occ (.tok d c)) hsh
            rw [Tm.occ_ren_tok] at e4
            have := hocc d c
            simp only [Tm.occ, reduceCtorEq, ↓reduceIte] at e2 e3 e4 ⊢
            omega
      cases ret with
      | none =>
          have h4 : ∀ d c, os.token d ∧ ¬ (os.dataKind d).dup → Clauses.occ (.tok d c) cls = 0 := by
            intro d c ha
            cases hl with | handle _ _ hc => exact LinClauses.occ_zero hc ha
          match hi with
          | .atom ha _ => exact ha.elim
          | .handle (cls' := cls') hle hbd hcls =>
              obtain ⟨svs, gk, X1, hsv, hgk, hocc⟩ := body hbd
              have hcr := hcls.ren_ins 0 1 (fun _ => none)
              rw [iins_zero_one] at hcr
              have hk : Init os (imask S') (captured R E none cls)
                  (.llam [R] (.handle gk none (cls'.map (·.ren Nat.succ)))) (imask S') := by
                have e0 : imask (icons none (imask S')) = icons none (imask S') := by
                  rw [imask_icons_none, imask_imask]
                have hgk' : Init os (imask (icons none (imask S')))
                    (plug (renE Nat.succ E) (.var (depth E))) gk X1 := by rw [e0]; exact hgk
                have hcr' : InitCls os (imask (icons none (imask S'))) (cls.map (·.ren Nat.succ))
                    (cls'.map (·.ren Nat.succ)) := by rw [e0]; exact hcr
                have hh : Init os (ipad 1 (imask (imask S')))
                    (.handle (plug (renE Nat.succ E) (.var (depth E))) none (cls.map (·.ren Nat.succ)))
                    (.handle gk none (cls'.map (·.ren Nat.succ))) (icons none (imask S')) := by
                  rw [imask_imask, ipad_one]; exact .handle (.refl _) hgk' hcr'
                exact .llam (.refl _) hh
              refine ⟨_, .select hle (hsv.inits (.refl _)) hk hcls, fun d c ha => ?_⟩
              have := hocc d c
              have h5 := hcls.occ_le (.tok d c)
              have h6 := h4 d c ha
              simp only [Tm.occ, Item.up, Clauses.occ_ren_tok]
              omega
      | some r =>
          have h4 : ∀ d c, os.token d ∧ ¬ (os.dataKind d).dup → Clauses.occ (.tok d c) cls = 0 := by
            intro d c ha
            cases hl with | handleRet _ _ _ _ _ _ _ hc => exact LinClauses.occ_zero hc ha
          match hi with
          | .atom ha _ => exact ha.elim
          | .handleRet (r' := r') (cls' := cls') hle hbd hr0 hcls =>
              obtain ⟨svs, gk, X1, hsv, hgk, hocc⟩ := body hbd
              have hcr := hcls.ren_ins 0 1 (fun _ => none)
              rw [iins_zero_one] at hcr
              have hrr := hr0.ren_ins 1 1 (fun _ => none)
              rw [← iins_icons, iins_zero_one] at hrr
              have hk : Init os (imask S') (captured R E (some r) cls)
                  (.llam [R] (.handle gk (some (r'.ren (upR Nat.succ))) (cls'.map (·.ren Nat.succ))))
                  (imask S') := by
                have e0 : imask (icons none (imask S')) = icons none (imask S') := by
                  rw [imask_icons_none, imask_imask]
                have hgk' : Init os (imask (icons none (imask S')))
                    (plug (renE Nat.succ E) (.var (depth E))) gk X1 := by rw [e0]; exact hgk
                have hcr' : InitCls os (imask (icons none (imask S'))) (cls.map (·.ren Nat.succ))
                    (cls'.map (·.ren Nat.succ)) := by rw [e0]; exact hcr
                have hrr' := hrr
                rw [← e0] at hrr'
                have hh : Init os (ipad 1 (imask (imask S')))
                    (.handle (plug (renE Nat.succ E) (.var (depth E))) (some (r.ren (upR Nat.succ)))
                      (cls.map (·.ren Nat.succ)))
                    (.handle gk (some (r'.ren (upR Nat.succ))) (cls'.map (·.ren Nat.succ)))
                    (icons none (imask S')) := by
                  rw [imask_imask, ipad_one]; exact .handleRet (.refl _) hgk' hrr' hcr'
                exact .llam (.refl _) hh
              refine ⟨_, .select hle (hsv.inits (.refl _)) hk hcls, fun d c ha => ?_⟩
              have := hocc d c
              have h5 := hcls.occ_le (.tok d c)
              have h6 := h4 d c ha
              simp only [Tm.occ, Item.up, Clauses.occ_ren_tok, Tm.occ_ren_tok]
              omega
  | @selSkip e vs k c cs hne =>
      intro Γ C X ρ S s S' _ _ _ hi
      match hi with
      | .atom ha _ => exact ha.elim
      | .select hle hvs hk hcls =>
          cases hcls with
          | cons _ hrest =>
              exact ⟨_, .select hle hvs hk hrest, fun d c _ => by
                simp only [Tm.occ, Clauses.occ]; omega⟩
  | @selArm e vs k ps b cs bs htake =>
      intro Γ C X ρ S s S' hpc _ hl hi
      cases hl with
      | select hvsL hk hkb hU hω hωL ht hc =>
          subst hk
          obtain ⟨T0, ρ0, ⟨ps0, R0, ρv, ρk, he, -, -, hvv, hvsT, hkv, hkt, -, -⟩, hs, hx⟩ := ht.head
          obtain ⟨A', ρ', ⟨-, B', ρl, hfn, -⟩, -, hch⟩ := hkt.head
          subst hfn
          obtain ⟨hR, -, -⟩ := hch.lfn
          cases hR
          have hkt' := llam_retype hkt hx (by intro h; cases h) hs
          cases hc _ List.mem_cons_self with
          | mk he2 hp hkk _ hUb _ _ _ _ _ =>
              rw [he] at he2; cases he2
              obtain ⟨hσL, -, hlen, -⟩ := sel_bind ho hpc hω hωL hvsL hkb hU hvv hvsT hkt' hp hkk htake
              match hi with
              | .atom ha _ => exact ha.elim
              | .select hle hvs hk0 hcls =>
                  cases hcls with
                  | cons hcl hrest =>
                      cases hcl with
                      | plain hb0 =>
                          have hall : VIs os S' (vs ++ [_]) (_ ++ [_]) :=
                            ((hvs.vis hvv).append (.cons (VI.of hk0 .llam) .nil)).at (imask_pat S').symm
                          obtain ⟨sbs, hsbs, hocc⟩ := Pat.takeAll_vi _ hall htake
                          refine ⟨_, (hb0.run_body (.refl _) (Pat.takeAll_length _ htake) hsbs).mono hle,
                            fun d c ha => ?_⟩
                          have := shadow_subst_occ_le (c := c) hσL (fun j hj => hUb j (by
                            rw [← (LinClause.len hp hkk).1, ← hlen]; exact hj)) ha
                            (fun a => hb0.occ_le a) hsbs
                          have htk := hocc (.tok d c)
                          simp only [Tm.occ, Clauses.occ, Clause.occ, Item.up, Tms.occ_append, Tms.occ]
                            at htk ⊢
                          omega
  | @selGuard e vs k ps g b cs bs htake =>
      intro Γ C X ρ S s S' hpc _ hl hi
      cases hl with
      | select hvsL hk hkb hU hω hωL ht hc =>
          subst hk
          obtain ⟨T0, ρ0, ⟨ps0, R0, ρv, ρk, he, -, -, hvv, hvsT, hkv, hkt, -, -⟩, hs, hx⟩ := ht.head
          obtain ⟨A', ρ', ⟨-, B', ρl, hfn, -⟩, -, hch⟩ := hkt.head
          subst hfn
          obtain ⟨hR, -, -⟩ := hch.lfn
          cases hR
          have hkt' := llam_retype hkt hx (by intro h; cases h) hs
          cases hc _ List.mem_cons_self with
          | mk he2 hp hkk _ hUb _ hgN _ _ _ =>
              rw [he] at he2; cases he2
              obtain ⟨hσL, -, hlen, -⟩ := sel_bind ho hpc hω hωL hvsL hkb hU hvv hvsT hkt' hp hkk htake
              match hi with
              | .atom ha _ => exact ha.elim
              | .select hle hvs hk0 hcls =>
                  cases hcls with
                  | cons hcl hrest =>
                      cases hcl with
                      | guard hg0 hb0 =>
                          have hall : VIs os S' (vs ++ [_]) (_ ++ [_]) :=
                            ((hvs.vis hvv).append (.cons (VI.of hk0 .llam) .nil)).at (imask_pat S').symm
                          obtain ⟨sbs, hsbs, hocc⟩ := Pat.takeAll_vi _ hall htake
                          have hgi := hg0.run_body (.refl _) (Pat.takeAll_length _ htake) hsbs
                          have hbi := hb0.run_body (.refl _) (Pat.takeAll_length _ htake) hsbs
                          refine ⟨_, .ite (hgi.mono hle) hbi (.select (.refl _) hvs hk0 hrest),
                            fun d c ha => ?_⟩
                          have := shadow_subst_occ_le (c := c) hσL (fun j hj => hUb j (by
                            rw [← (LinClause.len hp hkk).1, ← hlen]; exact hj)) ha
                            (fun a => hb0.occ_le a) hsbs
                          have hgz := NoOwned.subst hσL (hgN g rfl) _ (show Owned os Γ C (.tok d c) from ha)
                          simp only [Item.up_zero] at hgz
                          have hgs := hgi.occ_le (.tok d c)
                          have htk := hocc (.tok d c)
                          simp only [Tm.occ, Clauses.occ, Clause.occ, Item.up, Tms.occ_append, Tms.occ]
                            at htk ⊢
                          omega
  | selNone =>
      intro Γ C X ρ S s S' _ _ _ hi
      match hi with
      | .atom ha _ => exact ha.elim
      | .select hle hvs hk _ =>
          exact ⟨_, .app ((hk.unmask (.refl _)).mono hle)
            (.cons (.perform (hvs.unmask (.refl _))) (.nil (.refl _))), fun d c _ => by
              simp only [Tm.occ, Tms.occ, Clauses.occ]; omega⟩
  | @field A i E j π d' args c' fs v hi hE hget hj =>
      intro Γ C X ρ S s S' hpc h hl hin
      have hnv : ¬ Value (Tm.field j (.brw (depth E) π)) := by intro h; cases h
      have hnx : ∀ k, Tm.field j (.brw (depth E) π) ≠ .var k := by intro k h; cases h
      obtain ⟨B, ρ0, ⟨ρi, ρb, ht, -, hp, -, -, rfl⟩, -, -⟩ := h.head
      cases hl with
      | scope hiL hk hkq hbL _ _ =>
          have hplain := plug_lin_plain E hnv hnx hbL
          have hv0 := field_noOwned ho hi ht hiL hget hj E (plug_lin_inv E hnv hnx hbL)
          -- the hole, with the field for the read
          have hole : ∀ {x S1 si b' X0}, Init os S i si S1 → Init os (icons x S1) (plug E
              (.field j (.brw (depth E) π))) b' X0 →
              ∃ b'', Init os (icons x S1) (plug E (v.ren (· + (depth E + 1)))) b'' X0 ∧
                ∀ d c, os.token d ∧ ¬ (os.dataKind d).dup → b''.occ (.tok d c) ≤ b'.occ (.tok d c) := by
            intro x S1 si b' X0 h1 h2
            obtain ⟨H, u, H', g, hv⟩ := plug_init_inv E hE hplain hnv h2
            obtain ⟨sc, hsc⟩ := (VI.of h1 hi).getAt π hget
            obtain ⟨fs', -, hfs⟩ := hsc.con_inv
            obtain ⟨sv, -, hvi⟩ := hfs.get hj
            have hpush := hvi.push (n := depth E + 1) (H := H) (hv.pat_body.trans h1.shape.pat)
            cases hv.hole with
            | atom ha _ => exact ha.elim
            | field h3 =>
                cases h3 with
                | atom _ hle =>
                    refine ⟨_, hv.same _ _ (hpush.out hle), fun d c ha => ?_⟩
                    have h0 := hv0 _ (show Owned os Γ C (.tok d c) from ha)
                    simp only [Item.up_zero] at h0
                    have h1' := hvi.occ_le (.tok d c)
                    have e1 := hv.occ (sv.ren (· + (depth E + 1))) d c
                    have e2 := hv.occ (.field j (.brw (depth E) π)) d c
                    rw [hv.shadow]
                    simp only [Tm.occ, Tm.occ_ren_tok] at e1 e2 ⊢
                    omega
          match hin with
          | .atom ha _ => exact ha.elim
          | .scopeD h1 hd h2 =>
              obtain ⟨b'', a, b⟩ := hole h1 h2
              exact ⟨_, .scopeD h1 hd a, fun d c ha => by
                have := b d c ha; simp only [Tm.occ, Item.up]; omega⟩
          | .scopeF h1 hd h2 =>
              obtain ⟨b'', a, b⟩ := hole h1 h2
              exact ⟨_, .scopeF h1 hd a, fun d c ha => by
                have := b d c ha; simp only [Tm.occ, Item.up]; omega⟩
          | .scopeE h1 hvi hd h2 =>
              obtain ⟨b'', a, b⟩ := hole h1 h2
              exact ⟨_, .scopeE h1 hvi hd a, fun d c ha => by
                have := b d c ha; simp only [Tm.occ, Item.up]; omega⟩
  | @write A i E π v i' hi hE hv hset =>
      intro Γ C X ρ S s S' hpc h hl hin
      have hnv : ¬ Value (Tm.write (.mbrw (depth E) π) v) := by intro h; cases h
      have hnx : ∀ k, Tm.write (.mbrw (depth E) π) v ≠ .var k := by intro k h; cases h
      have hc := write_closed hpc.2 h hv
      have hlow : v.lower (depth E + 1) = v := hc _
      rw [hlow] at hset
      cases hl with
      | scope hiL hk hkq hbL _ _ =>
          have hplain := plug_lin_plain E hnv hnx hbL
          -- the new value of the place, and the body with the write done
          have hole : ∀ {x S1 si b' X0}, Init os S i si S1 → Init os (icons x S1) (plug E
              (.write (.mbrw (depth E) π) v)) b' X0 →
              ∃ si' b'', Init os S i' si' S1 ∧ Init os (icons x S1) (plug E .unit) b'' X0 ∧
                ∀ d c, si'.occ (.tok d c) + b''.occ (.tok d c) ≤ si.occ (.tok d c) + b'.occ (.tok d c) ∧
                  b''.occ (.tok d c) ≤ b'.occ (.tok d c) := by
            intro x S1 si b' X0 h1 h2
            obtain ⟨H, u, H', g, hvE⟩ := plug_init_inv E hE hplain hnv h2
            have e2 := hvE.occ u
            have hsh := hvE.shadow
            cases hvE.hole with
            | atom ha _ => exact ha.elim
            | write h3 h4 =>
                cases h3 with
                | atom _ hle =>
                    obtain ⟨s', hvi', hocc⟩ := (VI.of (h4.mono hle) hv).lower hc (n := depth E + 1) (T := S)
                      (fun k e => samePat_none (h1.shape.pat.symm.trans hvE.pat_body.symm) (by
                        simpa [idrop] using e))
                    obtain ⟨si', hsi', hocc2⟩ := VI.setAt π (VI.of h1 hi) hvi' hset
                    have hout : ILe H' H := ((h4.value hv).2.1).trans hle
                    refine ⟨si', _, hsi'.out (h1.value hi).2.1, hvE.same _ _ (.atom trivial hout),
                      fun d c => ?_⟩
                    have := hocc d c
                    have := hocc2 (.tok d c)
                    have e1 := hvE.occ .unit d c
                    have e2 := e2 d c
                    rw [hsh]
                    simp only [Tm.occ] at e1 e2 ⊢
                    omega
          match hin with
          | .atom ha _ => exact ha.elim
          | .scopeD h1 hd h2 =>
              obtain ⟨si', b'', a1, a2, b⟩ := hole h1 h2
              exact ⟨_, .scopeD a1 hd a2, fun d c _ => by
                have := b d c; simp only [Tm.occ, Item.up]; omega⟩
          | .scopeF h1 hd h2 =>
              obtain ⟨si', b'', a1, a2, b⟩ := hole h1 h2
              exact ⟨_, .scopeF a1 hd a2, fun d c _ => by
                have := b d c; simp only [Tm.occ, Item.up]; omega⟩
          | .scopeE h1 hvi hd h2 =>
              obtain ⟨si', b'', a1, a2, b⟩ := hole h1 h2
              exact ⟨_, .scopeE a1 (Value.setAt π hi hv hset) hd a2, fun d c _ => by
                have := b d c; simp only [Tm.occ, Item.up]; omega⟩
  | runVal =>
      intro Γ C X ρ S s S' _ _ _ hi
      match hi with
      | .atom ha _ => exact ha.elim
      | .run hle hb0 =>
          exact ⟨_, (hb0.unmask (.refl _)).mono hle, fun d c _ => by simp only [Tm.occ]; omega⟩
  | runOut =>
      intro Γ C X ρ S s S' _ _ _ hi
      match hi with
      | .atom ha _ => exact ha.elim
      | .run hle hb0 =>
          exact ⟨_, .perform (.cons (.info hle hb0) (.nil (.refl _))), fun d c _ => by
            simp only [Tm.occ, Tms.occ]; omega⟩
  | runDrop =>
      intro Γ C X ρ S s S' _ _ _ hi
      match hi with
      | .atom ha _ => exact ha.elim
      | .run hle hb0 =>
          exact ⟨_, .perform (.nil hle), fun d c _ => by simp [Tm.occ, Tms.occ]⟩
  | @frame F F' t t' hF hn hst ih =>
      intro Γ C X ρ S s S' hpc h hl hi
      have htv := hst.not_value
      have htx := hst.not_var
      obtain ⟨H0, ρh, hth, -⟩ := F.replace htv h
      have ih' := @ih (F.lctx sg Γ) (F.lflags C) H0 ρh
      rcases Frame.next_rel hn with rfl | ⟨d0, n, T, ρ', rfl, rfl⟩
      · obtain ⟨H, u, H', g, hv⟩ := Frame.init_inv hF (F'.lin_plain hl) htv hi
        obtain ⟨u', hu', hocc⟩ := ih' (hpc.frame F' hl) (F'.unmask hth) (F'.lin_inv htv htx hl) hv.hole
        refine ⟨g u', hv.same _ _ hu', fun d c ha => ?_⟩
        have := hocc d c ha
        have a1 := hv.occ u d c
        have a2 := hv.occ u' d c
        rw [hv.shadow]; omega
      · have hi : Init os S (.run d0 (n + 1) T ρ' t) s S' := hi
        match hi with
        | .atom ha _ => exact ha.elim
        | .run hle hb0 =>
            obtain ⟨u', hu', hocc⟩ := ih' (hpc.frame _ hl) (Frame.unmask _ hth)
              (Frame.lin_inv _ htv htx hl) hb0
            exact ⟨.run d0 n T ρ' u', .run hle hu', fun d c ha => by
              have := hocc d c ha; simp only [Tm.occ]; omega⟩

/-- T2: an owned opaque value that is in at most `n` places of a program
that passes the use check and the init check is, the values of emptied
places apart, in at most `n` places after any number of steps. With
`n = 1`: it is never in two places that can be read. -/
theorem owned_unique {os sg} (ho : OwnSigOk os sg) (hb : Builtins sg) (hsig : SigOk sg)
    (hd : DefsOk sg) (hdl : DefsLin os sg) (hdi : DefsInit os sg) {t t'} (hs : Steps sg t t') :
    ∀ {Γ C X ρ S s S'}, PlaceCtx os Γ C → HasType sg Γ t X ρ → Lin os sg Γ C t → Init os S t s S' →
      ∃ s', Init os S t' s' S' ∧
        ∀ d c, os.token d ∧ ¬ (os.dataKind d).dup → s'.occ (.tok d c) ≤ s.occ (.tok d c) := by
  induction hs with
  | refl => intro Γ C X ρ S s S' _ _ _ hi; exact ⟨s, hi, fun _ _ _ => Nat.le_refl _⟩
  | step st _ ih =>
      intro Γ C X ρ S s S' hpc h hl hi
      obtain ⟨P, hP, hl'⟩ := lin_preservation ho hb hsig hd hdl st hpc h hl
      obtain ⟨s1, hi1, h1⟩ := init_step ho hb hsig hd hdl hdi st hpc h hl hi
      obtain ⟨s2, hi2, h2⟩ := ih (hpc.append hP) ((preservation hb hsig hd st h).weak_end P) hl' hi1
      exact ⟨s2, hi2, fun d c ha => Nat.le_trans (h2 d c ha) (h1 d c ha)⟩

/-! ## What the check takes and rejects -/

/-- A `var` of a value that is not duplicable may be read once. -/
theorem move_accepted {os S A i si} (hi : Init os S i si S) (hd : ¬ (A.kind os).dup) :
    Init os S (.scope A i (.get (.var 0))) (.scope A si (.get (.var 0))) S :=
  .scopeF hi hd (.getMove (.refl _) rfl)

/-- Reading it twice is rejected. -/
theorem move_twice_rejected {os S A i d args c s S'} (hd : ¬ (A.kind os).dup) :
    ¬ Init os S (.scope A i (.con d args c [.get (.var 0), .get (.var 0)])) s S' := by
  -- a second read of a place that the first left empty
  have second : ∀ {T u T'}, T 0 = some PSt.empty → ¬ Init os T (.get (.var 0)) u T' := by
    intro T u T' h0 h
    cases h with
    | atom ha _ => exact ha.elim
    | getFree _ hc => have := hc 0 rfl; rw [h0] at this; cases this
    | getMove hle hf =>
        rcases hle 0 with e | ⟨e, _⟩
        · rw [hf, h0] at e; cases e
        · rw [hf] at e; cases e
  have body : ∀ {x S1 u X}, x ≠ none →
      ¬ Init os (icons x S1) (.con d args c [.get (.var 0), .get (.var 0)]) u X := by
    intro x S1 u X hx h
    cases h with
    | atom ha _ => exact ha.elim
    | con h1 =>
        cases h1 with
        | cons hg1 hrest =>
            cases hrest with
            | cons hg2 _ =>
                cases hg1 with
                | atom ha _ => exact ha.elim
                | getFree _ hc => exact hx (hc 0 rfl)
                | getMove _ _ => exact second (by simp [iset]) hg2
  intro h
  match h with
  | .atom ha _ => exact ha.elim
  | .scopeD _ hd' _ => exact hd hd'
  | .scopeF _ _ h2 => exact body (by simp) h2
  | .scopeE _ _ _ h2 => exact body (by simp) h2

end Proto.Nib
