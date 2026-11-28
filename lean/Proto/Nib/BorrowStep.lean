import Proto.Nib.Borrow
import Proto.Nib.Own

/-!
# A step keeps the borrow check

`docs/design/ownership.md`「Borrows」. T4: a closed program that passes
the borrow check `Bc` passes it after any number of steps
(`bc_preservation`, `bc_steps`), so at every call it reaches, what one
argument may write no other argument and not the function touches
(`call_apart`), and the `&mut` arguments of a call name places two by two
distinct (`mut_args_distinct`).
-/

namespace Proto.Nib

/-! ## Variables read as themselves -/

/-- `M2` says no more than `M1` of what each variable reaches. -/
def EntLe (M2 M1 : MCtx) : Prop :=
  ∀ (i : Nat) (e2 : Entry), M2[i]? = some e2 →
    ∃ e1, M1[i]? = some e1 ∧ e1.mode = e2.mode ∧ ∀ (m : Bool) (n : Nat), e2.fp m n → e1.fp m n

theorem EntLe.refl (M : MCtx) : EntLe M M := fun _ e h => ⟨e, h, rfl, fun _ _ h => h⟩

theorem Ref.le {M1 M2 : MCtx} (h : EntLe M2 M1) {c : Bool} {i : Nat} {m : Bool} {n : Nat}
    (hr : Ref M2 c i m n) : Ref M1 c i m n := by
  obtain ⟨hc, rfl | ⟨e, n', he, hf, rfl⟩⟩ := hr
  · exact ⟨hc, .inl rfl⟩
  · obtain ⟨e1, he1, -, hfp⟩ := h i e he
    exact ⟨hc, .inr ⟨e1, n', he1, hfp _ _ hf, rfl⟩⟩

/-- The check, read where the variables have the same types or more, and
reach no more. -/
theorem Bc.var_subst {sg : Sig} {Γ1 Γ2 : Ctx} {M1 M2 : MCtx} {t : Tm}
    (ok : SubstOk sg .var Γ1 Γ2) (hM : EntLe M2 M1) (h : Bc sg Γ1 M1 t) : Bc sg Γ2 M2 t := by
  have e := Tm.subst_var t
  rw [← e]
  refine h.subst (L := fun i _ n => n = i) ⟨ok, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i m n ht
    have ht' : VarTouch M2 i m n := by simpa only [Tm.touch] using ht
    obtain ⟨e2, c, he, hm, hr⟩ := ht'
    obtain ⟨e1, he1, hmode, -⟩ := hM i e2 he
    exact .inr ⟨n, ⟨e1, c, he1, hmode.trans hm, hr.le hM⟩, rfl⟩
  · intro i c m n ht
    have ht' : Ref M2 c i m n := by simpa only [Tm.placeRef] using ht
    exact .inr ⟨n, ht'.le hM, rfl⟩
  · intro i j n hi hj _ _
    exact hi.symm.trans hj
  · intro i A hi hu
    obtain ⟨ht, -⟩ := (ok i A hi).1 hu
    obtain ⟨A0, ρ0, hh, -, -⟩ := ht.head
    obtain ⟨hj', hu', -⟩ := hh
    exact .var hj' hu'

/-- What passes the check seeing the variables hidden passes it seeing
them. -/
theorem Bc.unmask {sg : Sig} {Γ : Ctx} {M : MCtx} {t : Tm} (Θ : Ctx)
    (h : Bc sg (Θ ++ Γ.map (Ty.mask sg)) M t) : Bc sg (Θ ++ Γ) M t := by
  have ok := (SubstOk.unmask sg Γ).upN Θ
  rw [upN_var] at ok
  exact h.var_subst ok (EntLe.refl M)

theorem EntLe.padCons {k : Nat} {M : MCtx} {fp fp' : Bool → Nat → Prop}
    (h : ∀ m n, fp' m n → fp m n) (c : Option Bool) :
    EntLe (padM k (⟨c, fp'⟩ :: M)) (padM k (⟨c, fp⟩ :: M)) := by
  intro i e2 he
  by_cases hi : i < k
  · rw [padM_get_lt _ hi] at he ⊢
    exact ⟨e2, he, rfl, fun _ _ h => h⟩
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + k := ⟨i - k, by omega⟩
    rw [padM_get_ge] at he ⊢
    cases j with
    | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at he
        subst he
        exact ⟨_, rfl, rfl, h⟩
    | succ j => exact ⟨e2, by simpa using he, rfl, fun _ _ h => h⟩

/-- An arm checked with a continuation that reaches more is checked with
one that reaches less. -/
theorem BcClause.anti {sg : Sig} {Γ : Ctx} {M : MCtx} {T : Ty} {ρ : Row} {fp fp' : Bool → Nat → Prop}
    {c : Clause} (h : BcClause sg Γ M T ρ fp c) (hf : ∀ m n, fp' m n → fp m n) :
    BcClause sg Γ M T ρ fp' c := by
  cases h with
  | mk he hp hk hb hg =>
      rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact .mk he hp (.inl ⟨rfl, rfl, rfl⟩)
          (hb.var_subst (SubstOk.var _ _) (EntLe.padCons hf _))
          (fun g' e => (hg g' e).var_subst (SubstOk.var _ _) (EntLe.padCons hf _))
      · exact .mk he hp (.inr ⟨rfl, rfl, rfl⟩) hb hg

/-! ## Closed terms -/

/-- A term that names no variable around it. -/
def Tm.Closed (t : Tm) : Prop := ∀ σ : Nat → Tm, t.subst σ = t

theorem HasType.closedTm {sg : Sig} {t : Tm} {A : Ty} {ρ : Row} (h : HasType sg [] t A ρ) :
    t.Closed :=
  fun _ => h.subst_id (fun i B hi => by simp at hi)

theorem Tm.Closed.ren {t : Tm} (h : t.Closed) (ξ : Nat → Nat) : t.ren ξ = t := by
  rw [Tm.ren_as_subst]; exact h _

/-- A closed term touches nothing. -/
theorem Tm.Closed.no_touch {t : Tm} {M : MCtx} {m : Bool} {n : Nat} (h : t.Closed) :
    ¬ t.touch M m n := by
  intro ht
  rw [← h (fun _ => .unit)] at ht
  have H : Sim (fun _ _ _ => False) (fun _ _ => False) (fun _ => Tm.unit) M M :=
    ⟨fun i m n h => by simp [Tm.touch] at h, fun i c m n h => by simp [Tm.placeRef] at h⟩
  rcases Tm.touch_subst0 H ht with hj | ⟨_, _, hl⟩
  · exact hj
  · exact hl

/-- The variables around are places, or hidden. -/
def LocalCtx (sg : Sig) (Γ : Ctx) : Prop := ∀ (n : Nat) (B : Ty), Γ[n]? = some B → Local sg B

theorem Value.closedTm {sg : Sig} {Γ : Ctx} {v : Tm} {A : Ty} {ρ : Row} (hv : Value v)
    (hΓ : LocalCtx sg Γ) (h : HasType sg Γ v A ρ) (hp : Portable sg A) : v.Closed :=
  (h.unplace hΓ hv hp).closedTm

/-- A closed term that passes the check where every variable is hidden
passes it anywhere. -/
theorem Bc.closed {sg : Sig} {Γ1 Γ2 : Ctx} {M1 M2 : MCtx} {t : Tm} (hc : t.Closed)
    (hΓ : ∀ (i : Nat) (A : Ty), Γ1[i]? = some A → A = .hidden) (h : Bc sg Γ1 M1 t) :
    Bc sg Γ2 M2 t := by
  rw [← hc (fun _ => .unit)]
  refine h.subst (L := fun _ _ _ => False) ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i A hi
    cases hΓ i A hi
    exact ⟨fun hu => absurd hu (by simp [Ty.Usable]), fun B hB => by cases hB⟩
  · intro i m n ht; simp [Tm.touch] at ht
  · intro i c m n ht; simp [Tm.placeRef] at ht
  · intro i j n hi; exact hi.elim
  · intro i A hi hu; exact .leaf trivial

/-- A value of a type that names no place passes the check anywhere. -/
theorem Bc.closed_value {sg : Sig} {Γ Γ' : Ctx} {M M' : MCtx} {v : Tm} {A : Ty} {ρ : Row}
    (hΓ : LocalCtx sg Γ) (hv : Value v) (h : HasType sg Γ v A ρ) (hp : Portable sg A)
    (hb : Bc sg Γ M v) : Bc sg Γ' M' v := by
  refine Bc.closed (hv.closedTm hΓ h hp) ?_ (Bc.mask_value hv h hp hb)
  intro i B hi
  simp only [List.getElem?_map, Option.map_eq_some_iff] at hi
  obtain ⟨C, hC, rfl⟩ := hi
  exact Ty.mask_of_local (hΓ i C hC)

/-- A closed term that passes the check passes it anywhere. -/
theorem Bc.of_closed {sg : Sig} {Γ : Ctx} {M : MCtx} {t : Tm} {A : Ty} {ρ : Row}
    (h : HasType sg [] t A ρ) (hb : Bc sg [] [] t) : Bc sg Γ M t :=
  Bc.closed h.closedTm (fun i A hi => by simp at hi) hb

/-! ## Variables that reach nothing -/

/-- No variable reaches anything: the variables around a running program
are places. -/
def PlainM (M : MCtx) : Prop := ∀ e ∈ M, e = Entry.plain

theorem PlainM.nil : PlainM [] := fun e he => by cases he

theorem PlainM.cons {M : MCtx} (h : PlainM M) : PlainM (Entry.plain :: M) := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · rfl
  · exact h e he

theorem padM_one (M : MCtx) : padM 1 M = Entry.plain :: M := rfl

theorem PlainM.pad {M : MCtx} (h : PlainM M) : ∀ k, PlainM (padM k M)
  | 0 => h
  | k + 1 => by rw [padM_succ]; exact (PlainM.pad h k).cons

theorem PlainM.mok {sg : Sig} {Γ : Ctx} {M : MCtx} (h : PlainM M) : MOk sg Γ M := by
  intro i e c he hm
  cases h e (List.mem_of_getElem? he)
  simp [Entry.plain] at hm

/-! ## Parts of a call, replaced -/

theorem Away.left {sg : Sig} {Γ : Ctx} {M : MCtx} {t u a : Tm} (hty : HoleTy sg Γ t u)
    (hm : ∀ m n, u.touch M m n → t.touch M m n) (h : Away sg Γ M t a) : Away sg Γ M u a := by
  rcases h with ⟨A, ρ, ht, hp⟩ | h | h
  · exact .inl ⟨A, ρ, hty A ρ ht, hp⟩
  · exact .inr (.inl h)
  · exact .inr (.inr fun n => ⟨fun hu => (h n).1 (hm _ _ hu), fun hu => (h n).2 (hm _ _ hu)⟩)

theorem Away.right {sg : Sig} {Γ : Ctx} {M : MCtx} {t u a : Tm} (hty : HoleTy sg Γ t u)
    (hm : ∀ m n, u.touch M m n → t.touch M m n) (h : Away sg Γ M a t) : Away sg Γ M a u := by
  rcases h with h | ⟨A, ρ, ht, hp⟩ | h
  · exact .inl h
  · exact .inr (.inl ⟨A, ρ, hty A ρ ht, hp⟩)
  · exact .inr (.inr fun n =>
      ⟨fun ha hu => (h n).1 ha (hm _ _ hu), fun ha hu => (h n).2 ha (hm _ _ hu)⟩)

theorem pairwise_replace {α : Type} {R : α → α → Prop} {t u : α} (hl : ∀ a, R a t → R a u)
    (hr : ∀ a, R t a → R u a) :
    ∀ (xs ys : List α), (xs ++ t :: ys).Pairwise R → (xs ++ u :: ys).Pairwise R
  | [], ys, h => by
      rw [List.nil_append, List.pairwise_cons] at h ⊢
      exact ⟨fun a ha => hr a (h.1 a ha), h.2⟩
  | x :: xs, ys, h => by
      rw [List.cons_append, List.pairwise_cons] at h ⊢
      refine ⟨fun a ha => ?_, pairwise_replace hl hr xs ys h.2⟩
      rcases List.mem_append.mp ha with ha | ha
      · exact h.1 a (List.mem_append_left _ ha)
      · rcases List.mem_cons.mp ha with rfl | ha
        · exact hl x (h.1 t (List.mem_append_right _ List.mem_cons_self))
        · exact h.1 a (List.mem_append_right _ (List.mem_cons_of_mem _ ha))

theorem mem_replace {α : Type} {P : α → Prop} {xs ys : List α} {t u : α}
    (h : ∀ a, a ∈ xs ++ t :: ys → P a) (hu : P u) : ∀ a, a ∈ xs ++ u :: ys → P a := by
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact h a (List.mem_append_left _ ha)
  · rcases List.mem_cons.mp ha with rfl | ha
    · exact hu
    · exact h a (List.mem_append_right _ (List.mem_cons_of_mem _ ha))

/-! ## What a frame touches -/

theorem Tms.touch_append {M : MCtx} {m : Bool} {n : Nat} {xs ys : List Tm} :
    Tms.touch M m n (xs ++ ys) ↔ Tms.touch M m n xs ∨ Tms.touch M m n ys := by
  induction xs with
  | nil => simp [Tms.touch]
  | cons x xs ih => simp [Tms.touch, ih, or_assoc]

/-- What a frame with its hole filled touches: what the frame touches, or
what is in the hole. -/
theorem Frame.touch_plug (F : Frame) {t : Tm} {M : MCtx} {m : Bool} {n : Nat} :
    (F.plug t).touch M m n ↔
      (F.plug .unit).touch M m n ∨ t.touch (padM F.depth M) m (n + F.depth) := by
  cases F with
  | handleF ret cls =>
      cases ret <;> simp [Frame.plug, Tm.touch, Frame.depth, padM_zero] <;> grind
  | _ =>
      simp only [Frame.plug, Tm.touch, Tms.touch, Tms.touch_append, Frame.depth, padM_zero,
        padM_one, Nat.add_zero, false_or, or_false]
      try grind

theorem plug_touch : ∀ (E : List Frame) {t : Tm} {M : MCtx} {m : Bool} {n : Nat},
    (plug E t).touch M m n ↔
      (plug E .unit).touch M m n ∨ t.touch (padM (depth E) M) m (n + depth E)
  | [], t, M, m, n => by simp [plug, depth, padM_zero, Tm.touch]
  | F :: E, t, M, m, n => by
      simp only [plug, depth]
      rw [F.touch_plug, plug_touch E, F.touch_plug (t := plug E .unit), padM_padM, or_assoc,
        Nat.add_assoc, Nat.add_comm (depth E) F.depth]

/-! ## The check through a frame -/

theorem Frame.bc_inv {sg : Sig} {Γ : Ctx} {M : MCtx} {t : Tm} (F : Frame)
    (h : Bc sg Γ M (F.plug t)) : Bc sg (F.ctx sg Γ) (padM F.depth M) t := by
  cases F <;> simp only [Frame.plug] at h <;>
    simp only [Frame.ctx, Frame.depth, padM_zero, padM_one]
  case appF => cases h with | leaf hl => exact False.elim hl | app hf _ _ => exact hf
  case argF => cases h with | leaf hl => exact False.elim hl | app _ ha _ => exact ha _ (by simp)
  case iteF => cases h with | leaf hl => exact False.elim hl | ite hc _ _ => exact hc
  case scopeI => cases h with | leaf hl => exact False.elim hl | scope hi _ => exact hi
  case scopeB => cases h with | leaf hl => exact False.elim hl | scope _ hb => exact hb
  case setR => cases h with | leaf hl => exact False.elim hl | set hv => exact hv
  case perfF => cases h with | leaf hl => exact False.elim hl | perform ha => exact ha _ (by simp)
  case handleF => cases h with | leaf hl => exact False.elim hl | handle hb => exact hb
  case runF => cases h with | leaf hl => exact False.elim hl | run hb => exact hb
  case tagF => cases h with | leaf hl => exact False.elim hl | tag hb => exact hb
  case conF => cases h with | leaf hl => exact False.elim hl | con hf => exact hf _ (by simp)
  case projF => cases h with | leaf hl => exact False.elim hl | proj hb => exact hb
  case fieldF => cases h with | leaf hl => exact False.elim hl | field hb => exact hb
  case writeL => cases h with | leaf hl => exact False.elim hl | write hb _ => exact hb
  case writeR => cases h with | leaf hl => exact False.elim hl | write _ hv => exact hv

/-- The hole of a frame replaced by a term that passes the check, touches
no more, and has the hole's types. -/
theorem Frame.bc {sg : Sig} {Γ : Ctx} {M : MCtx} {t u : Tm} (F F' : Frame) (hr : FrameRel F F')
    (h : Bc sg Γ M (F.plug t)) (hu : Bc sg (F.ctx sg Γ) (padM F.depth M) u)
    (hm : ∀ m n, u.touch (padM F.depth M) m n → t.touch (padM F.depth M) m n)
    (hty : HoleTy sg (F.ctx sg Γ) t u) : Bc sg Γ M (F'.plug u) := by
  rcases hr with rfl | ⟨d, n, T, ρ, rfl, rfl⟩
  case inr =>
    simp only [Frame.plug] at h ⊢
    simp only [Frame.ctx, Frame.depth, padM_zero] at hu
    cases h with | leaf hl => exact False.elim hl | run _ => exact .run hu
  cases F' <;> simp only [Frame.plug] at h ⊢ <;>
    simp only [Frame.ctx, Frame.depth, padM_zero, padM_one] at hu hm hty
  case appF args =>
    cases h with
    | leaf hl => exact False.elim hl
    | app hf ha hp =>
        rw [List.pairwise_cons] at hp
        exact .app hu ha (List.pairwise_cons.mpr ⟨fun a ha' => (hp.1 a ha').left hty hm, hp.2⟩)
  case argF f vs rest =>
    cases h with
    | leaf hl => exact False.elim hl
    | app hf ha hp =>
        exact .app hf (mem_replace ha hu)
          (pairwise_replace (fun a h => h.right hty hm) (fun a h => h.left hty hm) (f :: vs) rest hp)
  case iteF a b =>
    cases h with | leaf hl => exact False.elim hl | ite _ ht hf => exact .ite hu ht hf
  case scopeI A b =>
    cases h with | leaf hl => exact False.elim hl | scope _ hb => exact .scope hu hb
  case scopeB A i =>
    cases h with | leaf hl => exact False.elim hl | scope hi _ => exact .scope hi hu
  case setR c => cases h with | leaf hl => exact False.elim hl | set _ => exact .set hu
  case perfF e vs rest =>
    cases h with | leaf hl => exact False.elim hl | perform ha => exact .perform (mem_replace ha hu)
  case handleF ret cls =>
    cases h with
    | leaf hl => exact False.elim hl
    | handle hb hbt hr hrow hcl hrb haw hcls =>
        refine .handle hu (hty _ _ hbt) hr hrow hcl hrb (fun r e => (haw r e).left hty hm)
          (fun c hc => (hcls c hc).anti ?_)
        intro m n ht
        have e1 := (Frame.handleF ret cls).touch_plug (t := u) (M := M) (m := m) (n := n)
        have e2 := (Frame.handleF ret cls).touch_plug (t := t) (M := M) (m := m) (n := n)
        simp only [Frame.plug, Frame.depth, padM_zero, Nat.add_zero] at e1 e2
        rcases e1.mp ht with h1 | h1
        · exact e2.mpr (.inl h1)
        · exact e2.mpr (.inr (hm _ _ h1))
  case runF d n T ρ => cases h with | leaf hl => exact False.elim hl | run _ => exact .run hu
  case tagF a => cases h with | leaf hl => exact False.elim hl | tag _ => exact .tag hu
  case conF d args c vs rest =>
    cases h with | leaf hl => exact False.elim hl | con hf => exact .con (mem_replace hf hu)
  case projF i => cases h with | leaf hl => exact False.elim hl | proj _ => exact .proj hu
  case fieldF i => cases h with | leaf hl => exact False.elim hl | field _ => exact .field hu
  case writeL v =>
    cases h with | leaf hl => exact False.elim hl | write _ hv => exact .write hu hv
  case writeR b =>
    cases h with | leaf hl => exact False.elim hl | write hb _ => exact .write hb hu

theorem HoleTy.frame {sg : Sig} {Γ : Ctx} {t u : Tm} (F : Frame) (htv : ¬ Value t)
    (h : HoleTy sg (F.ctx sg Γ) t u) : HoleTy sg Γ (F.plug t) (F.plug u) := by
  intro X ρ hx
  obtain ⟨H, ρh, ht, k⟩ := F.replace htv hx
  exact k _ _ (h _ _ ht) (ListSet.Sub.refl _)

theorem Bc.plug_inv {sg : Sig} : ∀ (E : List Frame) {Γ : Ctx} {M : MCtx} {t : Tm},
    Bc sg Γ M (plug E t) → Bc sg (ctxOf sg E Γ) (padM (depth E) M) t
  | [], _, _, _, h => h
  | F :: E, Γ, M, t, h => by
      have := Bc.plug_inv E (F.bc_inv h)
      rw [padM_padM] at this
      simpa only [ctxOf, depth, Nat.add_comm] using this

/-- The hole of the frames replaced. -/
theorem Bc.plug_replace {sg : Sig} : ∀ (E : List Frame) {Γ : Ctx} {M : MCtx} {t u : Tm},
    ¬ Value t → Bc sg Γ M (plug E t) → Bc sg (ctxOf sg E Γ) (padM (depth E) M) u →
    (∀ m n, u.touch (padM (depth E) M) m n → t.touch (padM (depth E) M) m n) →
    HoleTy sg (ctxOf sg E Γ) t u → Bc sg Γ M (plug E u) ∧ HoleTy sg Γ (plug E t) (plug E u)
  | [], _, _, _, _, _, _, hu, _, hty => ⟨hu, hty⟩
  | F :: E, Γ, M, t, u, htv, h, hu, hm, hty => by
      have e : padM (depth (F :: E)) M = padM (depth E) (padM F.depth M) := by
        rw [padM_padM]; simp only [depth, Nat.add_comm]
      rw [e] at hu hm
      obtain ⟨hb, hty'⟩ := Bc.plug_replace E htv (F.bc_inv h) hu hm hty
      refine ⟨F.bc F (.inl rfl) h hb ?_ hty', hty'.frame F (plug_not_value E htv)⟩
      intro m n ht
      rcases (plug_touch E).mp ht with h1 | h1
      · exact (plug_touch E).mpr (.inl h1)
      · exact (plug_touch E).mpr (.inr (hm _ _ h1))

/-! ## Parts of a value -/

theorem Bc.con_inv {sg : Sig} {Γ : Ctx} {M : MCtx} {d : Nat} {a : List Ty} {c : Nat} {fs : List Tm}
    (h : Bc sg Γ M (.con d a c fs)) : ∀ f, f ∈ fs → Bc sg Γ M f := by
  cases h with | leaf hl => exact False.elim hl | con hf => exact hf

theorem Bc.getAt {sg : Sig} {Γ : Ctx} {M : MCtx} : ∀ (π : List Nat) {v w : Tm}, Bc sg Γ M v →
    v.getAt π = some w → Bc sg Γ M w
  | [], v, w, h, e => by
      simp only [Tm.getAt, Option.some.injEq] at e
      exact e ▸ h
  | i :: π, v, w, h, e => by
      cases v with
      | con d a c fs =>
          simp only [Tm.getAt, Option.bind_eq_some_iff] at e
          obtain ⟨f, hf, e'⟩ := e
          exact Bc.getAt π (h.con_inv f (List.mem_of_getElem? hf)) e'
      | _ => simp [Tm.getAt] at e

theorem Bc.setAt {sg : Sig} {Γ : Ctx} {M : MCtx} : ∀ (π : List Nat) {v u w : Tm}, Bc sg Γ M v →
    Bc sg Γ M u → v.setAt π u = some w → Bc sg Γ M w
  | [], v, u, w, _, hu, e => by
      simp only [Tm.setAt, Option.some.injEq] at e
      exact e ▸ hu
  | i :: π, v, u, w, h, hu, e => by
      cases v with
      | con d a c fs =>
          simp only [Tm.setAt] at e
          split at e
          · rename_i x hx
            simp only [Option.map_eq_some_iff] at e
            obtain ⟨w', hw', rfl⟩ := e
            refine .con fun f hf => ?_
            rcases List.mem_or_eq_of_mem_set hf with hf | rfl
            · exact h.con_inv f hf
            · exact Bc.setAt π (h.con_inv x (List.mem_of_getElem? hx)) hu hw'
          · cases e
      | _ => simp [Tm.setAt] at e


/-! ## The variables around a running program -/

theorem LocalCtx.nil (sg : Sig) : LocalCtx sg [] := fun n B h => by simp at h

theorem LocalCtx.cons {sg : Sig} {Γ : Ctx} (h : LocalCtx sg Γ) (A : Ty) :
    LocalCtx sg (.place A :: Γ) := by
  intro n B hB
  cases n with
  | zero => simp at hB; subst hB; exact .place
  | succ n => exact h n B (by simpa using hB)

theorem LocalCtx.frame {sg : Sig} {Γ : Ctx} (h : LocalCtx sg Γ) (F : Frame) :
    LocalCtx sg (F.ctx sg Γ) :=
  ctxOf_local [F] h

theorem PlainM.no_var {M : MCtx} {i : Nat} {m : Bool} {n : Nat} (h : PlainM M) :
    ¬ VarTouch M i m n := by
  rintro ⟨e, c, he, hm, -⟩
  cases h e (List.mem_of_getElem? he)
  simp [Entry.plain] at hm

/-! ## What a pattern takes -/

mutual
  /-- What a pattern takes from a value is parts of it. -/
  theorem Pat.take_sub {P : Tm → Prop}
      (hcon : ∀ d a c fs, P (.con d a c fs) → ∀ f, f ∈ fs → P f) :
      ∀ (p : Pat) (v : Tm) (bs : List Tm), p.take v = some bs → P v → ∀ b, b ∈ bs → P b
    | .bind, v, bs, h, hv => by
        simp only [Pat.take, Option.some.injEq] at h; subst h
        intro b hb; simp at hb; subst hb; exact hv
    | .wild, _, bs, h, _ => by
        simp only [Pat.take, Option.some.injEq] at h; subst h; simp
    | .int _ _, _, bs, h, _ => by simp only [Pat.take] at h; split at h <;> cases h; simp
    | .bool _, _, bs, h, _ => by simp only [Pat.take] at h; split at h <;> cases h; simp
    | .text _, _, bs, h, _ => by simp only [Pat.take] at h; split at h <;> cases h; simp
    | .narrow _, v, bs, h, hv => by
        obtain rfl := Pat.take_narrow h
        intro b hb; simp at hb; subst hb; exact hv
    | .con d c ps, v, bs, h, hv => by
        cases v with
        | con d' args c' fs =>
            simp only [Pat.take, Tm.conView] at h
            split at h
            · exact Pat.takeAll_sub hcon ps fs bs h (hcon _ _ _ _ hv)
            · cases h
        | _ => simp [Pat.take, Tm.conView] at h

  theorem Pat.takeAll_sub {P : Tm → Prop}
      (hcon : ∀ d a c fs, P (.con d a c fs) → ∀ f, f ∈ fs → P f) :
      ∀ (ps : List Pat) (vs bs : List Tm), Pat.takeAll ps vs = some bs → (∀ v, v ∈ vs → P v) →
        ∀ b, b ∈ bs → P b
    | [], [], bs, h, _ => by simp only [Pat.takeAll, Option.some.injEq] at h; subst h; simp
    | p :: ps, v :: vs, bs, h, hv => by
        simp only [Pat.takeAll] at h
        split at h
        · rename_i a b' ha hb'
          cases h
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact Pat.take_sub hcon p v a ha (hv v List.mem_cons_self) x hx
          · exact Pat.takeAll_sub hcon ps vs b' hb' (fun w hw => hv w (List.mem_cons_of_mem _ hw)) x hx
        · cases h
    | [], _ :: _, bs, h, _ => by simp [Pat.takeAll] at h
    | _ :: _, [], bs, h, _ => by simp [Pat.takeAll] at h
end

/-! ## What a step touches -/

/-- A body with values for its variables touches what the values touch, or
what it touched around its variables. -/
theorem touch_consAll {M : MCtx} {b : Tm} {vs : List Tm} {m : Bool} {n : Nat}
    (hval : ∀ v, v ∈ vs → Value v) (ht : (b.subst (consAll vs .var)).touch M m n) :
    Tms.touch M m n vs ∨ b.touch (padM vs.length M) m (n + vs.length) := by
  have H : Sim (fun i _ n => i = n + vs.length) (fun m n => Tms.touch M m n vs)
      (consAll vs .var) (padM vs.length M) M := by
    constructor
    · intro i m n h
      by_cases hi : i < vs.length
      · obtain ⟨v, hv⟩ : ∃ v, vs[i]? = some v := ⟨vs[i], by simp [hi]⟩
        rw [consAll_low vs _ i v hv] at h
        exact .inl (Tms.touch_iff.mpr ⟨v, List.mem_of_getElem? hv, h⟩)
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + vs.length := ⟨i - vs.length, by omega⟩
        rw [consAll_high] at h
        exact .inr ⟨n + vs.length, VarTouch_pad_ge.mpr ⟨n, rfl, by simpa only [Tm.touch] using h⟩, rfl⟩
    · intro i c m n h
      by_cases hi : i < vs.length
      · obtain ⟨v, hv⟩ : ∃ v, vs[i]? = some v := ⟨vs[i], by simp [hi]⟩
        rw [consAll_low vs _ i v hv] at h
        have hvl := hval v (List.mem_of_getElem? hv)
        cases hvl <;> simp [Tm.placeRef] at h
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + vs.length := ⟨i - vs.length, by omega⟩
        rw [consAll_high] at h
        exact .inr ⟨n + vs.length, Ref_pad_ge.mpr ⟨n, rfl, by simpa only [Tm.placeRef] using h⟩, rfl⟩
  rcases Tm.touch_subst0 H ht with hj | ⟨i, hti, rfl⟩
  · exact .inl hj
  · exact .inr hti

theorem touch_setAt {M : MCtx} {m : Bool} {n : Nat} : ∀ (π : List Nat) {v u w : Tm},
    v.setAt π u = some w → w.touch M m n → v.touch M m n ∨ u.touch M m n
  | [], v, u, w, e, h => by
      simp only [Tm.setAt, Option.some.injEq] at e
      exact .inr (e ▸ h)
  | i :: π, v, u, w, e, h => by
      cases v with
      | con d a c fs =>
          simp only [Tm.setAt] at e
          split at e
          · rename_i x hx
            simp only [Option.map_eq_some_iff] at e
            obtain ⟨w', hw', rfl⟩ := e
            simp only [Tm.touch] at h ⊢
            obtain ⟨f, hf, hft⟩ := Tms.touch_iff.mp h
            rcases List.mem_or_eq_of_mem_set hf with hf | rfl
            · exact .inl (Tms.touch_iff.mpr ⟨f, hf, hft⟩)
            · rcases touch_setAt π hw' hft with h1 | h1
              · exact .inl (Tms.touch_iff.mpr ⟨x, List.mem_of_getElem? hx, h1⟩)
              · exact .inr h1
          · cases e
      | _ => simp [Tm.setAt] at e

/-- The continuation of a `perform` touches what its handler touches. -/
theorem captured_touch {M : MCtx} {R : Ty} {E : List Frame} {ret : Option Tm} {cls : List Clause}
    {m : Bool} {n : Nat} (h : (captured R E ret cls).touch M m n) :
    (Tm.handle (plug E .unit) ret cls).touch M m n := by
  simp only [captured, Tm.touch, List.length_singleton] at h
  have e1 := plug_touch (Frame.handleF (renRet Nat.succ ret) (cls.map (·.ren Nat.succ)) ::
    renE Nat.succ E) (t := .var (depth E)) (M := padM 1 M) (m := m) (n := n + 1)
  simp only [plug, Frame.plug] at e1
  rcases e1.mp h with h1 | h1
  · have e2 : Tm.handle (plug (renE Nat.succ E) .unit) (renRet Nat.succ ret)
        (cls.map (·.ren Nat.succ)) = (Tm.handle (plug E .unit) ret cls).ren Nat.succ := by
      rw [Tm.ren_handle, plug_ren]; simp [Tm.ren]
    rw [e2, padM_one] at h1
    obtain ⟨n0, hn, h0⟩ := Tm.touch_succ h1
    have : n0 = n := by omega
    subst this
    exact h0
  · simp only [Tm.touch, depth, Frame.depth, depth_renE, Nat.zero_add, padM_padM] at h1
    exact (VarTouch_pad_lt (by omega) h1).elim

/-- What is written through a borrow of a place names no place. -/
theorem write_val {sg : Sig} {Γ : Ctx} {A : Ty} {E : List Frame} {π : List Nat} {v : Tm} {B : Ty}
    {ρ : Row} (hΓ : LocalCtx sg Γ) (hp : Portable sg A)
    (hb : HasType sg (.place A :: Γ) (plug E (.write (.mbrw (depth E) π) v)) B ρ) (hv : Value v) :
    ∃ C ρv, HasType sg (ctxOf sg E (.place A :: Γ)) v C ρv ∧ Portable sg C := by
  obtain ⟨H, ρh, hg, -⟩ := replace E (by intro h; cases h) hb
  obtain ⟨A0, ρ1, ⟨C, ρc, ρv, rfl, hc0, hvt, rfl⟩, -, -⟩ := hg.head
  obtain ⟨A1, ρ2, ⟨B1, B1', rfl, hn, hπ, -⟩, -, hch1⟩ := hc0.head
  cases hch1.eq (by simp [Plain]) (by simp [Plain]) (by simp [IsFn])
  cases ctxOf_place hn
  exact ⟨_, _, hvt, hp.at π hπ⟩

/-- What a place is set to names no place. -/
theorem set_val {sg : Sig} {Γ : Ctx} {A : Ty} {E : List Frame} {v : Tm} {B : Ty} {ρ : Row}
    (hb : HasType sg (.place A :: Γ) (plug E (.set (.var (depth E)) v)) B ρ) :
    ∃ C ρv, HasType sg (ctxOf sg E (.place A :: Γ)) v C ρv ∧ Portable sg C := by
  obtain ⟨H, ρh, hg, -⟩ := replace E (by intro h; cases h) hb
  obtain ⟨A0, ρ1, ⟨j, C, hj, rfl, -, hpC, hvt⟩, -, -⟩ := hg.head
  exact ⟨_, _, hvt, hpC⟩

/-- A field of what a place holds is a value of a type that names no
place. -/
theorem field_val {sg : Sig} {Γ : Ctx} {A : Ty} {i : Tm} {ρi : Row} {π : List Nat} {d0 : Nat}
    {args0 : List Ty} {c : Nat} {fs : List Tm} {j : Nat} {v : Tm} {E : List Frame} {B : Ty} {ρ : Row}
    (hi : Value i) (ht : HasType sg Γ i A ρi) (hp : Portable sg A)
    (hget : i.getAt π = some (.con d0 args0 c fs)) (hj : fs[j]? = some v)
    (hb : HasType sg (.place A :: Γ) (plug E (.field j (.brw (depth E) π))) B ρ) :
    ∃ C ρv, Value v ∧ HasType sg Γ v C ρv ∧ Portable sg C := by
  obtain ⟨H, ρh, hg, -⟩ := replace E (by intro h; cases h) hb
  obtain ⟨A0, ρ1, ⟨d, args, F, C, hdF, hFC, rfl, hbr⟩, -, hc⟩ := hg.head
  obtain ⟨A1, ρ2, ⟨B1, B1', rfl, hn, hπ, -⟩, -, hch1⟩ := hbr.head
  cases hch1.eq (by simp [Plain]) (by simp [Plain]) (by simp [IsFn])
  cases ctxOf_place hn
  obtain ⟨u, ρu, hu, huv, hut⟩ := Value.getAt_ty π hi ht hπ
  rw [hget] at hu; cases hu
  obtain ⟨A3, ρ3, ⟨cs, F', rfl, hd', hc', hf⟩, -, hch3⟩ := hut.head
  cases hch3.eq (by simp [Plain]) (by simp [Plain]) (by simp [IsFn])
  rw [hdF] at hd'; cases hd'
  have hF : F' = F := by simpa using List.mem_of_getElem? hc'
  subst hF
  obtain ⟨ρv, hvt⟩ := hf.get hj (by rw [fieldsOf, List.getElem?_map, hFC]; rfl)
  have hv : Value v := by cases huv with | con hfs => exact hfs _ (List.mem_of_getElem? hj)
  have hpv := (hp.at π hπ).field hdF (List.mem_singleton_self _)
      (by rw [fieldsOf]; exact List.mem_map_of_mem (List.mem_of_getElem? hFC))
  exact ⟨_, _, hv, hvt, hpv⟩

/-- What an arm's body touches with what its patterns took: what the
operation's values or the continuation touch, or what it touched around
its variables. -/
theorem touch_arm {M : MCtx} {ps : List Pat} {vs : List Tm} {k : Tm} {bs : List Tm} {b : Tm}
    {m : Bool} {n : Nat} (hvs : ∀ v, v ∈ vs → Value v) (hk : Value k)
    (htake : Pat.takeAll ps (vs ++ [k]) = some bs)
    (ht : (b.subst (consAll bs .var)).touch M m n) :
    (Tms.touch M m n vs ∨ k.touch M m n) ∨ b.touch (padM (Pat.count ps) M) m (n + Pat.count ps) := by
  have hP := Pat.takeAll_sub
    (P := fun v => Value v ∧ (v.touch M m n → Tms.touch M m n vs ∨ k.touch M m n))
    (fun d a c fs h f hf => ⟨by cases h.1 with | con hfs => exact hfs f hf,
      fun hft => h.2 (by simp only [Tm.touch]; exact Tms.touch_iff.mpr ⟨f, hf, hft⟩)⟩)
    ps (vs ++ [k]) bs htake (by
      intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · exact ⟨hvs v hv, fun h => .inl (Tms.touch_iff.mpr ⟨v, hv, h⟩)⟩
      · simp at hv; subst hv; exact ⟨hk, .inr⟩)
  rcases touch_consAll (fun v hv => (hP v hv).1) ht with h1 | h1
  · obtain ⟨v, hv, hvt⟩ := Tms.touch_iff.mp h1
    exact .inl ((hP v hv).2 hvt)
  · rw [Pat.takeAll_length ps htake] at h1
    exact .inr h1

/-- A step touches no more. -/
theorem touch_mono {sg : Sig} (hb : Builtins sg) (hsig : SigOk sg) (hd : DefsOk sg) {t t' : Tm}
    (hs : Step sg t t') :
    ∀ {Γ : Ctx} {X : Ty} {ρ : Row} {M : MCtx}, LocalCtx sg Γ → PlainM M → HasType sg Γ t X ρ →
      ∀ (m : Bool) (n : Nat), t'.touch M m n → t.touch M m n := by
  induction hs with
  | @beta κ ps b vs hv hlen =>
      intro Γ X ρ M _ _ _ m n ht
      simp only [Tm.touch]
      rcases touch_consAll hv ht with h1 | h1
      · exact .inr h1
      · rw [hlen] at h1; exact .inl h1
  | @lbeta ps b vs hv hlen =>
      intro Γ X ρ M _ _ _ m n ht
      simp only [Tm.touch]
      rcases touch_consAll hv ht with h1 | h1
      · exact .inr h1
      · rw [hlen] at h1; exact .inl h1
  | budget _ => intro Γ X ρ M _ _ _ m n ht; simpa [Tm.touch, Tms.touch] using ht
  | budgetDrop _ => intro Γ X ρ M _ _ _ m n ht; simpa [Tm.touch, Tms.touch] using ht
  | arith _ => intro Γ X ρ M _ _ _ m n ht; simp [Tm.touch] at ht
  | decArith _ => intro Γ X ρ M _ _ _ m n ht; simp [Tm.touch] at ht
  | floatArith _ => intro Γ X ρ M _ _ _ m n ht; simp [Tm.touch] at ht
  | float32Arith _ => intro Γ X ρ M _ _ _ m n ht; simp [Tm.touch] at ht
  | arithFault _ => intro Γ X ρ M _ _ _ m n ht; simp [Tm.touch, Tms.touch] at ht
  | decFault _ => intro Γ X ρ M _ _ _ m n ht; simp [Tm.touch, Tms.touch] at ht
  | floatFault _ => intro Γ X ρ M _ _ _ m n ht; simp [Tm.touch, Tms.touch] at ht
  | float32Fault _ => intro Γ X ρ M _ _ _ m n ht; simp [Tm.touch, Tms.touch] at ht
  | toDecimal => intro Γ X ρ M _ _ _ m n ht; simp [Tm.touch] at ht
  | concat => intro Γ X ρ M _ _ _ m n ht; simp [Tm.touch] at ht
  | reborrow => intro Γ X ρ M _ _ _ m n ht; simpa [Tm.touch, Tms.touch] using ht
  | reborrowMut => intro Γ X ρ M _ _ _ m n ht; simpa [Tm.touch, Tms.touch] using ht
  | @vcall d ps T ρ0 b i o vs w hdef hrun hbv hw =>
      intro Γ X ρ M _ _ _ m n ht
      simp only [Tm.touch]
      refine .inr (Tms.touch_iff.mpr ⟨w, List.mem_of_getElem? hw, ?_⟩)
      cases o with
      | none => exact ht
      | some k => simpa only [Tm.pick, Tm.touch] using ht
  | more => intro Γ X ρ M _ _ _ m n ht; simpa [Tm.touch, Tms.touch] using ht
  | unbounded => intro Γ X ρ M _ _ _ m n ht; simpa [Tm.touch, Tms.touch] using ht
  | iteT => intro Γ X ρ M _ _ _ m n ht; simp only [Tm.touch]; exact .inr (.inl ht)
  | iteF => intro Γ X ρ M _ _ _ m n ht; simp only [Tm.touch]; exact .inr (.inr ht)
  | @exit A i v hi hv =>
      intro Γ X ρ M hΓ _ h m n ht
      obtain ⟨B, ρ0, ⟨ρi, ρb, -, -, -, hb', hpB, rfl⟩, -, -⟩ := h.head
      have hc := hv.closedTm (hΓ.cons A) hb' hpB
      rw [Tm.lower, hc.ren] at ht
      exact (hc.no_touch ht).elim
  | @get A i E hi hE =>
      intro Γ X ρ M hΓ _ h m n ht
      obtain ⟨B, ρ0, ⟨ρi, ρb, hti, -, hp, -, -, rfl⟩, -, -⟩ := h.head
      have hc := hi.closedTm hΓ hti hp
      simp only [Tm.touch] at ht ⊢
      rcases ht with h1 | h1
      · exact .inl h1
      · rcases (plug_touch E).mp h1 with h2 | h2
        · exact .inr ((plug_touch E).mpr (.inl h2))
        · rw [hc.ren] at h2; exact (hc.no_touch h2).elim
  | @set A i E v hi hE hv =>
      intro Γ X ρ M hΓ _ h m n ht
      obtain ⟨B, ρ0, ⟨ρi, ρb, hti, -, hp, hbd, -, rfl⟩, -, -⟩ := h.head
      obtain ⟨C, ρv, hvt, hpC⟩ := set_val hbd
      have hc := hv.closedTm (ctxOf_local E (hΓ.cons A)) hvt hpC
      simp only [Tm.touch] at ht ⊢
      rcases ht with h1 | h1
      · rw [Tm.lower, hc.ren] at h1; exact (hc.no_touch h1).elim
      · rcases (plug_touch E).mp h1 with h2 | h2
        · exact .inr ((plug_touch E).mpr (.inl h2))
        · simp [Tm.touch] at h2
  | @ref d ts rs A b hdef =>
      intro Γ X ρ M _ _ h m n ht
      obtain ⟨A', ρ0, ⟨B, b', hdef', hpt, rfl, rfl⟩, -, -⟩ := h.head
      rw [hdef] at hdef'; cases hdef'
      have := (hd _ _ _ hdef).inst hsig (instOf ts rs) (instOf_portable hpt)
      simp only [List.map_nil, Row.inst_nil] at this
      exact (this.closedTm.no_touch ht).elim
  | untag _ => intro Γ X ρ M _ _ _ m n ht; simpa only [Tm.touch] using ht
  | proj hvs hi =>
      intro Γ X ρ M _ _ _ m n ht
      simp only [Tm.touch]
      exact Tms.touch_iff.mpr ⟨_, List.mem_of_getElem? hi, ht⟩
  | @ret v r cls hv =>
      intro Γ X ρ M _ _ _ m n ht
      simp only [Tm.touch]
      rcases touch_consAll (vs := [v]) (by simpa using hv) ht with h1 | h1
      · simp only [Tms.touch, or_false] at h1; exact .inl h1
      · exact .inr (.inl h1)
  | noRet _ => intro Γ X ρ M _ _ _ m n ht; simp only [Tm.touch]; exact .inl ht
  | @capture E e vs ret cls ps R hE hv hno hin he =>
      intro Γ X ρ M hΓ _ h m n ht
      obtain ⟨T, ρ0, ⟨B, ρb, hbody, -, -, -⟩, -, -⟩ := h.head
      obtain ⟨ps', R', ρa, he', hps, hR, ha⟩ := perform_typed hbody
      simp only [Tm.touch] at ht
      rcases ht with h1 | h1 | h1
      · obtain ⟨w', hw', hwt⟩ := Tms.touch_iff.mp h1
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'
        obtain ⟨B', ρ', hB', hwty⟩ := ha.mem hw
        have hc := (hv w hw).closedTm (ctxOf_local E hΓ) hwty (hps B' hB')
        rw [Tm.lower, hc.ren] at hwt
        exact (hc.no_touch hwt).elim
      · have h2 := captured_touch h1
        rw [Tm.touch_handle] at h2 ⊢
        rcases h2 with h3 | h3
        · exact .inl ((plug_touch E).mpr (.inl h3))
        · exact .inr h3
      · exact Tm.touch_handle.mpr (.inr (.inr h1))
  | selSkip _ =>
      intro Γ X ρ M _ _ _ m n ht
      simp only [Tm.touch, Clauses.touch] at ht ⊢
      rcases ht with h1 | h1 | h1
      · exact .inl h1
      · exact .inr (.inl h1)
      · exact .inr (.inr (.inr h1))
  | @selArm e vs k ps b cs bs htake =>
      intro Γ X ρ M _ _ h m n ht
      obtain ⟨T, ρ0, ⟨tys, R, ρv, ρk, he, hps, hR, hvs, hv, hk, hkt, hcl, hans⟩, -, -⟩ := h.head
      simp only [Tm.touch, Clauses.touch, Clause.touch]
      rcases touch_arm hvs hk htake ht with (h1 | h1) | h1
      · exact .inl h1
      · exact .inr (.inl h1)
      · exact .inr (.inr (.inl h1))
  | @selGuard e vs k ps g b cs bs htake =>
      intro Γ X ρ M _ _ h m n ht
      obtain ⟨T, ρ0, ⟨tys, R, ρv, ρk, he, hps, hR, hvs, hv, hk, hkt, hcl, hans⟩, -, -⟩ := h.head
      simp only [Tm.touch, Clauses.touch, Clause.touch] at ht ⊢
      rcases ht with h0 | h0 | h0
      · rcases touch_arm hvs hk htake h0 with (h1 | h1) | h1
        · exact .inl h1
        · exact .inr (.inl h1)
        · exact .inr (.inr (.inl (.inl h1)))
      · rcases touch_arm hvs hk htake h0 with (h1 | h1) | h1
        · exact .inl h1
        · exact .inr (.inl h1)
        · exact .inr (.inr (.inl (.inr h1)))
      · rcases h0 with h1 | h1 | h1
        · exact .inl h1
        · exact .inr (.inl h1)
        · exact .inr (.inr (.inr h1))
  | selNone =>
      intro Γ X ρ M _ _ _ m n ht
      simp only [Tm.touch, Tms.touch, Clauses.touch, or_false] at ht ⊢
      rcases ht with h1 | h1
      · exact .inr h1
      · exact .inl h1
  | @field A i E j π d0 args0 c fs v hi hE hget hj =>
      intro Γ X ρ M hΓ _ h m n ht
      obtain ⟨B, ρ0, ⟨ρi, ρb, hti, -, hp, hbd, -, rfl⟩, -, -⟩ := h.head
      obtain ⟨C, ρv, hvv, hvt, hpC⟩ := field_val hi hti hp hget hj hbd
      have hc := hvv.closedTm hΓ hvt hpC
      simp only [Tm.touch] at ht ⊢
      rcases ht with h1 | h1
      · exact .inl h1
      · rcases (plug_touch E).mp h1 with h2 | h2
        · exact .inr ((plug_touch E).mpr (.inl h2))
        · rw [hc.ren] at h2; exact (hc.no_touch h2).elim
  | @write A i E π v i' hi hE hv hset =>
      intro Γ X ρ M hΓ _ h m n ht
      obtain ⟨B, ρ0, ⟨ρi, ρb, hti, -, hp, hbd, -, rfl⟩, -, -⟩ := h.head
      obtain ⟨C, ρv, hvt, hpC⟩ := write_val hΓ hp hbd hv
      have hc := hv.closedTm (ctxOf_local E (hΓ.cons A)) hvt hpC
      simp only [Tm.touch] at ht ⊢
      rcases ht with h1 | h1
      · rcases touch_setAt π hset h1 with h2 | h2
        · exact .inl h2
        · rw [Tm.lower, hc.ren] at h2; exact (hc.no_touch h2).elim
      · rcases (plug_touch E).mp h1 with h2 | h2
        · exact .inr ((plug_touch E).mpr (.inl h2))
        · simp [Tm.touch] at h2
  | runVal _ => intro Γ X ρ M _ _ _ m n ht; simpa only [Tm.touch] using ht
  | runOut _ => intro Γ X ρ M _ _ _ m n ht; simpa [Tm.touch, Tms.touch] using ht
  | runDrop _ => intro Γ X ρ M _ _ _ m n ht; simp [Tm.touch, Tms.touch] at ht
  | @frame F F' t t' hF hn hst ih =>
      intro Γ X ρ M hΓ hM h m n ht
      obtain ⟨H, ρh, hth, -⟩ := F.replace hst.not_value h
      have ih' := ih (hΓ.frame F) (hM.pad F.depth) hth
      rcases Frame.next_rel hn with rfl | ⟨d, k, T, ρ', rfl, rfl⟩
      · rcases (Frame.touch_plug _).mp ht with h1 | h1
        · exact (Frame.touch_plug _).mpr (.inl h1)
        · exact (Frame.touch_plug _).mpr (.inr (ih' _ _ h1))
      · simp only [Frame.plug, Tm.touch] at ht ⊢
        exact ih' m n ht


/-! ## Values for variables, in a running program -/

theorem Ty.mode_of_local {sg : Sig} {A : Ty} (h : Local sg A) : ∃ c, A.mode sg = some c := by
  simp only [Ty.mode, h, if_true]
  split <;> exact ⟨_, rfl⟩

theorem ofTy_portable {sg : Sig} {A : Ty} (h : Portable sg A) : Entry.ofTy sg A = Entry.plain := by
  simp [Entry.ofTy, Entry.plain, Ty.mode_portable h]

theorem Away.symm {sg : Sig} {Γ : Ctx} {M : MCtx} {a b : Tm} (h : Away sg Γ M a b) :
    Away sg Γ M b a := by
  rcases h with h | h | h
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr fun n => ⟨fun hb ha => (h n).2 ha hb, fun hb ha => (h n).1 ha hb⟩)

/-- Two values that do not conflict: what one may write, the other does
not touch. -/
theorem Away.raw {sg : Sig} {Γ : Ctx} {M : MCtx} {a b : Tm} (ha : Value a) (hb : Value b)
    (hM : MOk sg Γ M) (h : Away sg Γ M a b) : RawAway M a b := by
  rcases h with ⟨A, ρ, ht, hp⟩ | ⟨A, ρ, ht, hp⟩ | h
  · exact fun n => ⟨fun h1 => absurd h1 (ha.no_touch ht hp hM),
      fun h1 => absurd h1 (ha.no_touch ht hp hM)⟩
  · exact fun n => ⟨fun _ => hb.no_touch ht hp hM, fun _ => hb.no_touch ht hp hM⟩
  · exact h

theorem pairwise_get {α : Type} {R : α → α → Prop} (hsym : ∀ a b, R a b → R b a) {l : List α}
    (h : l.Pairwise R) {i j : Nat} {a b : α} (hne : i ≠ j) (hi : l[i]? = some a)
    (hj : l[j]? = some b) : R a b := by
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.mp hj
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact List.pairwise_iff_getElem.mp h i j hi' hj' hlt
  · exact hsym _ _ (List.pairwise_iff_getElem.mp h j i hj' hi' hlt)

/-- A call of a function on values: the body with the values for its
parameters passes the check, when the values do not conflict two by two
and none conflicts with the body. -/
theorem bc_call {sg : Sig} {Γ : Ctx} {M : MCtx} {ps : List Ty} {vs : List Tm} {ρ : Row} {b : Tm}
    (hM : PlainM M) (hty : HasTypes sg Γ vs ps ρ) (hv : ∀ v, v ∈ vs → Value v)
    (hb : Bc sg (ps ++ Γ) (ps.map (Entry.ofTy sg) ++ M) b) (hab : ∀ a, a ∈ vs → Bc sg Γ M a)
    (hpw : vs.Pairwise (Away sg Γ M))
    (hf : ∀ v, v ∈ vs → ∀ n,
      (v.touch M true n → ¬ b.touch (padM ps.length M) false (n + ps.length)) ∧
      (v.touch M false n → ¬ b.touch (padM ps.length M) true (n + ps.length))) :
    Bc sg Γ M (b.subst (consAll vs .var)) := by
  refine hb.subst_vals hty hv (by simp [hty.length]) hab ?_ ?_ ?_
  · intro i v e m n hvi hei ht
    simp only [List.getElem?_map, Option.map_eq_some_iff] at hei
    obtain ⟨A, hA, rfl⟩ := hei
    obtain ⟨ρ', hvt⟩ := hty.get hvi hA
    have hvv := hv v (List.mem_of_getElem? hvi)
    by_cases hp : Local sg A
    · show ∃ c, A.mode sg = some c ∧ (m = true → c = true)
      obtain ⟨c, hc⟩ := Ty.mode_of_local hp
      cases c with
      | true => exact ⟨true, hc, fun _ => rfl⟩
      | false =>
          obtain ⟨B, rfl⟩ := Ty.mode_false hc
          refine ⟨false, hc, fun hm => ?_⟩
          subst hm
          exact absurd ht (Value.brw_no_write hvv hvt)
    · exact absurd ht (Value.no_touch hvv hvt hp hM.mok)
  · intro i j vi vj hne hvi hvj
    exact (pairwise_get (fun _ _ h => h.symm) hpw hne hvi hvj).raw
      (hv vi (List.mem_of_getElem? hvi)) (hv vj (List.mem_of_getElem? hvj)) hM.mok
  · intro i v n hvi
    have key : ∀ m, b.touch (ps.map (Entry.ofTy sg) ++ M) m (n + vs.length) →
        b.touch (padM ps.length M) m (n + ps.length) := by
      intro m ht
      rcases Tm.touch_real ht with h1 | h1 | h1
      · have := hty.length; simp only [List.length_map] at h1; omega
      · exact (FpOut_ofTys h1).elim
      · simpa [hty.length] using h1
    have h0 := hf v (List.mem_of_getElem? hvi) n
    exact ⟨fun h1 h2 => h0.1 h1 (key _ h2), fun h1 h2 => h0.2 h1 (key _ h2)⟩

/-- Values for the variables of binders, where each value touches only
what its binder's entry reaches. -/
theorem Bc.subst_arm {sg : Sig} {Γ : Ctx} {M Ξ : MCtx} {Θ : List Ty} {bs : List Tm} {ρ : Row}
    {t : Tm} (h : Bc sg (Θ ++ Γ) (Ξ ++ M) t) (hty : HasTypes sg Γ bs Θ ρ)
    (hval : ∀ v, v ∈ bs → Value v) (hlen : Ξ.length = bs.length) (hbc : ∀ v, v ∈ bs → Bc sg Γ M v)
    (hfp : ∀ (i : Nat) (v : Tm) (m : Bool) (n : Nat), bs[i]? = some v → v.touch M m n →
      VarTouch (Ξ ++ M) i m (n + bs.length)) :
    Bc sg Γ M (t.subst (consAll bs .var)) := by
  refine h.subst (L := fun i _ n => i = n + bs.length)
    ⟨(SubstOk.var sg Γ).consAll hty hval, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i m n ht
    by_cases hi : i < bs.length
    · obtain ⟨v, hv⟩ : ∃ v, bs[i]? = some v := ⟨bs[i], by simp [hi]⟩
      rw [consAll_low bs _ i v hv] at ht
      exact .inr ⟨n + bs.length, hfp i v m n hv ht, rfl⟩
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + bs.length := ⟨i - bs.length, by omega⟩
      rw [consAll_high] at ht
      refine .inr ⟨n + bs.length, ?_, rfl⟩
      rw [← hlen]
      exact VarTouch_app_ge.mpr ⟨n, rfl, by simpa only [Tm.touch] using ht⟩
  · intro i c m n ht
    by_cases hi : i < bs.length
    · obtain ⟨v, hv⟩ : ∃ v, bs[i]? = some v := ⟨bs[i], by simp [hi]⟩
      rw [consAll_low bs _ i v hv] at ht
      have hvl := hval v (List.mem_of_getElem? hv)
      cases hvl <;> simp [Tm.placeRef] at ht
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + bs.length := ⟨i - bs.length, by omega⟩
      rw [consAll_high] at ht
      refine .inr ⟨n + bs.length, ?_, rfl⟩
      rw [← hlen]
      exact Ref_app_ge.mpr ⟨n, rfl, by simpa only [Tm.placeRef] using ht⟩
  · intro i j n hi hj _ _
    exact hi.trans hj.symm
  · intro i A hi hu
    by_cases hlt : i < bs.length
    · obtain ⟨v, hv⟩ : ∃ v, bs[i]? = some v := ⟨bs[i], by simp [hlt]⟩
      rw [consAll_low bs _ i v hv]
      exact hbc v (List.mem_of_getElem? hv)
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + bs.length := ⟨i - bs.length, by omega⟩
      rw [consAll_high]
      rw [List.getElem?_append_right (by rw [hty.length]; omega)] at hi
      exact .var (by simpa [hty.length] using hi) hu

/-- An arm's body with what its patterns took for its variables. -/
theorem bc_arm {sg : Sig} {Γ : Ctx} {M : MCtx} {vs : List Tm} {k : Tm} {pv : List Pat} {pk : Pat}
    {tys : List Ty} {R T : Ty} {ρ ρv ρk : Row} {Δ Δk : List Ty} {Mk : MCtx} {bs : List Tm} {b : Tm}
    (hM : PlainM M) (hps : ∀ p, p ∈ tys → Portable sg p) (hvs : ∀ v, v ∈ vs → Value v)
    (hty : HasTypes sg Γ vs tys ρv) (hk : Value k) (hkt : HasType sg Γ k (.lfn [R] T ρ) ρk)
    (hbv : ∀ v, v ∈ vs → Bc sg Γ M v) (hbk : Bc sg Γ M k) (hp : PatsOk sg pv tys Δ)
    (hkk : (pk = .bind ∧ Δk = [.lfn [R] T ρ] ∧ Mk = [⟨some true, k.touch M⟩]) ∨
      (pk = .wild ∧ Δk = [] ∧ Mk = []))
    (htake : Pat.takeAll (pv ++ [pk]) (vs ++ [k]) = some bs)
    (hb : Bc sg (Δ ++ Δk ++ Γ) (padM Δ.length (Mk ++ M)) b) :
    Bc sg Γ M (b.subst (consAll bs .var)) := by
  have hlen : pv.length = vs.length := by rw [hp.len, hty.length]
  obtain ⟨bsv, bsk, h1, h2, rfl⟩ := Pat.takeAll_append pv vs [pk] [k] bs hlen htake
  obtain ⟨hTv, hVv⟩ := PatsOk.take hp (hty.pure hvs) hvs h1
  have hP := Pat.takeAll_sub
    (P := fun v => Bc sg Γ M v ∧ ∀ (m : Bool) (n : Nat), ¬ v.touch M m n)
    (fun d a c fs h f hf => ⟨h.1.con_inv f hf,
      fun m n hft => h.2 m n (by simp only [Tm.touch]; exact Tms.touch_iff.mpr ⟨f, hf, hft⟩)⟩)
    pv vs bsv h1 (by
      intro v hv
      obtain ⟨B, ρ', hB, hvt⟩ := hty.mem hv
      exact ⟨hbv v hv, fun m n => Value.no_touch (hvs v hv) hvt (hps B hB) hM.mok⟩)
  have hlv : bsv.length = Δ.length := hTv.length
  rcases hkk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have hbk' : bsk = [k] := by simp [Pat.takeAll, Pat.take] at h2; exact h2.symm
    subst hbk'
    have hb2 : Bc sg ((Δ ++ [.lfn [R] T ρ]) ++ Γ)
        (padM Δ.length [⟨some true, k.touch M⟩] ++ M) b := by
      simpa [padM, List.append_assoc] using hb
    refine Bc.subst_arm hb2 (hTv.append (.cons (hk.pure hkt) .nil)) ?_ (by simp [padM, hlv]) ?_ ?_
    · intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · exact hVv v hv
      · simp at hv; subst hv; exact hk
    · intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · exact (hP v hv).1
      · simp at hv; subst hv; exact hbk
    · intro i v m n hvi ht
      by_cases hi : i < bsv.length
      · rw [List.getElem?_append_left hi] at hvi
        exact absurd ht ((hP v (List.mem_of_getElem? hvi)).2 m n)
      · rw [List.getElem?_append_right (by omega)] at hvi
        have hidx : i - bsv.length = 0 := by
          cases hx : i - bsv.length with
          | zero => rfl
          | succ x => rw [hx] at hvi; simp at hvi
        rw [hidx] at hvi
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hvi
        subst hvi
        have hi' : i = Δ.length := by omega
        subst hi'
        have hget : (padM Δ.length [(⟨some true, k.touch M⟩ : Entry)] ++ M)[Δ.length]? =
            some ⟨some true, k.touch M⟩ := by
          simp [padM]
        refine ⟨_, true, hget, rfl, fun _ => rfl, .inr ⟨_, n, hget, ht, ?_⟩⟩
        simp only [List.length_append, List.length_singleton]
        omega
  · have hbk' : bsk = [] := by simp [Pat.takeAll, Pat.take] at h2; exact h2
    subst hbk'
    have hb2 : Bc sg (Δ ++ Γ) (padM Δ.length [] ++ M) b := by
      simpa [padM] using hb
    have hTv' : HasTypes sg Γ (bsv ++ []) Δ [] := by simpa using hTv
    refine Bc.subst_arm hb2 hTv' (by simpa using hVv) (by simp [padM, hlv]) ?_ ?_
    · intro v hv
      exact (hP v (by simpa using hv)).1
    · intro i v m n hvi ht
      exact absurd ht ((hP v (by simpa using List.mem_of_getElem? hvi)).2 m n)

/-- The continuation of a `perform` passes the check. -/
theorem captured_bc {sg : Sig} {Γ : Ctx} {M : MCtx} {E : List Frame} {e : Eff} {vs : List Tm}
    {ret : Option Tm} {cls : List Clause} {ps : List Ty} {R : Ty} (hM : PlainM M)
    (he : sg.op e = some (ps, R)) (hR : Portable sg R)
    (hbc : Bc sg Γ M (.handle (plug E (.perform e vs)) ret cls)) :
    Bc sg Γ M (captured R E ret cls) := by
  have W := hbc.weaken [R] [Entry.plain] rfl
  have e0 : (fun x : Nat => x + [Entry.plain].length) = Nat.succ := rfl
  rw [e0, Tm.ren_handle, plug_ren] at W
  have hnv : ¬ Value ((Tm.perform e vs).ren (upsE E Nat.succ)) := by rw [Tm.ren]; intro h; cases h
  have hx : (ctxOf sg (Frame.handleF (renRet Nat.succ ret) (cls.map (·.ren Nat.succ)) ::
      renE Nat.succ E) (R :: Γ))[depth E]? = some R := by
    simp only [ctxOf, Frame.ctx]
    rw [ctxOf_renE]
    simpa using ctxOf_get (sg := sg) E (Γ := R :: Γ) (n := 0) rfl hR
  have hT : HoleTy sg (ctxOf sg (Frame.handleF (renRet Nat.succ ret) (cls.map (·.ren Nat.succ)) ::
      renE Nat.succ E) (R :: Γ)) ((Tm.perform e vs).ren (upsE E Nat.succ)) (.var (depth E)) := by
    intro X ρ' h
    rw [Tm.ren] at h
    obtain ⟨A, ρ0, ⟨ps', ρa, he', _, _, _, rfl⟩, -, hc'⟩ := h.head
    rw [he] at he'; cases he'
    exact ((HasType.var hx hR.usable).chainOf hc' (by intro h; cases h)).weaken (ListSet.nil_sub _)
  have key := (Bc.plug_replace (Frame.handleF (renRet Nat.succ ret) (cls.map (·.ren Nat.succ)) ::
    renE Nat.succ E) (Γ := R :: Γ) (M := Entry.plain :: M) hnv W (.var hx hR.usable) (by
      intro m n h
      simp only [Tm.touch] at h
      exact ((hM.cons.pad _).no_var h).elim) hT).1
  unfold captured
  refine .llam ?_
  simp only [List.map_cons, List.map_nil, ofTy_portable hR]
  exact key

/-! ## T4 -/

/-- Every declared generic function's body passes the check, at each of its
instances. -/
def DefsBc (sg : Sig) : Prop :=
  ∀ d A b (θ : Inst), sg.defs d = some (A, b) → (∀ i, Portable sg (θ.ty i)) →
    Bc sg [] [] (b.inst θ)

/-- T4: a step keeps the borrow check, among places. -/
theorem bc_preservation {sg : Sig} (hb : Builtins sg) (hsig : SigOk sg) (hd : DefsOk sg)
    (hdb : DefsBc sg) {t t' : Tm} (hs : Step sg t t') :
    ∀ {Γ : Ctx} {X : Ty} {ρ : Row} {M : MCtx}, LocalCtx sg Γ → PlainM M → HasType sg Γ t X ρ →
      Bc sg Γ M t → Bc sg Γ M t' := by
  induction hs with
  | @beta κ ps b vs hv hlen =>
      intro Γ X ρ M hΓ hM h hbc
      obtain ⟨A, ρ0, ⟨κ', qs, ρf, ρa, ρl, hf, ha, rfl⟩, -, -⟩ := h.head
      rcases hf with hf | hf
      case inr =>
        obtain ⟨A', ρ1, ⟨rfl, B, ρl', rfl, -⟩, _, hfs⟩ := hf.head
        exact hfs.fn_lfn.elim
      obtain ⟨A', ρ1, ⟨rfl, B, ρl', rfl, -⟩, _, hfs⟩ := hf.head
      obtain ⟨f1, -, -⟩ := hfs.fn
      have hty := ha.fitsStars f1
      cases hbc with
      | leaf hl => exact False.elim hl
      | app hfb hab hpw =>
          rw [List.pairwise_cons] at hpw
          cases hfb with
          | leaf hl => exact False.elim hl
          | lam hbb =>
              refine bc_call hM hty hv (Bc.unmask _ hbb) hab hpw.2 (fun v hv' n => ?_)
              have hraw := (hpw.1 v hv').raw .lam (hv v hv') hM.mok n
              simp only [Tm.touch] at hraw
              exact ⟨fun h1 h2 => hraw.2 h2 h1, fun h1 h2 => hraw.1 h2 h1⟩
  | @lbeta ps b vs hv hlen =>
      intro Γ X ρ M hΓ hM h hbc
      obtain ⟨A, ρ0, ⟨κ', qs, ρf, ρa, ρl, hf, ha, rfl⟩, -, -⟩ := h.head
      rcases hf with hf | hf
      case inl =>
        obtain ⟨A', ρ1, ⟨rfl, B, ρl', rfl, -⟩, _, hfs⟩ := hf.head
        exact hfs.lfn_fn.elim
      obtain ⟨A', ρ1, ⟨rfl, B, ρl', rfl, -⟩, _, hfs⟩ := hf.head
      obtain ⟨rfl, rfl, rfl⟩ := hfs.lfn
      cases hbc with
      | leaf hl => exact False.elim hl
      | app hfb hab hpw =>
          rw [List.pairwise_cons] at hpw
          cases hfb with
          | leaf hl => exact False.elim hl
          | llam hbb =>
              refine bc_call hM ha hv hbb hab hpw.2 (fun v hv' n => ?_)
              have hraw := (hpw.1 v hv').raw .llam (hv v hv') hM.mok n
              simp only [Tm.touch] at hraw
              exact ⟨fun h1 h2 => hraw.2 h2 h1, fun h1 h2 => hraw.1 h2 h1⟩
  | @budget T ρ0 w n f hv =>
      intro Γ X ρ M hΓ hM h hbc
      obtain ⟨ps, A, ρl, ρa, hty, ha, -, -, -⟩ := prim_call h
      simp only [Prim.ty, Ty.fn.injEq] at hty
      obtain ⟨-, rfl, rfl, rfl⟩ := hty
      cases ha with
      | cons _ ha =>
          cases ha with
          | cons hg ha =>
              cases hbc with
              | leaf hl => exact False.elim hl
              | app _ hab _ =>
                  exact .run (.app (Bc.mask_value hv hg Portable.fn (hab f (by simp)))
                    (fun a ha => by cases ha) (List.pairwise_singleton _ _))
  | @budgetDrop T ρ0 w n f hv =>
      intro Γ X ρ M hΓ hM h hbc
      obtain ⟨ps, A, ρl, ρa, hty, ha, -, -, -⟩ := prim_call h
      simp only [Prim.ty, Ty.fn.injEq] at hty
      obtain ⟨-, rfl, rfl, rfl⟩ := hty
      cases ha with
      | cons _ ha =>
          cases ha with
          | cons hg ha =>
              cases hbc with
              | leaf hl => exact False.elim hl
              | app _ hab _ =>
                  exact .run (.app (Bc.mask_value hv hg Portable.fn (hab f (by simp)))
                    (fun a ha => by cases ha) (List.pairwise_singleton _ _))
  | arith _ => intro Γ X ρ M _ _ _ _; exact .leaf trivial
  | decArith _ => intro Γ X ρ M _ _ _ _; exact .leaf trivial
  | floatArith _ => intro Γ X ρ M _ _ _ _; exact .leaf trivial
  | float32Arith _ => intro Γ X ρ M _ _ _ _; exact .leaf trivial
  | arithFault _ => intro Γ X ρ M _ _ _ _; exact .perform (fun a ha => by cases ha)
  | decFault _ => intro Γ X ρ M _ _ _ _; exact .perform (fun a ha => by cases ha)
  | floatFault _ => intro Γ X ρ M _ _ _ _; exact .perform (fun a ha => by cases ha)
  | float32Fault _ => intro Γ X ρ M _ _ _ _; exact .perform (fun a ha => by cases ha)
  | toDecimal => intro Γ X ρ M _ _ _ _; exact .leaf trivial
  | concat => intro Γ X ρ M _ _ _ _; exact .leaf trivial
  | reborrow => intro Γ X ρ M _ _ _ _; exact .leaf trivial
  | reborrowMut => intro Γ X ρ M _ _ _ _; exact .leaf trivial
  | @vcall d ps T ρ0 b i o vs w hdef hrun hbv hw =>
      intro Γ X ρ M _ _ _ hbc
      cases hbc with
      | leaf hl => exact False.elim hl
      | app _ hab _ =>
          have hwb := hab w (List.mem_of_getElem? hw)
          cases o with
          | none => exact hwb
          | some k => exact .proj hwb
  | @more T ρ0 T' ρ' b w m =>
      intro Γ X ρ M _ _ _ hbc
      cases hbc with
      | leaf hl => exact False.elim hl
      | app _ hab _ =>
          cases hab (.info T' ρ' b) (by simp) with
          | leaf hl => exact False.elim hl
          | info hbb => exact .run hbb
  | @unbounded T ρ0 T' ρ' b =>
      intro Γ X ρ M _ _ _ hbc
      cases hbc with
      | leaf hl => exact False.elim hl
      | app _ hab _ =>
          cases hab (.info T' ρ' b) (by simp) with
          | leaf hl => exact False.elim hl
          | info hbb => exact Bc.unmask [] hbb
  | iteT =>
      intro Γ X ρ M _ _ _ hbc
      cases hbc with | leaf hl => exact False.elim hl | ite _ ht _ => exact ht
  | iteF =>
      intro Γ X ρ M _ _ _ hbc
      cases hbc with | leaf hl => exact False.elim hl | ite _ _ hf => exact hf
  | @exit A i v hi hv =>
      intro Γ X ρ M hΓ hM h hbc
      obtain ⟨B, ρ0, ⟨ρi, ρb, -, -, -, hb', hpB, rfl⟩, -, -⟩ := h.head
      have hc := hv.closedTm (hΓ.cons A) hb' hpB
      cases hbc with
      | leaf hl => exact False.elim hl
      | scope _ hvb =>
          rw [Tm.lower, hc.ren]
          exact Bc.closed_value (hΓ.cons A) hv hb' hpB hvb
  | @get A i E hi hE =>
      intro Γ X ρ M hΓ hM h hbc
      obtain ⟨B, ρ0, ⟨ρi, ρb, hti, -, hp, -, -, rfl⟩, -, -⟩ := h.head
      have hc := hi.closedTm hΓ hti hp
      cases hbc with
      | leaf hl => exact False.elim hl
      | scope hib hbb =>
          refine .scope hib (Bc.plug_replace E (by intro h; cases h) hbb ?_ ?_
            (get_holeTy hi hti hp E)).1
          · rw [hc.ren]; exact Bc.closed_value hΓ hi hti hp hib
          · intro m n h'; rw [hc.ren] at h'; exact (hc.no_touch h').elim
  | @set A i E v hi hE hv =>
      intro Γ X ρ M hΓ hM h hbc
      obtain ⟨B, ρ0, ⟨ρi, ρb, hti, -, hp, hbd, -, rfl⟩, -, -⟩ := h.head
      obtain ⟨C, ρv, hvt, hpC⟩ := set_val hbd
      have hΓE := ctxOf_local E (hΓ.cons A)
      have hc := hv.closedTm hΓE hvt hpC
      cases hbc with
      | leaf hl => exact False.elim hl
      | scope hib hbb =>
          cases Bc.plug_inv E hbb with
          | leaf hl => exact False.elim hl
          | set hvb =>
              refine .scope ?_ (Bc.plug_replace E (by intro h; cases h) hbb (u := .unit) (.leaf trivial)
                (fun m n h' => by simp [Tm.touch] at h') set_holeTy).1
              rw [Tm.lower, hc.ren]
              exact Bc.closed_value hΓE hv hvt hpC hvb
  | @ref d ts rs A b hdef =>
      intro Γ X ρ M _ _ h _
      obtain ⟨A', ρ0, ⟨B, b', hdef', hpt, rfl, rfl⟩, -, -⟩ := h.head
      rw [hdef] at hdef'; cases hdef'
      have := (hd _ _ _ hdef).inst hsig (instOf ts rs) (instOf_portable hpt)
      simp only [List.map_nil, Row.inst_nil] at this
      exact Bc.of_closed this (hdb _ _ _ _ hdef (instOf_portable hpt))
  | untag _ =>
      intro Γ X ρ M _ _ _ hbc
      cases hbc with | leaf hl => exact False.elim hl | tag hb' => exact hb'
  | proj hvs hi =>
      intro Γ X ρ M _ _ _ hbc
      cases hbc with
      | leaf hl => exact False.elim hl
      | proj hcb => exact hcb.con_inv _ (List.mem_of_getElem? hi)
  | @ret v r cls hv =>
      intro Γ X ρ M hΓ hM h hbc
      cases hbc with
      | leaf hl => exact False.elim hl
      | handle hbb hbt hr hrow hcl hrb haw hcls =>
          have hraw := (haw r rfl).raw hv .llam hM.mok
          refine bc_call (ps := [_]) hM (.cons hbt .nil) (by simpa using hv) (hrb r rfl)
            (by simpa using hbb) (List.pairwise_singleton _ _) (fun v' hv' n => ?_)
          simp only [List.mem_singleton] at hv'
          subst hv'
          have := hraw n
          simpa only [Tm.touch] using this
  | noRet _ =>
      intro Γ X ρ M _ _ _ hbc
      cases hbc with | leaf hl => exact False.elim hl | handle hbb => exact hbb
  | @capture E e vs ret cls ps R hE hv hno hin he =>
      intro Γ X ρ M hΓ hM h hbc
      cases hbc with
      | leaf hl => exact False.elim hl
      | handle hbb hbt hr hrow hcl hrb haw hcls =>
          obtain ⟨ps', R', ρa, he', hps, hR, ha⟩ := perform_typed hbt
          rw [he] at he'; cases he'
          have hΓE := ctxOf_local E hΓ
          have hvc : ∀ w, w ∈ vs → w.Closed := by
            intro w hw
            obtain ⟨B', ρ', hB', hwt⟩ := ha.mem hw
            exact (hv w hw).closedTm hΓE hwt (hps B' hB')
          have hlow : vs.map (Tm.lower (depth E)) = vs := by
            conv => rhs; rw [← List.map_id vs]
            exact List.map_congr_left (fun w hw => (hvc w hw).ren _)
          have ha' := HasTypes.lower E ha hv hps
          rw [hlow] at ha' ⊢
          have hpa : ∀ a, a ∈ vs → Bc sg (ctxOf sg E Γ) (padM (depth E) M) a := by
            cases Bc.plug_inv E hbb with
            | leaf hl => exact False.elim hl
            | perform hpa => exact hpa
          refine .select he hps hR hv ha' .llam (captured_hasType hbt hr hrow hcl he) hcl ?_
            (captured_bc hM he hR (.handle hbb hbt hr hrow hcl hrb haw hcls)) ?_
          · intro w hw
            obtain ⟨B', ρ', hB', hwt⟩ := ha.mem hw
            exact Bc.closed_value hΓE (hv w hw) hwt (hps B' hB') (hpa w hw)
          · intro c hc
            refine (hcls c hc).anti ?_
            intro m n h1
            have h2 := captured_touch h1
            rw [Tm.touch_handle] at h2 ⊢
            rcases h2 with h3 | h3
            · exact .inl ((plug_touch E).mpr (.inl h3))
            · exact .inr h3
  | selSkip _ =>
      intro Γ X ρ M _ _ _ hbc
      cases hbc with
      | leaf hl => exact False.elim hl
      | select he hps hR hvs hty hk hkt hcl hbv hbk hcls =>
          exact .select he hps hR hvs hty hk hkt (fun c hc => hcl c (List.mem_cons_of_mem _ hc))
            hbv hbk (fun c hc => hcls c (List.mem_cons_of_mem _ hc))
  | @selArm e vs k ps b cs bs htake =>
      intro Γ X ρ M hΓ hM _ hbc
      cases hbc with
      | leaf hl => exact False.elim hl
      | select he hps hR hvs hty hk hkt hcl hbv hbk hcls =>
          cases hcls _ List.mem_cons_self with
          | mk he2 hp hkk hb' hg' =>
              rw [he] at he2; cases he2
              exact bc_arm hM hps hvs hty hk hkt hbv hbk hp hkk htake hb'
  | @selGuard e vs k ps g b cs bs htake =>
      intro Γ X ρ M hΓ hM _ hbc
      cases hbc with
      | leaf hl => exact False.elim hl
      | select he hps hR hvs hty hk hkt hcl hbv hbk hcls =>
          cases hcls _ List.mem_cons_self with
          | mk he2 hp hkk hb' hg' =>
              rw [he] at he2; cases he2
              exact .ite (bc_arm hM hps hvs hty hk hkt hbv hbk hp hkk htake (hg' g rfl))
                (bc_arm hM hps hvs hty hk hkt hbv hbk hp hkk htake hb')
                (.select he hps hR hvs hty hk hkt (fun c hc => hcl c (List.mem_cons_of_mem _ hc))
                  hbv hbk (fun c hc => hcls c (List.mem_cons_of_mem _ hc)))
  | @selNone e vs k =>
      intro Γ X ρ M hΓ hM _ hbc
      cases hbc with
      | leaf hl => exact False.elim hl
      | select he hps hR hvs hty hk hkt hcl hbv hbk hcls =>
          have nt : ∀ (m : Bool) (n : Nat), ¬ (Tm.perform e vs).touch M m n := by
            intro m n h1
            simp only [Tm.touch] at h1
            obtain ⟨v, hv, hvt⟩ := Tms.touch_iff.mp h1
            obtain ⟨B, ρ', hB, hvty⟩ := hty.mem hv
            exact Value.no_touch (hvs v hv) hvty (hps B hB) hM.mok hvt
          refine .app hbk (fun a ha => ?_) (List.pairwise_cons.mpr ⟨fun a ha => ?_,
            List.pairwise_singleton _ _⟩)
          · simp only [List.mem_singleton] at ha
            subst ha
            exact .perform hbv
          · simp only [List.mem_singleton] at ha
            subst ha
            exact .inr (.inr fun n => ⟨fun _ => nt _ _, fun _ => nt _ _⟩)
  | @field A i E j π d0 args0 c fs v hi hE hget hj =>
      intro Γ X ρ M hΓ hM h hbc
      obtain ⟨B, ρ0, ⟨ρi, ρb, hti, -, hp, hbd, -, rfl⟩, -, -⟩ := h.head
      obtain ⟨C, ρv, hvv, hvt, hpC⟩ := field_val hi hti hp hget hj hbd
      have hc := hvv.closedTm hΓ hvt hpC
      cases hbc with
      | leaf hl => exact False.elim hl
      | scope hib hbb =>
          have hvB := (hib.getAt π hget).con_inv v (List.mem_of_getElem? hj)
          refine .scope hib (Bc.plug_replace E (by intro h; cases h) hbb ?_ ?_
            (field_holeTy hi hti hp hget hj E)).1
          · rw [hc.ren]; exact Bc.closed_value hΓ hvv hvt hpC hvB
          · intro m n h'; rw [hc.ren] at h'; exact (hc.no_touch h').elim
  | @write A i E π v i' hi hE hv hset =>
      intro Γ X ρ M hΓ hM h hbc
      obtain ⟨B, ρ0, ⟨ρi, ρb, hti, -, hp, hbd, -, rfl⟩, -, -⟩ := h.head
      obtain ⟨C, ρv, hvt, hpC⟩ := write_val hΓ hp hbd hv
      have hΓE := ctxOf_local E (hΓ.cons A)
      have hc := hv.closedTm hΓE hvt hpC
      rw [Tm.lower, hc.ren] at hset
      cases hbc with
      | leaf hl => exact False.elim hl
      | scope hib hbb =>
          cases Bc.plug_inv E hbb with
          | leaf hl => exact False.elim hl
          | write _ hvb =>
              exact .scope (Bc.setAt π hib (Bc.closed_value hΓE hv hvt hpC hvb) hset)
                (Bc.plug_replace E (by intro h; cases h) hbb (u := .unit) (.leaf trivial)
                  (fun m n h' => by simp [Tm.touch] at h') write_holeTy).1
  | runVal _ =>
      intro Γ X ρ M _ _ _ hbc
      cases hbc with | leaf hl => exact False.elim hl | run hbb => exact Bc.unmask [] hbb
  | runOut _ =>
      intro Γ X ρ M _ _ _ hbc
      cases hbc with
      | leaf hl => exact False.elim hl
      | run hbb =>
          refine .perform (fun a ha => ?_)
          simp only [List.mem_singleton] at ha
          subst ha
          exact .info hbb
  | runDrop _ =>
      intro Γ X ρ M _ _ _ hbc
      exact .perform (fun a ha => by cases ha)
  | @frame F F' t t' hF hn hst ih =>
      intro Γ X ρ M hΓ hM h hbc
      obtain ⟨H, ρh, hth, -⟩ := F.replace hst.not_value h
      have hΓ' := hΓ.frame F
      have hM' := hM.pad F.depth
      exact F.bc F' (Frame.next_rel hn) hbc (ih hΓ' hM' hth (F.bc_inv hbc))
        (touch_mono hb hsig hd hst hΓ' hM' hth)
        (fun X ρ h' => preservation hb hsig hd hst h')

/-- T4 for a run: a program that passes the borrow check passes it after
any number of steps. -/
theorem bc_steps {sg : Sig} (hb : Builtins sg) (hsig : SigOk sg) (hd : DefsOk sg)
    (hdb : DefsBc sg) {t t' : Tm} (hs : Steps sg t t') :
    ∀ {Γ : Ctx} {X : Ty} {ρ : Row} {M : MCtx}, LocalCtx sg Γ → PlainM M → HasType sg Γ t X ρ →
      Bc sg Γ M t → Bc sg Γ M t' := by
  induction hs with
  | refl => intro Γ X ρ M _ _ _ h; exact h
  | step s _ ih =>
      intro Γ X ρ M hΓ hM h hbc
      exact ih hΓ hM (preservation hb hsig hd s h) (bc_preservation hb hsig hd hdb s hΓ hM h hbc)


/-! ## What T4 says of a call -/

theorem RawAway.symm {M : MCtx} {a b : Tm} (h : RawAway M a b) : RawAway M b a :=
  fun n => ⟨fun hb ha => (h n).2 ha hb, fun hb ha => (h n).1 ha hb⟩

/-- At a call of values that a program reaches, what the function or an
argument may write, no other of them touches. The places are counted from
the call, inside the `scope`s around it. -/
theorem call_apart {sg : Sig} (hb : Builtins sg) (hsig : SigOk sg) (hd : DefsOk sg)
    (hdb : DefsBc sg) {t : Tm} {X : Ty} {ρ : Row} {E : List Frame} {f : Tm} {args : List Tm}
    (ht : HasType sg [] t X ρ) (hbc : Bc sg [] [] t) (hs : Steps sg t (plug E (.app f args)))
    (hf : Value f) (hargs : ∀ a, a ∈ args → Value a) :
    (f :: args).Pairwise (RawAway (padM (depth E) [])) := by
  have h1 := bc_steps hb hsig hd hdb hs (LocalCtx.nil sg) PlainM.nil ht hbc
  have hval : ∀ a, a ∈ f :: args → Value a := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hf
    · exact hargs a ha
  cases Bc.plug_inv E h1 with
  | leaf hl => exact False.elim hl
  | app _ _ hpw =>
      exact List.Pairwise.imp_of_mem
        (fun ha hb' hab => hab.raw (hval _ ha) (hval _ hb') (PlainM.nil.pad _).mok) hpw

/-- Two `&mut` arguments of a call that a program reaches borrow distinct
places. -/
theorem mut_args_distinct {sg : Sig} (hb : Builtins sg) (hsig : SigOk sg) (hd : DefsOk sg)
    (hdb : DefsBc sg) {t : Tm} {X : Ty} {ρ : Row} {E : List Frame} {f : Tm} {args : List Tm}
    (ht : HasType sg [] t X ρ) (hbc : Bc sg [] [] t) (hs : Steps sg t (plug E (.app f args)))
    (hf : Value f) (hargs : ∀ a, a ∈ args → Value a) {i j p q : Nat} {π π' : List Nat}
    (hne : i ≠ j) (hi : args[i]? = some (.mbrw p π)) (hj : args[j]? = some (.mbrw q π')) :
    p ≠ q := by
  have hpw := call_apart hb hsig hd hdb ht hbc hs hf hargs
  rw [List.pairwise_cons] at hpw
  have hr := pairwise_get (fun _ _ h => RawAway.symm h) hpw.2 hne hi hj
  rintro rfl
  exact (hr p).1 (by simp [Tm.touch, Ref]) (by simp [Tm.touch, Ref])

/-- A `&mut` argument and a `&` argument of a call that a program reaches
borrow distinct places. -/
theorem mut_shared_distinct {sg : Sig} (hb : Builtins sg) (hsig : SigOk sg) (hd : DefsOk sg)
    (hdb : DefsBc sg) {t : Tm} {X : Ty} {ρ : Row} {E : List Frame} {f : Tm} {args : List Tm}
    (ht : HasType sg [] t X ρ) (hbc : Bc sg [] [] t) (hs : Steps sg t (plug E (.app f args)))
    (hf : Value f) (hargs : ∀ a, a ∈ args → Value a) {i j p q : Nat} {π π' : List Nat}
    (hi : args[i]? = some (.mbrw p π)) (hj : args[j]? = some (.brw q π')) : p ≠ q := by
  have hne : i ≠ j := by
    rintro rfl
    rw [hi] at hj
    cases hj
  have hpw := call_apart hb hsig hd hdb ht hbc hs hf hargs
  rw [List.pairwise_cons] at hpw
  have hr := pairwise_get (fun _ _ h => RawAway.symm h) hpw.2 hne hi hj
  rintro rfl
  exact (hr p).1 (by simp [Tm.touch, Ref]) (by simp [Tm.touch, Ref])


/-! ## What the check tells apart -/

/-- A `&mut` borrow is of no type that names no place. -/
theorem mbrw_not_exempt {sg : Sig} {Γ : Ctx} {p : Nat} {π : List Nat} :
    ¬ Exempt sg Γ (.mbrw p π) := by
  rintro ⟨A, ρ, h, hp⟩
  obtain ⟨A0, ρ0, ⟨B1, B1', rfl, -, -, -⟩, -, hc⟩ := h.head
  exact hc.portable hp .mbrw

/-- Two `&mut` borrows of one place in one call do not pass the check. -/
theorem two_mut_rejected {sg : Sig} {Γ : Ctx} {M : MCtx} {f : Tm} {p : Nat} {π π' : List Nat} :
    ¬ Bc sg Γ M (.app f [.mbrw p π, .mbrw p π']) := by
  intro h
  cases h with
  | leaf hl => exact False.elim hl
  | app _ _ hpw =>
      rw [List.pairwise_cons, List.pairwise_cons] at hpw
      rcases hpw.2.1 _ (List.mem_singleton_self _) with h1 | h1 | h1
      · exact mbrw_not_exempt h1
      · exact mbrw_not_exempt h1
      · exact (h1 p).1 (by simp [Tm.touch, Ref]) (by simp [Tm.touch, Ref])

/-- `&mut` borrows of two places in one call pass it. -/
theorem two_mut_accepted {sg : Sig} {Γ : Ctx} {o : Prim} {T : Ty} {ρ : Row} {π π' : List Nat} :
    Bc sg Γ [Entry.plain, Entry.plain] (.app (.prim o T ρ) [.mbrw 0 π, .mbrw 1 π']) := by
  refine .app (.leaf trivial) (fun a ha => ?_) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact .leaf trivial
  · refine List.pairwise_cons.mpr ⟨fun x hx => .inr (.inr fun n => ⟨fun h => ?_, fun h => ?_⟩),
      List.pairwise_cons.mpr ⟨fun x hx => ?_, List.pairwise_singleton _ _⟩⟩
    · simp [Tm.touch] at h
    · simp [Tm.touch] at h
    · simp only [List.mem_singleton] at hx
      subst hx
      exact .inr (.inr fun n => by simp [Tm.touch, Ref, Entry.plain] <;> omega)

end Proto.Nib
