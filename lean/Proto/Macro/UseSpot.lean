import Proto.Nib.Lin
import Proto.Macro.Spot

namespace Proto.Nib

/-- Every variable's possible use counts stay inside their original bounds. -/
structure UseBounds (old new : Tm) : Prop where
  upper : ∀ a, new.occ a ≤ old.occ a
  lower : ∀ a, old.occLo a ≤ new.occLo a

theorem UseBounds.useOk (h : UseBounds t u) (ok : UseOk os Γ C j t) :
    UseOk os Γ C j u := by
  have hi := h.upper (.var j)
  have lo := h.lower (.var j)
  have le := u.occLo_le_occ (.var j)
  unfold UseOk at *
  split at ok
  · omega
  · omega
  · intro A ha
    obtain ⟨aff, lin⟩ := ok A ha
    exact ⟨fun hk => by have := aff hk; omega, fun hk => by have := lin hk; omega⟩

theorem UseBounds.noOwned (h : UseBounds t u) (ht : NoOwnedUnder os Γ C n t) :
    NoOwnedUnder os Γ C n u :=
  fun a ha => Nat.eq_zero_of_le_zero (Nat.le_trans (h.upper _) (Nat.le_of_eq (ht a ha)))

theorem UseBounds.noLin (h : UseBounds t u) (ht : NoLinUnder os Γ C n t) :
    NoLinUnder os Γ C n u :=
  fun a ha => Nat.eq_zero_of_le_zero (Nat.le_trans (h.upper _) (Nat.le_of_eq (ht a ha)))

/-- Frames whose use-check side conditions depend on the hole only through its
use counts. Contexts and flags at the hole include all intervening binders.
The body of a `var` is one when the `var` holds a duplicable value: the body
of any other `var` must perform nothing that resumes `ω`, which the hole's use
counts do not tell. -/
inductive UseSpot (os : OwnSig) : Ctx → Flags → Ctx → Flags → (Tm → Tm) → Prop where
  | here : UseSpot os Γ C Γ C id
  | lam : UseSpot os (ps ++ Γ) (Flags.byType ps ++ C) Δ D f →
      UseSpot os Γ C Δ D (fun x => .lam κ ps (f x))
  | llam : UseSpot os (ps ++ Γ) (Flags.byType ps ++ C) Δ D f →
      UseSpot os Γ C Δ D (fun x => .llam ps (f x))
  | yes : UseSpot os Γ C Δ D f → UseSpot os Γ C Δ D (fun x => .ite c (f x) no)
  | no : UseSpot os Γ C Δ D f → UseSpot os Γ C Δ D (fun x => .ite c yes (f x))
  | scopeBody : (A.kind os).dup → UseSpot os (.place A :: Γ) (none :: C) Δ D f →
      UseSpot os Γ C Δ D (fun x => .scope A init (f x))
  | tag : UseSpot os Γ C Δ D f → UseSpot os Γ C Δ D (fun x => .tag a (f x))
  | setValue : UseSpot os Γ C Δ D f → UseSpot os Γ C Δ D (fun x => .set (.var i) (f x))

theorem UseSpot.bounds (s : UseSpot os Γ C Δ D f) (h : UseBounds t u) :
    UseBounds (f t) (f u) := by
  induction s with
  | here => exact h
  | lam _ ih | llam _ ih =>
    exact ⟨fun a => ih.upper _, fun a => ih.lower _⟩
  | yes _ ih | no _ ih | scopeBody _ _ ih | setValue _ ih =>
    constructor <;> intro a <;> simp only [Tm.occ, Tm.occLo] <;>
      first | exact Nat.add_le_add_left (ih.upper _) _
            | exact Nat.add_le_add_left (ih.lower _) _
            | have := ih.upper a; have := ih.lower a; omega
  | tag _ ih => exact ⟨ih.upper, ih.lower⟩

theorem UseSpot.replace (s : UseSpot os Γ C Δ D f) (old : Lin os sg Γ C (f t))
    (new : Lin os sg Δ D u) (h : UseBounds t u) : Lin os sg Γ C (f u) := by
  induction s with
  | here => exact new
  | lam s ih =>
    cases old
    case _ hb hu hc hcl =>
      refine .lam (ih hb new) (fun j hj => (s.bounds h).useOk (hu j hj)) (fun hk a ha => ?_)
        (fun e hk a ha => ?_)
      · exact Nat.eq_zero_of_le_zero (Nat.le_trans ((s.bounds h).upper _) (Nat.le_of_eq (hc hk a ha)))
      · exact Nat.eq_zero_of_le_zero (Nat.le_trans ((s.bounds h).upper _) (Nat.le_of_eq (hcl e hk a ha)))
  | llam s ih =>
    cases old
    case _ hb hu hc =>
      constructor
      · exact ih hb new
      · exact fun j hj => (s.bounds h).useOk (hu j hj)
      · exact fun a ha => Nat.eq_zero_of_le_zero (Nat.le_trans ((s.bounds h).upper _) (Nat.le_of_eq (hc a ha)))
  | yes s ih =>
    cases old with
    | ite hc ht hf hq hs =>
      exact .ite hc (ih ht new) hf
        (hq.imp_right fun ⟨x,y⟩ => ⟨(s.bounds h).noOwned x,y⟩)
        (fun k => (hs k).imp_right fun ⟨x,y⟩ => ⟨(s.bounds h).noLin x,y⟩)
  | no s ih =>
    cases old with
    | ite hc ht hf hq hs =>
      exact .ite hc ht (ih hf new)
        (hq.imp_right fun ⟨x,y⟩ => ⟨x,(s.bounds h).noOwned y⟩)
        (fun k => (hs k).imp_right fun ⟨x,y⟩ => ⟨x,(s.bounds h).noLin y⟩)
  | scopeBody dup s ih =>
    cases old with
    | scope hi hd _ hb hq hs =>
      exact .scope hi hd (.inl dup) (ih hb new) (hq.imp_right fun q => q.imp_right (s.bounds h).noOwned)
        (fun k => (hs k).imp_right fun q => q.imp_right (s.bounds h).noLin)
  | tag s ih => cases old with | tag ht => exact .tag (ih ht new)
  | setValue s ih => cases old with | set hp ht hk => exact .set hp (ih ht new) hk

/-- Replace the `struct` a field moves out of. Under strict checking the rule
names the `struct`'s type, so the replacement keeps it. -/
theorem Lin.replaceProj (old : Lin os sg Γ C (.proj i t)) (new : Lin os sg Γ C u)
    (retype : ∀ {A ρ}, HasType sg Γ t A ρ → ∃ τ, HasType sg Γ u A τ) :
    Lin os sg Γ C (.proj i u) := by
  cases old with
  | proj _ hp =>
    refine .proj new (fun k => ?_)
    obtain ⟨d, args, F, ρ, ht, hd, hk, hf⟩ := hp k
    obtain ⟨τ, hu⟩ := retype ht
    exact ⟨d, args, F, τ, hu, hd, hk, hf⟩

/-- The typing and use derivations can have different environments at the
hole (a first-class lambda masks outer places for typing). They must select
the same syntactic position. -/
theorem UseSpot.replaceChecked (oldTy : HasType sg Γ (f t) A ρ)
    (typedPos : Spot oldTy t Θ B σ f) (usedPos : UseSpot os Γ C Δ D f)
    (oldUse : Lin os sg Γ C (f t)) (newTy : HasType sg Θ u B τ)
    (row : Row.Sub τ σ) (newUse : Lin os sg Δ D u) (bounds : UseBounds t u) :
    HasType sg Γ (f u) A ρ ∧ Lin os sg Γ C (f u) :=
  ⟨typedPos.replace newTy row, usedPos.replace oldUse newUse bounds⟩

/-- The facts about an argument inspected by left-to-right evaluation. -/
structure PartUse (os : OwnSig) (sg : Sig) (Γ : Ctx) (C : Flags) (t u : Tm) : Prop where
  bounds : UseBounds t u
  value : Value t → Value u ∨ (Quiet os sg Γ u ∧ (os.strict = true → Firm os sg Γ u))
  quiet : Quiet os sg Γ t → Quiet os sg Γ u
  held : Held os sg Γ C t → Held os sg Γ C u
  firm : os.strict = true → Firm os sg Γ t → Firm os sg Γ u
  heldL : os.strict = true → HeldL os sg Γ C t → HeldL os sg Γ C u

/-- Reconstruct the auxiliary typing witnesses used by a sequence frame.
Each original witness can use a smaller row after replacement. A replacement
lambda or variable must also satisfy the corresponding capture condition. -/
theorem PartUse.ofTyping (bounds : UseBounds t u) (value : Value t → Value u ∨ (Quiet os sg Γ u ∧ (os.strict = true → Firm os sg Γ u)))
    (retype : ∀ {A ρ}, HasType sg Γ t A ρ → ∃ τ, HasType sg Γ u A τ ∧ Row.Sub τ ρ)
    (capture : Held os sg Γ C t →
      (∀ κ ps b, u = .lam κ ps b ∨ u = .llam ps b → NoOwned os Γ C u) ∧ (∀ i, u = .var i → ¬ Owned os Γ C (.var i)))
    (linear : os.strict = true → HeldL os sg Γ C t →
      (∀ κ ps b, u = .lam κ ps b ∨ u = .llam ps b → NoLin os Γ C u) ∧ (∀ i, u = .var i → ¬ LinOwned os Γ C (.var i))) :
    PartUse os sg Γ C t u := by
  refine ⟨bounds, value, ?_, ?_, ?_, ?_⟩
  · rintro ⟨A, ρ, ht, quiet⟩
    obtain ⟨τ, hu, sub⟩ := retype ht
    exact ⟨A, τ, hu, fun q => quiet (Row.quants_mono sub q)⟩
  · intro held
    obtain ⟨A, _, ht, dup, bor⟩ := held.1
    obtain ⟨τ, hu, _⟩ := retype ht
    exact ⟨⟨A, τ, hu, dup, bor⟩, capture held⟩
  · rintro _ ⟨A, ρ, ht, firm⟩
    obtain ⟨τ, hu, sub⟩ := retype ht
    exact ⟨A, τ, hu, fun q hq => firm q (Row.quants_mono sub hq)⟩
  · intro strict held
    obtain ⟨A, _, ht, kind⟩ := held.1
    obtain ⟨τ, hu, _⟩ := retype ht
    exact ⟨⟨A, τ, hu, kind⟩, fun _ => (linear strict held).1, (linear strict held).2⟩

private theorem PartUse.refl (t : Tm) : PartUse os sg Γ C t t :=
  ⟨⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩, Or.inl, id, id, fun _ => id, fun _ => id⟩

private theorem partAt (h : PartUse os sg Γ C t u) (pre post : List Tm) {i : Nat}
    (atNew : (pre ++ u :: post)[i]? = some y) :
    ∃ x, (pre ++ t :: post)[i]? = some x ∧ PartUse os sg Γ C x y := by
  induction pre generalizing i with
  | nil =>
    cases i with
    | zero => simp at atNew; subst y; exact ⟨t, rfl, h⟩
    | succ j => exact ⟨y, atNew, .refl _⟩
  | cons a pre ih =>
    cases i with
    | zero => simp at atNew; subst y; exact ⟨a, rfl, .refl _⟩
    | succ j => exact ih atNew

theorem PartUse.spread (h : PartUse os sg Γ C t u)
    (old : Spread os sg Γ C (pre ++ t :: post)) : Spread os sg Γ C (pre ++ u :: post) := by
  intro i y hy
  obtain ⟨x, hx, step⟩ := partAt h pre post hy
  rcases old i x hx with hv | hq | ⟨left, right⟩
  · exact (step.value hv).imp_right (fun q => Or.inl q.1)
  · exact Or.inr (.inl (step.quiet hq))
  · right; right
    constructor
    · intro j z hj hz
      obtain ⟨w, hw, p⟩ := partAt h pre post hz
      exact p.held (left j w hj hw)
    · intro j z hj hz
      obtain ⟨w, hw, p⟩ := partAt h pre post hz
      exact p.bounds.noOwned (right j w hj hw)

theorem PartUse.spreadL (h : PartUse os sg Γ C t u) (strict : os.strict = true)
    (old : SpreadL os sg Γ C (pre ++ t :: post)) : SpreadL os sg Γ C (pre ++ u :: post) := by
  intro i y hy
  obtain ⟨x, hx, step⟩ := partAt h pre post hy
  rcases old i x hx with hv | hf | ⟨left, right⟩
  · exact (step.value hv).imp_right (fun q => Or.inl (q.2 strict))
  · exact Or.inr (.inl (step.firm strict hf))
  · right; right
    constructor
    · intro j z hj hz
      obtain ⟨w, hw, p⟩ := partAt h pre post hz
      exact p.heldL strict (left j w hj hw)
    · intro j z hj hz
      obtain ⟨w, hw, p⟩ := partAt h pre post hz
      exact p.bounds.noLin (right j w hj hw)

private theorem replaceArg (old : Lins os sg Γ C (pre ++ t :: post)) (new : Lin os sg Γ C u) :
    Lins os sg Γ C (pre ++ u :: post) := by
  induction pre with
  | nil => cases old with | cons _ rest => exact .cons new rest
  | cons a pre ih => cases old with | cons first rest => exact .cons first (ih rest)

theorem PartUse.perform (h : PartUse os sg Γ C t u)
    (old : Lin os sg Γ C (.perform e (pre ++ t :: post))) (new : Lin os sg Γ C u) :
    Lin os sg Γ C (.perform e (pre ++ u :: post)) := by
  cases old with
  | perform args sp sl =>
    exact .perform (replaceArg args new) (h.spread sp) (fun k => h.spreadL k (sl k))

theorem PartUse.con (h : PartUse os sg Γ C t u)
    (old : Lin os sg Γ C (.con d ts c (pre ++ t :: post))) (new : Lin os sg Γ C u)
    (sealed : os.token d → Value u) :
    Lin os sg Γ C (.con d ts c (pre ++ u :: post)) := by
  cases old with
  | con args sp sl vals =>
    refine .con (replaceArg args new) (h.spread sp) (fun k => h.spreadL k (sl k)) (fun k f hf => ?_)
    rcases List.mem_append.mp hf with hf | hf
    · exact vals k f (List.mem_append_left _ hf)
    · rcases List.mem_cons.mp hf with rfl | hf
      · exact sealed k
      · exact vals k f (List.mem_append_right _ (List.mem_cons_of_mem _ hf))

theorem PartUse.appArg (h : PartUse os sg Γ C t u)
    (old : Lin os sg Γ C (.app f (pre ++ t :: post))) (new : Lin os sg Γ C u) :
    Lin os sg Γ C (.app f (pre ++ u :: post)) := by
  cases old with
  | app hf args sp sl =>
    exact .app hf (replaceArg args new) (h.spread (pre := _ :: pre) sp)
      (fun k => h.spreadL (pre := _ :: pre) k (sl k))
  | block hb hu args sp sl =>
    exact .block hb hu (replaceArg args new) (h.spread (pre := _ :: pre) sp)
      (fun k => h.spreadL (pre := _ :: pre) k (sl k))
  | lblock hb hu args sp sl =>
    exact .lblock hb hu (replaceArg args new) (h.spread (pre := _ :: pre) sp)
      (fun k => h.spreadL (pre := _ :: pre) k (sl k))
  | resume hb hu args sp sl =>
    exact .resume hb hu (replaceArg args new) (h.spread (pre := _ :: pre) sp)
      (fun k => h.spreadL (pre := _ :: pre) k (sl k))

theorem PartUse.condition (h : PartUse os sg Γ C t u)
    (old : Lin os sg Γ C (.ite t yes no)) (new : Lin os sg Γ C u) :
    Lin os sg Γ C (.ite u yes no) := by
  cases old with
  | ite _ ht hf hq hs =>
    exact .ite new ht hf (hq.imp_left h.quiet) (fun k => (hs k).imp_left (h.firm k))

theorem PartUse.scopeInit (h : PartUse os sg Γ C t u)
    (old : Lin os sg Γ C (.scope A t b)) (new : Lin os sg Γ C u) :
    Lin os sg Γ C (.scope A u b) := by
  cases old with
  | scope _ dup quiet body hq hs =>
    refine .scope new dup quiet body ?_ ?_
    · rcases hq with v | q | owned
      · exact (h.value v).imp_right (fun safe => Or.inl safe.1)
      · exact .inr (.inl (h.quiet q))
      · exact .inr (.inr owned)
    · intro k
      rcases hs k with v | firm | linear
      · exact (h.value v).imp_right (fun safe => Or.inl (safe.2 k))
      · exact .inr (.inl (h.firm k firm))
      · exact .inr (.inr linear)

theorem PartUse.writeValue (h : PartUse os sg Γ C t u)
    (old : Lin os sg Γ C (.write b t)) (new : Lin os sg Γ C u) :
    Lin os sg Γ C (.write b u) := by
  cases old with
  | write hb _ sp hs =>
    exact .write hb new (h.spread (pre := [b]) (post := []) sp)
      (fun k => ⟨h.spreadL (pre := [b]) (post := []) k (hs k).1, (hs k).2⟩)

theorem PartUse.writeBorrow (h : PartUse os sg Γ C t u)
    (old : Lin os sg Γ C (.write t v)) (new : Lin os sg Γ C u)
    (retype : ∀ {A ρ}, HasType sg Γ t (.mbrw A) ρ → ∃ τ, HasType sg Γ u (.mbrw A) τ) :
    Lin os sg Γ C (.write u v) := by
  cases old with
  | write _ hv sp hs =>
    refine .write new hv (h.spread (pre := []) (post := [v]) sp) (fun k => ?_)
    obtain ⟨sl, A, _, ht, hk⟩ := hs k
    obtain ⟨τ, hu⟩ := retype ht
    exact ⟨h.spreadL (pre := []) (post := [v]) k sl, A, τ, hu, hk⟩

/-- Replace inside a return arm. The typing and use derivations select the
same position. The operation clauses keep their result type and row. -/
theorem UseSpot.replaceReturn
    (s : UseSpot os (B :: Γ) (none :: C) Δ D f)
    (body : Lin os sg Γ C b) (bodyTy : HasType sg Γ b B ρb)
    (ret : Lin os sg (B :: Γ) (none :: C) (f t))
    (uses : UseOk os (B :: Γ) (none :: C) 0 (f t))
    (quiet : Quiet os sg Γ b ∨ NoOwnedUnder os Γ C 1 (f t))
    (firm : os.strict = true → Firm os sg Γ b ∨ NoLinUnder os Γ C 1 (f t))
    (retTy : HasType sg (B :: Γ) (f t) T ρr)
    (pos : Spot retTy t Θ A σ f)
    (row : Row.Sub ρr ρ)
    (covered : ∀ e, e ∈ ρb → Covers sg cs e ∨ e ∈ ρ)
    (typedClauses : ∀ c, c ∈ cs → ClauseOk sg Γ T ρ c)
    (usedClauses : ∀ c, c ∈ cs → LinClause os sg Γ C T ρ c)
    (newTy : HasType sg Θ u A τ) (sub : Row.Sub τ σ)
    (newUse : Lin os sg Δ D u) (h : UseBounds t u) :
    Lin os sg Γ C (.handle b (some (f u)) cs) :=
  .handleRet body bodyTy (s.replace ret newUse h) ((s.bounds h).useOk uses)
    (quiet.imp_right (s.bounds h).noOwned) (fun k => (firm k).imp_right (s.bounds h).noLin)
    (.handleRet bodyTy (pos.replace newTy sub) row covered typedClauses) usedClauses

/-- Transport the clause's sub-derivation in the environment selected by
its patterns, including the flag of the bound continuation. -/
theorem LinClause.replaceBody {guard : Option Tm}
    (old : LinClause os sg Γ C T ρ (.mk e ps guard b))
    (check : ∀ {Δ D}, Lin os sg Δ D b → Lin os sg Δ D u) (h : UseBounds b u) :
    LinClause os sg Γ C T ρ (.mk e ps guard u) := by
  cases old with
  | mk hop hp hk hb hu hg hgo ho hgo' hs =>
    exact .mk hop hp hk (check hb) (fun j hj => h.useOk (hu j hj)) hg hgo (h.noOwned ho) hgo' hs

theorem LinClause.replaceGuard
    (old : LinClause os sg Γ C T ρ (.mk e ps (some g) b))
    (check : ∀ {Δ D}, Lin os sg Δ D g → Lin os sg Δ D u) (h : UseBounds g u) :
    LinClause os sg Γ C T ρ (.mk e ps (some u) b) := by
  cases old with
  | mk hop hp hk hb hu hg hgo ho hgo' hs =>
    apply LinClause.mk hop hp hk hb hu _ _ ho _ hs
    · intro term eqn
      cases eqn
      exact check (hg g rfl)
    · intro term eqn
      cases eqn
      exact h.noOwned (hgo g rfl)
    · intro term eqn
      cases eqn
      exact h.noOwned (hgo' g rfl)

/-- A conditional use has the same maximum as an unconditional use, but
does not satisfy an exactly-once continuation flag. -/
example :
    let v := Tm.var 0
    let branch := Tm.ite (.bool true) v .unit
    v.occ (.var 0) = branch.occ (.var 0) ∧
      UseOk os Γ [some true] 0 v ∧ ¬ UseOk os Γ [some true] 0 branch := by
  simp [UseOk, Tm.occ, Tm.occLo, List.getD]

end Proto.Nib
