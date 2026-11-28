import Proto.Macro.UseSpot

namespace Proto.Nib

/-- A use-check edit changes only the body or only the existing guard. -/
inductive ClauseUseEdit (os : OwnSig) (sg : Sig) : Clause → Clause → Prop where
  | body (h : UseBounds t u) (check : ∀ {Δ D}, Lin os sg Δ D t → Lin os sg Δ D u) :
      ClauseUseEdit os sg (.mk e ps g t) (.mk e ps g u)
  | guard (h : UseBounds t u) (check : ∀ {Δ D}, Lin os sg Δ D t → Lin os sg Δ D u) :
      ClauseUseEdit os sg (.mk e ps (some t) b) (.mk e ps (some u) b)

theorem ClauseUseEdit.replace (edit : ClauseUseEdit os sg c c') (old : LinClause os sg Γ C T ρ c) :
    LinClause os sg Γ C T ρ c' := by
  cases edit with
  | body h check => exact old.replaceBody check h
  | guard h check => exact old.replaceGuard check h

private theorem checkedArms
    (arms : ∀ a ∈ pre ++ c :: post, ClauseOk sg Γ T ρ a ∧ LinClause os sg Γ C T ρ a)
    (changed : ClauseOk sg Γ T ρ c ∧ LinClause os sg Γ C T ρ c →
      ClauseOk sg Γ T ρ c' ∧ LinClause os sg Γ C T ρ c') :
    ∀ a ∈ pre ++ c' :: post, ClauseOk sg Γ T ρ a ∧ LinClause os sg Γ C T ρ a := by
  intro a ha
  rcases List.mem_append.mp ha with left | rest
  · exact arms a (List.mem_append_left _ left)
  · rcases List.mem_cons.mp rest with rfl | right
    · exact changed (arms c (by simp))
    · exact arms a (List.mem_append_right _ (List.mem_cons_of_mem _ right))

/-- The typing rule for the handler body, with or without a return arm.
The clause list is shared by typing, use checking and coverage. -/
inductive HandlerBody (os : OwnSig) (sg : Sig) (Γ : Ctx) (C : Flags) (b : Tm)
    (T : Ty) (ρ : Row) : Option Tm → Row → Prop where
  | bare (body : Lin os sg Γ C b) (typed : HasType sg Γ b B β) (fits : Fits B T) :
      HandlerBody os sg Γ C b T ρ none β
  | returning (body : Lin os sg Γ C b) (typed : HasType sg Γ b B β)
      (ret : Lin os sg (B :: Γ) (none :: C) r) (used : UseOk os (B :: Γ) (none :: C) 0 r)
      (quiet : Quiet os sg Γ b ∨ NoOwnedUnder os Γ C 1 r)
      (firm : os.strict = true → Firm os sg Γ b ∨ NoLinUnder os Γ C 1 r)
      (retTy : HasType sg (B :: Γ) r T τ) (row : Row.Sub τ ρ) :
      HandlerBody os sg Γ C b T ρ (some r) β

theorem HandlerBody.checked (body : HandlerBody os sg Γ C b T ρ ret β)
    (cov : ∀ e ∈ β, Covers sg cs e ∨ e ∈ ρ)
    (both : ∀ a ∈ cs, ClauseOk sg Γ T ρ a ∧ LinClause os sg Γ C T ρ a) :
    HasType sg Γ (.handle b ret cs) T ρ ∧ Lin os sg Γ C (.handle b ret cs) := by
  cases body with
  | bare hb ht fits =>
    have typedHandler := HasType.handle ht fits cov (fun a ha => (both a ha).1)
    exact ⟨typedHandler, .handle hb typedHandler (fun a ha => (both a ha).2)⟩
  | returning hb ht hr hu hq hf rt row =>
    have typedHandler := HasType.handleRet ht rt row cov (fun a ha => (both a ha).1)
    exact ⟨typedHandler, .handleRet hb ht hr hu hq hf typedHandler (fun a ha => (both a ha).2)⟩

/-- A smaller body row preserves operation coverage. The return arm may
also rely on separate quietness and firmness witnesses for that body. -/
theorem HandlerBody.replaceBody (body : HandlerBody os sg Γ C b T ρ ret β)
    (cov : ∀ e ∈ β, Covers sg cs e ∨ e ∈ ρ)
    (arms : ∀ a ∈ cs, ClauseOk sg Γ T ρ a ∧ LinClause os sg Γ C T ρ a)
    (new : Lin os sg Γ C u)
    (retype : ∀ {A σ}, HasType sg Γ b A σ → ∃ τ, HasType sg Γ u A τ ∧ Row.Sub τ σ) :
    HasType sg Γ (.handle u ret cs) T ρ ∧ Lin os sg Γ C (.handle u ret cs) := by
  cases body with
  | bare _ ht fits =>
    obtain ⟨_, hu, sub⟩ := retype ht
    exact (HandlerBody.bare new hu fits).checked (fun e he => cov e (sub e he)) arms
  | returning _ ht hr used quiet firm rt row =>
    obtain ⟨_, hu, sub⟩ := retype ht
    apply (HandlerBody.returning new hu hr used _ _ rt row).checked (fun e he => cov e (sub e he)) arms
    · apply quiet.imp_left
      rintro ⟨A, σ, ty, hq⟩
      obtain ⟨τ, ty', hs⟩ := retype ty
      exact ⟨A, τ, ty', fun q => hq (Row.quants_mono hs q)⟩
    · intro strict
      apply (firm strict).imp_left
      rintro ⟨A, σ, ty, hf⟩
      obtain ⟨τ, ty', hs⟩ := retype ty
      exact ⟨A, τ, ty', fun q hq => hf q (Row.quants_mono hs hq)⟩

theorem HandlerBody.replaceClause (body : HandlerBody os sg Γ C b T ρ ret β)
    (covered : ∀ e ∈ β, Covers sg (pre ++ c :: post) e ∨ e ∈ ρ)
    (arms : ∀ a ∈ pre ++ c :: post, ClauseOk sg Γ T ρ a ∧ LinClause os sg Γ C T ρ a)
    (pos : SpotC (arms c (by simp)).1 t Θ A σ fill)
    (typed : HasType sg Θ u A τ) (sub : Row.Sub τ σ)
    (edit : ClauseUseEdit os sg c (fill u)) :
    let handler := Tm.handle b ret (pre ++ fill u :: post)
    HasType sg Γ handler T ρ ∧ Lin os sg Γ C handler := by
  have both := checkedArms arms (fun hc => ⟨pos.replaceC typed sub, edit.replace hc.2⟩)
  obtain ⟨op, guardEq, pats⟩ := pos.shape u
  have cov := fun e he => (covered e he).imp_left (Covers.swap_clause op guardEq pats)
  exact body.checked cov both

end Proto.Nib
