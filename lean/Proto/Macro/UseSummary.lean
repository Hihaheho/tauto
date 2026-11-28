import Proto.Macro.UseSpot

namespace Proto.Nib

/-- Returning a linear parameter and conditionally discarding it have the
same type, effect row and maximum use count of each variable. Only the former checks when
the parameter is bound. -/
theorem linearBranchSummary {sg : Sig} {os : OwnSig}
    (decl : sg.data d = some [[]]) (linear : (Ty.data d []).kind os = .linear) :
    let A := Ty.data d []
    let v := Tm.var 0
    let alt := Tm.ite (.bool false) v (.con d [] 0 [])
    HasType sg [A] v A [] ∧ HasType sg [A] alt A [] ∧
    Lin os sg [A] [none] v ∧ Lin os sg [A] [none] alt ∧
    (∀ i, v.occ (.var i) = alt.occ (.var i)) ∧
    Lin os sg [] [] (.lam .shared [A] v) ∧ ¬ Lin os sg [] [] (.lam .shared [A] alt) := by
  dsimp only
  have tv : HasType sg [.data d []] (.var 0) (.data d []) [] := .var rfl trivial
  have tc : HasType sg [.data d []] (.con d [] 0 []) (.data d []) [] :=
    .con decl (by rfl) .nil
  have lv : Lin os sg [.data d []] [none] (.var 0) := .var rfl rfl
  have lc : Lin os sg [.data d []] [none] (.con d [] 0 []) :=
    .con .nil (by intro i c h; simp at h) (by intro _ i c h; simp at h) (by intro _ f h; simp at h)
  have quiet : Quiet os sg [.data d []] (.bool false) :=
    ⟨_, [], .bool, by rintro ⟨_, h, _⟩; cases h⟩
  have firm : Firm os sg [.data d []] (.bool false) :=
    ⟨_, [], .bool, by rintro _ ⟨_, h, _⟩; cases h⟩
  refine ⟨tv, HasType.ite .bool tv tc, lv, .ite .bool lv lc (.inl quiet) (fun _ => .inl firm),
    ?_, .lam lv ?_ (fun _ => ?_) (fun _ _ a ha => ?_), ?_⟩
  · intro a
    simp [Tm.occ, Tms.occ]
  · intro j hj
    have : j = 0 := by simp at hj; omega
    subst j
    simp [UseOk, Flags.byType, List.getD, Tm.occ, Tm.occLo]
  · intro a ha
    cases a with
    | var i => simp [Owned, List.getD] at ha
    | tok d' c' => simp [Tm.occ, Item.up]
  · cases a with
    | var i => simp [LinOwned, List.getD] at ha
    | tok d' c' => simp [Tm.occ, Item.up]
  · intro h
    cases h with
    | lam _ hu _ _ =>
      have bound := hu 0 (by simp)
      simp [UseOk, Flags.byType, List.getD, linear, Tm.occLo, Tms.occLo] at bound

/-- A pure computation can occupy the evaluation position of a value.
It neither suspends nor retains an owned value during evaluation. -/
theorem unitBranchArgument {os : OwnSig} {sg : Sig} {Γ : Ctx} {C : Flags}
    (old : Lin os sg Γ C (.app f (pre ++ .unit :: post))) :
    let branch := Tm.ite (.bool false) .unit .unit
    ¬ Value branch ∧ Lin os sg Γ C (.app f (pre ++ branch :: post)) := by
  let branch := Tm.ite (.bool false) .unit .unit
  have typed : HasType sg Γ branch .unit [] := HasType.ite .bool .unit .unit
  have quiet {x : Tm} {A : Ty} (hx : HasType sg Γ x A []) : Quiet os sg Γ x :=
    ⟨_, [], hx, by rintro ⟨_, h, _⟩; cases h⟩
  have firm {x : Tm} {A : Ty} (hx : HasType sg Γ x A []) : Firm os sg Γ x :=
    ⟨_, [], hx, by rintro _ ⟨_, h, _⟩; cases h⟩
  have cond : HasType sg Γ (.bool false) .bool [] := .bool
  have useBranch : Lin os sg Γ C branch :=
    .ite .bool .unit .unit (.inl (quiet cond)) (fun _ => .inl (firm cond))
  have part : PartUse os sg Γ C .unit branch := by
    refine ⟨⟨fun _ => Nat.le_refl 0, fun _ => Nat.le_refl 0⟩,
      fun _ => .inr ⟨quiet typed, fun _ => firm typed⟩, fun _ => quiet typed,
      ?_, fun _ _ => firm typed, ?_⟩
    · intro _
      simp only [Held, branch, reduceCtorEq, or_self, false_implies, implies_true,
        and_self, and_true]
      exact ⟨.unit, [], typed, Kind.dup_copy, by simp [Ty.Mv]⟩
    · intro _ _
      simp only [HeldL, branch, reduceCtorEq, or_self, false_implies, implies_true, and_self, and_true]
      exact ⟨.unit, [], typed, by simp [Ty.kind]⟩
  constructor
  · intro hv
    cases hv
  · exact part.appArg old useBranch

end Proto.Nib
