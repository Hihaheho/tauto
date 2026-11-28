import Proto.Nib.BorrowStep
import Proto.Handlers

/-!
# The `&mut` arguments of a call are cells of their own

`docs/design/effect-proofs.md`「借用と affine」reads each name lent `&mut`
as a state of its own, and `Handlers.heap_adequate` shows the reading
agrees with a store when no two names share a cell. Here the names are the
`&mut` arguments of a call that a checked program reaches, and the cell of
a name is the place its argument borrows: T4 (`mut_args_distinct`) gives
that no two share a cell (`mutLoc_inj`), so the reading agrees with the
store (`call_heap_adequate`) with nothing assumed of the names.
-/

namespace Proto.Nib

/-- The place the argument `i` borrows `&mut`, if it is such a borrow. -/
def mutPlace (args : List Tm) (i : Nat) : Option Nat :=
  match args[i]? with
  | some (.mbrw p _) => some p
  | _ => none

theorem mutPlace_some {args : List Tm} {i p : Nat} (h : mutPlace args i = some p) :
    ∃ π, args[i]? = some (.mbrw p π) := by
  unfold mutPlace at h
  split at h
  · rename_i q π hq
    cases h
    exact ⟨π, hq⟩
  · cases h

/-- The `&mut` arguments of a call, as names. -/
abbrev MutName (args : List Tm) : Type := { i : Nat // (mutPlace args i).isSome }

/-- The cell of a name: the place its argument borrows. -/
def mutLoc {args : List Tm} (x : MutName args) : Nat := (mutPlace args x.1).get x.2

/-- No two `&mut` arguments of a call that a program reaches share a
cell. -/
theorem mutLoc_inj {sg : Sig} (hb : Builtins sg) (hsig : SigOk sg) (hd : DefsOk sg)
    (hdb : DefsBc sg) {t : Tm} {X : Ty} {ρ : Row} {E : List Frame} {f : Tm} {args : List Tm}
    (ht : HasType sg [] t X ρ) (hbc : Bc sg [] [] t) (hs : Steps sg t (plug E (.app f args)))
    (hf : Value f) (hargs : ∀ a, a ∈ args → Value a) :
    ∀ x y : MutName args, mutLoc x = mutLoc y → x = y := by
  intro x y h
  apply Subtype.ext
  apply Classical.byContradiction
  intro hne
  obtain ⟨π, hx⟩ := mutPlace_some (i := x.1) (p := mutLoc x) (Option.some_get x.2).symm
  obtain ⟨π', hy⟩ := mutPlace_some (i := y.1) (p := mutLoc y) (Option.some_get y.2).symm
  exact mut_args_distinct hb hsig hd hdb ht hbc hs hf hargs hne hx hy h

/-- The reading of the `&mut` arguments of a reached call as states agrees
with the store whose cells are the places they borrow. -/
theorem call_heap_adequate {sg : Sig} (hb : Builtins sg) (hsig : SigOk sg) (hd : DefsOk sg)
    (hdb : DefsBc sg) {t : Tm} {X : Ty} {ρ : Row} {E : List Frame} {f : Tm} {args : List Tm}
    (ht : HasType sg [] t X ρ) (hbc : Bc sg [] [] t) (hs : Steps sg t (plug E (.app f args)))
    (hf : Value f) (hargs : ∀ a, a ∈ args → Value a) {Val : Type} (unit : Val)
    (T : Handlers.Tree (Handlers.StOp (MutName args)) Val) (σ : Nat → Val) :
    T.runNames unit (fun y => σ (mutLoc y)) =
      ((T.runStore unit mutLoc σ).1, fun y => (T.runStore unit mutLoc σ).2 (mutLoc y)) :=
  Handlers.heap_adequate unit (mutLoc_inj hb hsig hd hdb ht hbc hs hf hargs) T σ

end Proto.Nib
