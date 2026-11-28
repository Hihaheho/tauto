import Proto.ListSet

/-!
# Types, effects and rows of Nib

* Integers have a width, `i32` or `i64`; there is no `Int`, and one width is
  never converted to the other.
* An effect is its declaration with its type arguments:
  `Get(i64)` and `Get(Text)` are two effects.
* A row is a set of effects; order and repeats do not matter. A function type
  carries the row it may perform when called.

* A type may hold type variables, and a row row variables
  (`! {Clock | e}` is `[Clock, e]`). A generic function is used at types and
  rows for its variables (`Ty.inst`).
* A tag `@a T` is `T` with the label `a`; the value is not changed.
* An integer type holds the integers its width can represent (`Width.fits`).

* A `struct` or `enum` is a declaration with its type arguments
  (`Ty.data`); its fields are declared over the type variables `0, 1, …`.

* `Text`, `Decimal` and `Float` are base types like `Bool`.
-/

namespace Proto.Nib

/-- The width of an integer type. -/
inductive Width where
  | i32
  | i64
  | u64
  deriving DecidableEq

/-- The integers of a width: two's complement. -/
def Width.fits : Width → Int → Bool
  | .i32, n => decide (-2147483648 ≤ n ∧ n ≤ 2147483647)
  | .i64, n => decide (-9223372036854775808 ≤ n ∧ n ≤ 9223372036854775807)
  | .u64, n => decide (0 ≤ n ∧ n ≤ 18446744073709551615)

/-- How often the values of a type may be used: `copy ⊑ shared ⊑ affine ⊑
linear` (`Proto/Nib/Kind.lean`). -/
inductive Kind where
  | copy | shared | affine | linear
  deriving DecidableEq, Repr

namespace Kind

def rank : Kind → Nat
  | copy => 0
  | shared => 1
  | affine => 2
  | linear => 3

def le (a b : Kind) : Prop := a.rank ≤ b.rank

instance : LE Kind := ⟨le⟩

instance (a b : Kind) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.rank ≤ b.rank))

def join (a b : Kind) : Kind := if a.rank ≤ b.rank then b else a

/-- Duplicable: used any number of times. -/
def dup (k : Kind) : Prop := k.rank ≤ 1

instance (k : Kind) : Decidable k.dup := inferInstanceAs (Decidable (k.rank ≤ 1))

theorem le_refl (a : Kind) : a ≤ a := Nat.le_refl _

theorem le_trans {a b c : Kind} (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c := Nat.le_trans h₁ h₂

theorem rank_join (a b : Kind) : (join a b).rank = max a.rank b.rank := by
  unfold join; split <;> omega

theorem le_join_left (a b : Kind) : a ≤ join a b := by
  show a.rank ≤ (join a b).rank; rw [rank_join]; omega

theorem le_join_right (a b : Kind) : b ≤ join a b := by
  show b.rank ≤ (join a b).rank; rw [rank_join]; omega

theorem join_le {a b c : Kind} (h₁ : a ≤ c) (h₂ : b ≤ c) : join a b ≤ c := by
  show (join a b).rank ≤ c.rank; rw [rank_join]; exact Nat.max_le.mpr ⟨h₁, h₂⟩

theorem join_mono {a b c d : Kind} (h₁ : a ≤ c) (h₂ : b ≤ d) : join a b ≤ join c d :=
  join_le (le_trans h₁ (le_join_left c d)) (le_trans h₂ (le_join_right c d))

theorem dup_of_le {a b : Kind} (h : a ≤ b) (hb : b.dup) : a.dup := Nat.le_trans h hb

theorem copy_le (a : Kind) : copy ≤ a := Nat.zero_le _

theorem dup_copy : copy.dup := by decide

theorem dup_shared : shared.dup := by decide

theorem not_dup_affine : ¬ affine.dup := by decide

theorem not_dup_linear : ¬ linear.dup := by decide

end Kind

mutual
  inductive Ty where
    /-- `i32`, `i64`, `u64` -/
    | int (w : Width)
    | bool
    | unit
    /-- `Text` -/
    | text
    /-- `Decimal`: exact decimal numbers. -/
    | decimal
    /-- `Float`: IEEE 754 binary64. -/
    | float
    /-- `Float32`: IEEE 754 binary32. -/
    | float32
    /-- The type of an expression that never gives a value (`Div`'s result). -/
    | never
    /-- `(ps) -> ret ! row`, with the kind written on it: a function that
    owns what it captures is not duplicable. -/
    | fn (κ : Kind) (ps : List Ty) (ret : Ty) (row : List Eff)
    /-- A union, kept as written. -/
    | union (ts : List Ty)
    /-- The place of a `var` holding an `A`: the type of the `var`'s name, and
    of no term. Programs do not write this type; a `var` is read and written
    by its name. -/
    | place (A : Ty)
    /-- `(ps) -> ret ! row` as a local function: one that may use the places
    around it (a closure capturing a `var`, a continuation). It is called
    where it is and never kept. Programs do not write this type. -/
    | lfn (ps : List Ty) (ret : Ty) (row : List Eff)
    /-- What a first-class function's body sees in place of a place or a
    local value around it: something there that it cannot use. -/
    | hidden
    /-- The `info` an `exceeded` arm receives: the suspended body of a
    `budget` whose result is `T` and that performs `row` besides `Div`. -/
    | info (T : Ty) (row : List Eff)
    /-- A type variable of a generic function. -/
    | tvar (i : Nat)
    /-- `@a T`: the label `a` (declared with `label a`) on `T`. -/
    | tag (a : Nat) (T : Ty)
    /-- The `struct` or `enum` declared as `d`, at the type arguments `args`
    (`Option(i64)`). -/
    | data (d : Nat) (args : List Ty)
    /-- `&A`: a shared borrow of a place holding an `A`. Programs write it only as a parameter's type. -/
    | brw (A : Ty)
    /-- `&mut A`: a borrow of a place holding an `A` that may write it. -/
    | mbrw (A : Ty)

  /-- An effect: a declaration and its type arguments, or a row variable. -/
  inductive Eff where
    | mk (decl : Nat) (args : List Ty)
    /-- A row variable: it stands for any row. -/
    | rvar (i : Nat)
end

/-- A row is read as a set. -/
abbrev Row := List Eff

/-! ## Types and rows for the variables -/

/-- What a use of a generic function puts for its variables: a type for each
type variable and a row for each row variable. -/
structure Inst where
  ty : Nat → Ty
  row : Nat → List Eff

mutual
  /-- Put `θ.ty i` for each type variable `i` and `θ.row i` for each row
  variable `i`. -/
  def Ty.inst (θ : Inst) : Ty → Ty
    | .int w => .int w
    | .bool => .bool
    | .unit => .unit
    | .text => .text
    | .decimal => .decimal
    | .float => .float
    | .float32 => .float32
    | .never => .never
    | .fn κ ps r ρ => .fn κ (ps.map (·.inst θ)) (r.inst θ) (ρ.flatMap (·.inst θ))
    | .union ts => .union (ts.map (·.inst θ))
    | .place A => .place (A.inst θ)
    | .lfn ps r ρ => .lfn (ps.map (·.inst θ)) (r.inst θ) (ρ.flatMap (·.inst θ))
    | .hidden => .hidden
    | .info T ρ => .info (T.inst θ) (ρ.flatMap (·.inst θ))
    | .tvar i => θ.ty i
    | .tag a T => .tag a (T.inst θ)
    | .data d args => .data d (args.map (·.inst θ))
    | .brw A => .brw (A.inst θ)
    | .mbrw A => .mbrw (A.inst θ)

  /-- An effect becomes a row: itself, or the row of its variable. -/
  def Eff.inst (θ : Inst) : Eff → List Eff
    | .mk d args => [.mk d (args.map (·.inst θ))]
    | .rvar i => θ.row i
end

/-- An effect as an effect: a row variable stays. -/
def Eff.inst1 (θ : Inst) : Eff → Eff
  | .mk d args => .mk d (args.map (·.inst θ))
  | .rvar i => .rvar i

def Row.inst (θ : Inst) (ρ : Row) : Row := ρ.flatMap (Eff.inst θ)

/-- The types and rows of a use of a generic function: type variable `i` is
`ts[i]` and row variable `i` is `rs[i]`. -/
def instOf (ts : List Ty) (rs : List Row) : Inst :=
  ⟨fun i => ts.getD i .never, fun i => rs.getD i []⟩

/-- `θ` after `θ'`. -/
def Inst.comp (θ θ' : Inst) : Inst :=
  ⟨fun i => (θ'.ty i).inst θ, fun i => Row.inst θ (θ'.row i)⟩

@[simp] theorem Eff.inst_mk (θ : Inst) (d : Nat) (args : List Ty) :
    Eff.inst θ (.mk d args) = [.mk d (args.map (·.inst θ))] := by
  simp [Eff.inst]

@[simp] theorem Eff.inst_rvar (θ : Inst) (i : Nat) : Eff.inst θ (.rvar i) = θ.row i := by
  simp [Eff.inst]

@[simp] theorem Row.inst_nil (θ : Inst) : Row.inst θ [] = [] := rfl

@[simp] theorem Row.inst_cons (θ : Inst) (e : Eff) (ρ : Row) :
    Row.inst θ (e :: ρ) = e.inst θ ++ Row.inst θ ρ := by
  simp [Row.inst]

@[simp] theorem Row.inst_append (θ : Inst) (a b : Row) :
    Row.inst θ (a ++ b) = Row.inst θ a ++ Row.inst θ b := by
  simp [Row.inst]

theorem Eff.inst_of_ne_rvar {θ : Inst} {e : Eff} (h : ∀ i, e ≠ .rvar i) :
    e.inst θ = [e.inst1 θ] := by
  cases e with
  | mk d args => simp [Eff.inst1]
  | rvar i => exact absurd rfl (h i)

mutual
  theorem Ty.inst_inst (θ θ' : Inst) :
      ∀ A : Ty, (A.inst θ').inst θ = A.inst (θ.comp θ')
    | .int _ => by simp [Ty.inst]
    | .bool => by simp [Ty.inst]
    | .unit => by simp [Ty.inst]
    | .text => by simp [Ty.inst]
    | .decimal => by simp [Ty.inst]
    | .float => by simp [Ty.inst]
    | .float32 => by simp [Ty.inst]
    | .never => by simp [Ty.inst]
    | .fn κ ps r ρ => by
        simp only [Ty.inst]
        rw [Tys.inst_inst θ θ' ps, Ty.inst_inst θ θ' r, Effs.inst_inst θ θ' ρ]
    | .union ts => by simp only [Ty.inst]; rw [Tys.inst_inst θ θ' ts]
    | .place A => by simp only [Ty.inst]; rw [Ty.inst_inst θ θ' A]
    | .lfn ps r ρ => by
        simp only [Ty.inst]
        rw [Tys.inst_inst θ θ' ps, Ty.inst_inst θ θ' r, Effs.inst_inst θ θ' ρ]
    | .hidden => by simp [Ty.inst]
    | .info T ρ => by
        simp only [Ty.inst]
        rw [Ty.inst_inst θ θ' T, Effs.inst_inst θ θ' ρ]
    | .tvar i => by simp [Ty.inst, Inst.comp]
    | .tag a T => by simp only [Ty.inst]; rw [Ty.inst_inst θ θ' T]
    | .data d args => by simp only [Ty.inst]; rw [Tys.inst_inst θ θ' args]
    | .brw A => by simp only [Ty.inst]; rw [Ty.inst_inst θ θ' A]
    | .mbrw A => by simp only [Ty.inst]; rw [Ty.inst_inst θ θ' A]

  theorem Tys.inst_inst (θ θ' : Inst) :
      ∀ ts : List Ty, (ts.map (·.inst θ')).map (·.inst θ) = ts.map (·.inst (θ.comp θ'))
    | [] => rfl
    | t :: ts => by simp only [List.map_cons]; rw [Ty.inst_inst θ θ' t, Tys.inst_inst θ θ' ts]

  theorem Effs.inst_inst (θ θ' : Inst) :
      ∀ ρ : List Eff, (ρ.flatMap (·.inst θ')).flatMap (·.inst θ) =
        ρ.flatMap (·.inst (θ.comp θ'))
    | [] => rfl
    | .mk d args :: ρ => by
        simp only [List.flatMap_cons, Eff.inst_mk, List.cons_append, List.nil_append,
          List.map_map]
        rw [← Effs.inst_inst θ θ' ρ]
        have := Tys.inst_inst θ θ' args
        simp only [List.map_map] at this
        rw [this]
    | .rvar i :: ρ => by
        simp only [List.flatMap_cons, Eff.inst_rvar, List.flatMap_append]
        rw [Effs.inst_inst θ θ' ρ]
        rfl
end

theorem Row.inst_inst (θ θ' : Inst) (ρ : Row) :
    Row.inst θ (Row.inst θ' ρ) = Row.inst (θ.comp θ') ρ :=
  Effs.inst_inst θ θ' ρ

/-- The types and rows of a use, with `θ` put in them. -/
theorem Inst.comp_instOf (θ : Inst) (ts : List Ty) (rs : List Row) :
    θ.comp (instOf ts rs) = instOf (ts.map (·.inst θ)) (rs.map (Row.inst θ)) := by
  simp only [Inst.comp, instOf, Inst.mk.injEq]
  constructor
  · funext i
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases ts[i]? <;> simp [Ty.inst]
  · funext i
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases rs[i]? <;> rfl

/-- The field types of one constructor `F` of a declaration, at the type
arguments `args`. -/
def fieldsOf (F : List Ty) (args : List Ty) : List Ty := F.map (·.inst (instOf args []))

theorem Ty.inst_instOf (θ : Inst) (A : Ty) (args : List Ty) :
    (A.inst (instOf args [])).inst θ = A.inst (instOf (args.map (·.inst θ)) []) := by
  rw [Ty.inst_inst, Inst.comp_instOf]; rfl

theorem fieldsOf_inst (θ : Inst) (F args : List Ty) :
    (fieldsOf F args).map (·.inst θ) = fieldsOf F (args.map (·.inst θ)) := by
  simp only [fieldsOf, List.map_map]
  congr 1; funext A; exact Ty.inst_instOf θ A args

namespace Row

/-- Every effect of `ρ` is in `ρ'`: a row is a set (`ListSet.lean`). -/
abbrev Sub (ρ ρ' : Row) : Prop := ListSet.Sub ρ ρ'

/-- Same effects, in any order and with any repeats. -/
abbrev Equiv (ρ ρ' : Row) : Prop := ListSet.Equiv ρ ρ'

/-- Putting types and rows for the variables keeps inclusion. -/
theorem Sub.inst (θ : Inst) {a b : Row} (h : Sub a b) : Sub (Row.inst θ a) (Row.inst θ b) := by
  intro e he
  simp only [Row.inst, List.mem_flatMap] at he ⊢
  obtain ⟨x, hx, he⟩ := he
  exact ⟨x, h x hx, he⟩

end Row

/-! ## Built-in effects

`Div`, `Exceeded(T)` and `Match(A)` are declared by the standard library,
not by the program. `Div` takes no arguments and never gives a value; it is
never written with `perform`, the checker adds it. -/

def divDecl : Nat := 1000
def exceededDecl : Nat := 1001

def divEff : Eff := .mk divDecl []

/-- `Exceeded(T)` of a budget whose body has type `T` and performs `ρ`
besides `Div`; its one value is the `info` of that body. -/
def exceededEff (T : Ty) (ρ : List Eff) : Eff := .mk exceededDecl [T, .info T ρ]

def stoppedDecl : Nat := 1003

/-- `Stopped(T)` of a budget whose stop drops its body (`budgetDrop`): it
carries nothing, and its answer goes on from the budget expression. -/
def stoppedEff (T : Ty) : Eff := .mk stoppedDecl [T]

/-- What a budget performs when it runs out: `Exceeded(T)` with the body, or,
when the stop drops the body, `Stopped(T)`. -/
def runEff : Bool → Ty → List Eff → Eff
  | false, T, ρ => exceededEff T ρ
  | true, T, _ => stoppedEff T

/-- A `match` on a value of type `A` is a handler of `Match(A)`, which only
the `match` performs (`Tm.mtch`). -/
def matchDecl : Nat := 1002

def matchEff (A : Ty) : Eff := .mk matchDecl [A]

/-- An operator whose result does not exist performs `overflow` (a result
that does not fit its width) or `divzero` (a division by zero). Each takes
no arguments and never answers (`resume 0`): an arm that takes it gives the
value of its `handle`. -/
def overflowDecl : Nat := 1004
def divZeroDecl : Nat := 1005

def overflowEff : Eff := .mk overflowDecl []
def divZeroEff : Eff := .mk divZeroDecl []

end Proto.Nib
