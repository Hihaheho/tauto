import Proto.Nib.Unique
import Proto.Nib.Borrow

/-!
# The init check (`docs/design/ownership.md`「`let` and `var`」)

A `var` may hold a value that is not duplicable. Reading it moves the value
out, and the place is empty until it is assigned again. The steps keep the
value in the place (`Step.get` copies it), so the check says which places
hold a copy that is never read again.

`Init os S t s S'`: `t` runs from the state `S` of the places around it to
the state `S'`, and `s` is `t` with the emptied places' values taken out
(`unit` for them). A state gives each variable `none` (not tracked: not a
place, or a place of a duplicable value) or the state of its place: `full`,
`empty`, or `masked` where the place may not be read or assigned.

* Reading a tracked place wants it `full` and leaves it `empty`; assigning
  it leaves it `full`.
* The branches of an `if` end in the same state. A rule that starts
  anywhere may first forget that a place is full (`ILe`), so a branch that
  leaves a place alone can end with it empty.
* A function value, a handler (its body, `return` arm and arms) and a
  budget's body see the tracked places around them `masked`: they may run
  later, more than once, or not to their end.
* A borrow of a place is not tracked: the check is about `get` only
  (`docs/design/ownership.md`「Not modelled」).
-/

namespace Proto.Nib

/-- The state of a tracked place. -/
inductive PSt where
  | full | empty | masked
  deriving DecidableEq

/-- The state of the places around a term, by variable. -/
abbrev IState := Nat → Option PSt

/-- The state under one more variable. -/
def icons (e : Option PSt) (S : IState) : IState
  | 0 => e
  | i + 1 => S i

def itail (S : IState) : IState := fun i => S (i + 1)

/-- The state under `n` variables that are not tracked. -/
def ipad (n : Nat) (S : IState) : IState := fun i => if i < n then none else S (i - n)

def idrop (n : Nat) (S : IState) : IState := fun i => S (i + n)

/-- The tracked places, out of reach. -/
def imask (S : IState) : IState := fun i => (S i).map (fun _ => PSt.masked)

def iset (S : IState) (i : Nat) (x : Option PSt) : IState := fun j => if j = i then x else S j

/-- `S'` is `S` with some full places taken for empty. -/
def ILe (S' S : IState) : Prop := ∀ i, S' i = S i ∨ (S' i = some .empty ∧ S i = some .full)

/-- The same variables are tracked. -/
def SamePat (T S : IState) : Prop := ∀ i, (T i).isSome = (S i).isSome

/-- The same variables are tracked, and the same are masked. -/
def SameShape (T S : IState) : Prop :=
  ∀ i, (T i = none ↔ S i = none) ∧ (T i = some .masked ↔ S i = some .masked)

theorem ILe.refl (S : IState) : ILe S S := fun _ => .inl rfl

theorem ILe.trans {A B C : IState} (h1 : ILe A B) (h2 : ILe B C) : ILe A C := by
  intro i
  rcases h1 i with e1 | ⟨e1, e1'⟩ <;> rcases h2 i with e2 | ⟨e2, e2'⟩
  · exact .inl (e1.trans e2)
  · exact .inr ⟨e1.trans e2, e2'⟩
  · exact .inr ⟨e1, e2 ▸ e1'⟩
  · rw [e1'] at e2; cases e2

theorem ILe.shape {S' S : IState} (h : ILe S' S) : SameShape S' S := by
  intro i
  rcases h i with e | ⟨e1, e2⟩
  · rw [e]; exact ⟨Iff.rfl, Iff.rfl⟩
  · rw [e1, e2]; exact ⟨by simp, by simp⟩

theorem SameShape.pat {T S : IState} (h : SameShape T S) : SamePat T S := by
  intro i
  have := (h i).1
  cases hT : T i <;> cases hS : S i <;> simp_all

theorem SameShape.refl (S : IState) : SameShape S S := fun _ => ⟨Iff.rfl, Iff.rfl⟩

theorem SameShape.trans {A B C : IState} (h1 : SameShape A B) (h2 : SameShape B C) : SameShape A C :=
  fun i => ⟨(h1 i).1.trans (h2 i).1, (h1 i).2.trans (h2 i).2⟩

theorem SameShape.symm {A B : IState} (h : SameShape A B) : SameShape B A :=
  fun i => ⟨(h i).1.symm, (h i).2.symm⟩

theorem SamePat.refl (S : IState) : SamePat S S := fun _ => rfl

theorem SamePat.trans {A B C : IState} (h1 : SamePat A B) (h2 : SamePat B C) : SamePat A C :=
  fun i => (h1 i).trans (h2 i)

theorem SamePat.symm {A B : IState} (h : SamePat A B) : SamePat B A := fun i => (h i).symm

theorem ILe.pat {S' S : IState} (h : ILe S' S) : SamePat S' S := h.shape.pat

theorem SamePat.mask_eq {T S : IState} (h : SamePat T S) : imask T = imask S := by
  funext i
  have := h i
  simp only [imask]
  cases hT : T i <;> cases hS : S i <;> simp_all

theorem imask_pat (S : IState) : SamePat (imask S) S := by
  intro i; simp only [imask]; cases S i <;> rfl

theorem imask_imask (S : IState) : imask (imask S) = imask S := (imask_pat S).mask_eq

theorem ILe.mask_eq {S' S : IState} (h : ILe S' S) : imask S' = imask S := h.pat.mask_eq

theorem ILe.iset {S' S : IState} (h : ILe S' S) (i : Nat) (x : Option PSt) :
    ILe (iset S' i x) (iset S i x) := by
  intro j; simp only [Proto.Nib.iset]; split
  · exact .inl rfl
  · exact h j

theorem ILe.iset_empty {S : IState} {i : Nat} (h : S i = some .full) :
    ILe (Proto.Nib.iset S i (some .empty)) S := by
  intro j; simp only [Proto.Nib.iset]; split
  · rename_i e; subst e; exact .inr ⟨rfl, h⟩
  · exact .inl rfl

theorem ILe.icons {S' S : IState} (h : ILe S' S) (e : Option PSt) : ILe (icons e S') (icons e S) := by
  intro i; cases i with
  | zero => exact .inl rfl
  | succ i => exact h i

theorem ILe.ipad {S' S : IState} (h : ILe S' S) (n : Nat) : ILe (ipad n S') (ipad n S) := by
  intro i; simp only [Proto.Nib.ipad]; split
  · exact .inl rfl
  · exact h _

theorem ILe.itail {S' S : IState} (h : ILe S' S) : ILe (itail S') (itail S) := fun i => h (i + 1)

theorem ILe.idrop {S' S : IState} (h : ILe S' S) (n : Nat) : ILe (idrop n S') (idrop n S) :=
  fun i => h (i + n)

/-- A masked state has nothing to forget. -/
theorem ILe.of_mask {X S : IState} (h : ILe X (imask S)) : X = imask S := by
  funext i
  rcases h i with e | ⟨_, e2⟩
  · exact e
  · simp only [imask] at e2; cases hS : S i <;> simp [hS] at e2

theorem SameShape.iset {S : IState} {i : Nat} {st st' : PSt} (h : S i = some st)
    (hs : st ≠ .masked) (hs' : st' ≠ .masked) : SameShape (iset S i (some st')) S := by
  intro j; simp only [Proto.Nib.iset]; split
  · rename_i e; subst e; rw [h]; simp [hs, hs']
  · exact ⟨Iff.rfl, Iff.rfl⟩

theorem SameShape.icons {T S : IState} (h : SameShape T S) (e : Option PSt) :
    SameShape (icons e T) (icons e S) := by
  intro i; cases i with
  | zero => exact ⟨Iff.rfl, Iff.rfl⟩
  | succ i => exact h i

theorem SameShape.itail {T S : IState} (h : SameShape T S) : SameShape (itail T) (itail S) :=
  fun i => h (i + 1)

theorem SameShape.idrop {T S : IState} (h : SameShape T S) (n : Nat) :
    SameShape (idrop n T) (idrop n S) := fun i => h (i + n)

theorem idrop_ipad (n : Nat) (S : IState) : idrop n (ipad n S) = S := by
  funext i; simp only [idrop, ipad]; split
  · omega
  · congr 1; omega

theorem itail_icons (e : Option PSt) (S : IState) : itail (icons e S) = S := rfl

/-- A term the check does not look into: a variable, a literal, a built-in,
a generic function, or a borrow. -/
def Tm.IsAtom : Tm → Prop
  | .var _ | .int _ _ | .bool _ | .unit | .text _ | .dec _ | .flt _ | .flt32 _
  | .prim _ _ _ | .ref _ _ _ | .brw _ _ | .mbrw _ _ => True
  | _ => False

mutual
  /-- The init check. -/
  inductive Init (os : OwnSig) : IState → Tm → Tm → IState → Prop where
    | atom {S S0 t} : t.IsAtom → ILe S0 S → Init os S t t S0
    /-- A function value may run later and more than once. -/
    | lam {S S0 κ ps b b' X} : ILe S0 S → Init os (ipad ps.length (imask S0)) b b' X →
        Init os S (.lam κ ps b) (.lam κ ps b') S0
    | llam {S S0 ps b b' X} : ILe S0 S → Init os (ipad ps.length (imask S0)) b b' X →
        Init os S (.llam ps b) (.llam ps b') S0
    | app {S S1 S2 f f' args args'} : Init os S f f' S1 → Inits os S1 args args' S2 →
        Init os S (.app f args) (.app f' args') S2
    /-- A function written where it is called runs there, once. -/
    | block {S S1 X ps b b' args args'} : Inits os S args args' S1 →
        Init os (ipad ps.length S1) b b' X →
        Init os S (.app (.lam κ ps b) args) (.app (.lam κ ps b') args') (idrop ps.length X)
    | lblock {S S1 X ps b b' args args'} : Inits os S args args' S1 →
        Init os (ipad ps.length S1) b b' X →
        Init os S (.app (.llam ps b) args) (.app (.llam ps b') args') (idrop ps.length X)
    | ite {S S1 S2 c c' t t' f f'} : Init os S c c' S1 → Init os S1 t t' S2 → Init os S1 f f' S2 →
        Init os S (.ite c t f) (.ite c' t' f') S2
    /-- A `var` of a duplicable value is not tracked. -/
    | scopeD {S S1 X A i i' b b'} : Init os S i i' S1 → (A.kind os).dup →
        Init os (icons none S1) b b' X → Init os S (.scope A i b) (.scope A i' b') (itail X)
    /-- A `var` of a value that is not duplicable starts full. -/
    | scopeF {S S1 X A i i' b b'} : Init os S i i' S1 → ¬ (A.kind os).dup →
        Init os (icons (some .full) S1) b b' X → Init os S (.scope A i b) (.scope A i' b') (itail X)
    /-- A place whose value was moved out: the value it still holds is not
    read by `get`, and is no part of the term's shadow. -/
    | scopeE {S S1 X A i i' b b'} : Init os S i i' S1 → Value i → ¬ (A.kind os).dup →
        Init os (icons (some .empty) S1) b b' X → Init os S (.scope A i b) (.scope A .unit b') (itail X)
    | getFree {S S1 c c'} : Init os S c c' S1 → (∀ i, c = .var i → S i = none) →
        Init os S (.get c) (.get c') S1
    /-- Reading a tracked place moves its value out. -/
    | getMove {S S0 i} : ILe S0 S → S0 i = some .full →
        Init os S (.get (.var i)) (.get (.var i)) (iset S0 i (some .empty))
    | setFree {S S1 S2 c c' v v'} : Init os S c c' S1 → Init os S1 v v' S2 →
        (∀ i, c = .var i → S i = none) → Init os S (.set c v) (.set c' v') S2
    /-- Assigning a tracked place fills it. -/
    | setFill {S S1 i v v' st} : Init os S v v' S1 → S1 i = some st → st ≠ .masked →
        Init os S (.set (.var i) v) (.set (.var i) v') (iset S1 i (some .full))
    | tag {S S1 a t t'} : Init os S t t' S1 → Init os S (.tag a t) (.tag a t') S1
    | con {S S1 d args c fs fs'} : Inits os S fs fs' S1 →
        Init os S (.con d args c fs) (.con d args c fs') S1
    | proj {S S1 i t t'} : Init os S t t' S1 → Init os S (.proj i t) (.proj i t') S1
    | perform {S S1 e args args'} : Inits os S args args' S1 →
        Init os S (.perform e args) (.perform e args') S1
    | field {S S1 i b b'} : Init os S b b' S1 → Init os S (.field i b) (.field i b') S1
    | write {S S1 S2 b b' v v'} : Init os S b b' S1 → Init os S1 v v' S2 →
        Init os S (.write b v) (.write b' v') S2
    /-- A handler's body may stop at an operation, and its arms run then. -/
    | handle {S S0 b b' cls cls' X} : ILe S0 S → Init os (imask S0) b b' X →
        InitCls os (imask S0) cls cls' → Init os S (.handle b none cls) (.handle b' none cls') S0
    | handleRet {S S0 b b' r r' cls cls' X Y} : ILe S0 S → Init os (imask S0) b b' X →
        Init os (icons none (imask S0)) r r' Y → InitCls os (imask S0) cls cls' →
        Init os S (.handle b (some r) cls) (.handle b' (some r') cls') S0
    | run {S S0 d n T ρ b b' X} : ILe S0 S → Init os (imask S0) b b' X →
        Init os S (.run d n T ρ b) (.run d n T ρ b') S0
    | info {S S0 T ρ b b' X} : ILe S0 S → Init os (imask S0) b b' X →
        Init os S (.info T ρ b) (.info T ρ b') S0
    | select {S S0 e vs vs' k k' cls cls' X Y} : ILe S0 S → Inits os (imask S0) vs vs' X →
        Init os (imask S0) k k' Y → InitCls os (imask S0) cls cls' →
        Init os S (.select e vs k cls) (.select e vs' k' cls') S0

  /-- Parts that run left to right. -/
  inductive Inits (os : OwnSig) : IState → List Tm → List Tm → IState → Prop where
    | nil {S S0} : ILe S0 S → Inits os S [] [] S0
    | cons {S S1 S2 t t' ts ts'} : Init os S t t' S1 → Inits os S1 ts ts' S2 →
        Inits os S (t :: ts) (t' :: ts') S2

  /-- An arm: its guard and its body, under what its patterns bind. -/
  inductive InitCl (os : OwnSig) : IState → Clause → Clause → Prop where
    | plain {M e ps b b' X} : Init os (ipad (Pat.count ps) M) b b' X →
        InitCl os M (.mk e ps none b) (.mk e ps none b')
    | guard {M e ps g g' b b' X Y} : Init os (ipad (Pat.count ps) M) g g' Y →
        Init os (ipad (Pat.count ps) M) b b' X →
        InitCl os M (.mk e ps (some g) b) (.mk e ps (some g') b')

  inductive InitCls (os : OwnSig) : IState → List Clause → List Clause → Prop where
    | nil {M} : InitCls os M [] []
    | cons {M c c' cs cs'} : InitCl os M c c' → InitCls os M cs cs' →
        InitCls os M (c :: cs) (c' :: cs')
end

/-- The definitions' bodies pass the init check at every instance, with
nothing emptied and every variable around out of reach (a body is closed). -/
def DefsInit (os : OwnSig) (sg : Sig) : Prop :=
  ∀ d A b, sg.defs d = some (A, b) → ∀ θ : Inst,
    ∃ X, Init os (fun _ => some .masked) (b.inst θ) (b.inst θ) X

/-! ## Shapes -/

mutual
  /-- The check keeps which places are tracked and which are masked. -/
  theorem Init.shape {os S t s S'} (h : Init os S t s S') : SameShape S' S := by
    match h with
    | .atom _ hle => exact hle.shape
    | .lam hle _ => exact hle.shape
    | .llam hle _ => exact hle.shape
    | .app h1 h2 => exact h2.shape.trans h1.shape
    | .block (ps := ps) h1 h2 =>
        have := h2.shape.idrop ps.length
        rw [idrop_ipad] at this
        exact this.trans h1.shape
    | .lblock (ps := ps) h1 h2 =>
        have := h2.shape.idrop ps.length
        rw [idrop_ipad] at this
        exact this.trans h1.shape
    | .ite h1 h2 _ => exact h2.shape.trans h1.shape
    | .scopeD h1 _ h2 => exact h2.shape.itail.trans h1.shape
    | .scopeF h1 _ h2 => exact h2.shape.itail.trans h1.shape
    | .scopeE h1 _ _ h2 => exact h2.shape.itail.trans h1.shape
    | .getFree h1 _ => exact h1.shape
    | .getMove hle hf =>
        exact (SameShape.iset hf (by intro e; cases e) (by intro e; cases e)).trans hle.shape
    | .setFree h1 h2 _ => exact h2.shape.trans h1.shape
    | .setFill h1 hs hm => exact (SameShape.iset hs hm (by intro e; cases e)).trans h1.shape
    | .tag h1 => exact h1.shape
    | .con h1 => exact h1.shape
    | .proj h1 => exact h1.shape
    | .perform h1 => exact h1.shape
    | .field h1 => exact h1.shape
    | .write h1 h2 => exact h2.shape.trans h1.shape
    | .handle hle _ _ => exact hle.shape
    | .handleRet hle _ _ _ => exact hle.shape
    | .run hle _ => exact hle.shape
    | .info hle _ => exact hle.shape
    | .select hle _ _ _ => exact hle.shape

  theorem Inits.shape {os S ts ss S'} (h : Inits os S ts ss S') : SameShape S' S := by
    match h with
    | .nil hle => exact hle.shape
    | .cons h1 h2 => exact h2.shape.trans h1.shape
end

/-! ## A fuller state -/

theorem ILe.none_of {S' S : IState} (h : ILe S' S) {i : Nat} (e : S' i = none) : S i = none :=
  ((h.shape i).1).1 e

mutual
  /-- A term that passes from a state passes from a fuller one. -/
  theorem Init.mono {os S t s S'} (h : Init os S t s S') : ∀ {T}, ILe S T → Init os T t s S' := by
    intro T hT
    match h with
    | .atom ha hle => exact .atom ha (hle.trans hT)
    | .lam hle hb => exact .lam (hle.trans hT) hb
    | .llam hle hb => exact .llam (hle.trans hT) hb
    | .app h1 h2 => exact .app (h1.mono hT) h2
    | .block h1 h2 => exact .block (h1.mono hT) h2
    | .lblock h1 h2 => exact .lblock (h1.mono hT) h2
    | .ite h1 h2 h3 => exact .ite (h1.mono hT) h2 h3
    | .scopeD h1 hd h2 => exact .scopeD (h1.mono hT) hd h2
    | .scopeF h1 hd h2 => exact .scopeF (h1.mono hT) hd h2
    | .scopeE h1 hv hd h2 => exact .scopeE (h1.mono hT) hv hd h2
    | .getFree h1 hc => exact .getFree (h1.mono hT) (fun i e => hT.none_of (hc i e))
    | .getMove hle hf => exact .getMove (hle.trans hT) hf
    | .setFree h1 h2 hc => exact .setFree (h1.mono hT) h2 (fun i e => hT.none_of (hc i e))
    | .setFill h1 hs hm => exact .setFill (h1.mono hT) hs hm
    | .tag h1 => exact .tag (h1.mono hT)
    | .con h1 => exact .con (h1.mono hT)
    | .proj h1 => exact .proj (h1.mono hT)
    | .perform h1 => exact .perform (h1.mono hT)
    | .field h1 => exact .field (h1.mono hT)
    | .write h1 h2 => exact .write (h1.mono hT) h2
    | .handle hle hb hc => exact .handle (hle.trans hT) hb hc
    | .handleRet hle hb hr hc => exact .handleRet (hle.trans hT) hb hr hc
    | .run hle hb => exact .run (hle.trans hT) hb
    | .info hle hb => exact .info (hle.trans hT) hb
    | .select hle hv hk hc => exact .select (hle.trans hT) hv hk hc

  theorem Inits.mono {os S ts ss S'} (h : Inits os S ts ss S') :
      ∀ {T}, ILe S T → Inits os T ts ss S' := by
    intro T hT
    match h with
    | .nil hle => exact .nil (hle.trans hT)
    | .cons h1 h2 => exact .cons (h1.mono hT) h2
end

/-! ## The shadow holds no more -/

mutual
  theorem Init.occ_le {os S t s S'} (h : Init os S t s S') : ∀ a, s.occ a ≤ t.occ a := by
    intro a
    match h with
    | .atom _ _ => exact Nat.le_refl _
    | .lam _ hb => simp only [Tm.occ]; exact hb.occ_le _
    | .llam _ hb => simp only [Tm.occ]; exact hb.occ_le _
    | .app h1 h2 => simp only [Tm.occ]; exact Nat.add_le_add (h1.occ_le a) (h2.occ_le a)
    | .block h1 h2 => simp only [Tm.occ]; exact Nat.add_le_add (h2.occ_le _) (h1.occ_le a)
    | .lblock h1 h2 => simp only [Tm.occ]; exact Nat.add_le_add (h2.occ_le _) (h1.occ_le a)
    | .ite h1 h2 h3 =>
        have := h1.occ_le a; have := h2.occ_le a; have := h3.occ_le a
        simp only [Tm.occ]; omega
    | .scopeD h1 _ h2 => simp only [Tm.occ]; exact Nat.add_le_add (h1.occ_le a) (h2.occ_le _)
    | .scopeF h1 _ h2 => simp only [Tm.occ]; exact Nat.add_le_add (h1.occ_le a) (h2.occ_le _)
    | .scopeE h1 _ _ h2 =>
        have := h2.occ_le (a.up 1)
        simp only [Tm.occ]; omega
    | .getFree h1 _ => simp only [Tm.occ]; exact h1.occ_le a
    | .getMove _ _ => exact Nat.le_refl _
    | .setFree h1 h2 _ => simp only [Tm.occ]; exact Nat.add_le_add (h1.occ_le a) (h2.occ_le a)
    | .setFill h1 _ _ => simp only [Tm.occ]; exact Nat.add_le_add_left (h1.occ_le a) _
    | .tag h1 => simp only [Tm.occ]; exact h1.occ_le a
    | .con h1 => simp only [Tm.occ]; exact Nat.add_le_add_left (h1.occ_le a) _
    | .proj h1 => simp only [Tm.occ]; exact h1.occ_le a
    | .perform h1 => simp only [Tm.occ]; exact h1.occ_le a
    | .field h1 => simp only [Tm.occ]; exact h1.occ_le a
    | .write h1 h2 => simp only [Tm.occ]; exact Nat.add_le_add (h1.occ_le a) (h2.occ_le a)
    | .handle _ hb hc => simp only [Tm.occ]; exact Nat.add_le_add (hb.occ_le a) (hc.occ_le a)
    | .handleRet _ hb hr hc =>
        simp only [Tm.occ]
        exact Nat.add_le_add (Nat.add_le_add (hb.occ_le a) (hr.occ_le _)) (hc.occ_le a)
    | .run _ hb => simp only [Tm.occ]; exact hb.occ_le a
    | .info _ hb => simp only [Tm.occ]; exact hb.occ_le a
    | .select _ hv hk hc =>
        simp only [Tm.occ]
        exact Nat.add_le_add (Nat.add_le_add (hv.occ_le a) (hk.occ_le a)) (hc.occ_le a)

  theorem Inits.occ_le {os S ts ss S'} (h : Inits os S ts ss S') :
      ∀ a, Tms.occ a ss ≤ Tms.occ a ts := by
    intro a
    match h with
    | .nil _ => exact Nat.le_refl _
    | .cons h1 h2 => simp only [Tms.occ]; exact Nat.add_le_add (h1.occ_le a) (h2.occ_le a)

  theorem InitCl.occ_le {os M c c'} (h : InitCl os M c c') : ∀ a, c'.occ a ≤ c.occ a := by
    intro a
    match h with
    | .plain hb => simp only [Clause.occ]; exact hb.occ_le _
    | .guard hg hb => simp only [Clause.occ]; exact Nat.add_le_add (hg.occ_le _) (hb.occ_le _)

  theorem InitCls.occ_le {os M cs cs'} (h : InitCls os M cs cs') :
      ∀ a, Clauses.occ a cs' ≤ Clauses.occ a cs := by
    intro a
    match h with
    | .nil => exact Nat.le_refl _
    | .cons h1 h2 => simp only [Clauses.occ]; exact Nat.add_le_add (h1.occ_le a) (h2.occ_le a)
end

end Proto.Nib
