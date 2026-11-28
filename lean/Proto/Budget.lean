import Proto.Choice

/-!
# A shared resumable step budget for multi-shot branching

This concrete interpreter uses one global budget for the entire search
machine. Capturing and duplicating the continuation schedules two
branches, but it does not duplicate fuel. When the budget is exhausted,
we retain the *entire* machine so execution can resume.

`advance_add` is a genuine, non-axiomatic resumability theorem: a run
with `n + m` units is identical to running `n` and then resuming for `m`.
-/

universe u
namespace Proto

structure SearchMachine (α : Type u) where
  pending : List (ChoiceTree α)
  answers : List α

/-- Initially the todo list contains one computation. -/
def SearchMachine.start (tree : ChoiceTree α) : SearchMachine α :=
  { pending := [tree], answers := [] }

/-- One globally accounted evaluation step. -/
def SearchMachine.step (state : SearchMachine α) : SearchMachine α :=
  match state.pending with
  | [] => state
  | ChoiceTree.pure value :: rest =>
      { pending := rest, answers := state.answers ++ [value] }
  | ChoiceTree.choose k :: rest =>
      { pending := k false :: k true :: rest, answers := state.answers }

/-- Execute at most `fuel` steps. Repeated steps after completion do nothing. -/
def SearchMachine.advance : Nat → SearchMachine α → SearchMachine α
  | 0, state => state
  | fuel + 1, state => SearchMachine.advance fuel (SearchMachine.step state)

/-- Operational result; the suspended continuation is explicit data. -/
inductive BudgetOutcome (α : Type u) where
  | complete (answers : List α)
  | exceeded (saved : SearchMachine α)

/-- Map machine state to an observable result. -/
def SearchMachine.observe (state : SearchMachine α) : BudgetOutcome α :=
  if state.pending.isEmpty then
    .complete state.answers
  else
    .exceeded state

/-- Run with a budget, potentially returning a resumable suspension. -/
def SearchMachine.runBudget (fuel : Nat) (state : SearchMachine α) : BudgetOutcome α :=
  (advance fuel state).observe

/-- The *machine*, not an isolated branch, is saved when fuel runs out. -/
def BudgetOutcome.resume (moreFuel : Nat) : BudgetOutcome α → BudgetOutcome α
  | .complete answers => .complete answers
  | .exceeded state => state.runBudget moreFuel

/-- Adding budget later is observationally the same as supplying it up front. -/
theorem SearchMachine.advance_add (n m : Nat) (state : SearchMachine α) :
    SearchMachine.advance (n + m) state =
      SearchMachine.advance m (SearchMachine.advance n state) := by
  induction n generalizing state with
  | zero => simp only [Nat.zero_add, SearchMachine.advance]
  | succ n ih =>
      simpa only [Nat.succ_add, SearchMachine.advance] using
        (ih (SearchMachine.step state))

/-- A completed machine never consumes further work. -/
theorem SearchMachine.step_complete (answers : List α) :
    SearchMachine.step ⟨[], answers⟩ = ⟨[], answers⟩ := by
  rfl

theorem SearchMachine.advance_complete (n : Nat) (answers : List α) :
    SearchMachine.advance n ⟨[], answers⟩ = ⟨[], answers⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simpa only [SearchMachine.advance, SearchMachine.step_complete] using ih

/-- Resuming the observable outcome agrees with supplying both budgets together. -/
theorem SearchMachine.resume_runBudget (n m : Nat) (state : SearchMachine α) :
    (state.runBudget n).resume m = state.runBudget (n + m) := by
  unfold runBudget
  rw [advance_add]
  cases advance n state with
  | mk pending answers =>
    cases pending with
    | nil => simp [observe, BudgetOutcome.resume, advance_complete]
    | cons tree rest => rfl

/-- Each node of a pending tree costs one machine step. -/
def ChoiceTree.work : ChoiceTree α → Nat
  | .pure _ => 1
  | .choose k => (k false).work + (k true).work + 1

def SearchMachine.remaining (state : SearchMachine α) : Nat :=
  (state.pending.map ChoiceTree.work).sum

theorem SearchMachine.remaining_step (state : SearchMachine α) :
    state.step.remaining = state.remaining - 1 := by
  obtain ⟨pending, answers⟩ := state
  cases pending with
  | nil => rfl
  | cons t rest =>
    cases t <;> simp [step, remaining, ChoiceTree.work] <;> omega

theorem SearchMachine.remaining_advance (fuel : Nat) (state : SearchMachine α) :
    (advance fuel state).remaining = state.remaining - fuel := by
  induction fuel generalizing state with
  | zero => rfl
  | succ n ih => simp only [advance, ih, remaining_step]; omega

theorem SearchMachine.finished_iff (fuel : Nat) (state : SearchMachine α) :
    (advance fuel state).pending = [] ↔ state.remaining ≤ fuel := by
  have zero (s : SearchMachine α) : s.pending = [] ↔ s.remaining = 0 := by
    obtain ⟨p, ans⟩ := s
    cases p with
    | nil => simp [remaining]
    | cons t rest => cases t <;> simp [remaining, ChoiceTree.work, Nat.add_assoc]
  rw [zero, remaining_advance, Nat.sub_eq_zero_iff_le]

/-- The result order follows both resumptions recursively, false before true. -/
def ChoiceTree.results : ChoiceTree α → List α
  | .pure a => [a]
  | .choose k => (k false).results ++ (k true).results

def SearchMachine.allAnswers (s : SearchMachine α) : List α :=
  s.answers ++ s.pending.flatMap ChoiceTree.results

theorem SearchMachine.allAnswers_advance (fuel : Nat) (s : SearchMachine α) :
    (advance fuel s).allAnswers = s.allAnswers := by
  induction fuel generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [advance, ih]
    obtain ⟨p, ans⟩ := s
    cases p with
    | nil => rfl
    | cons t rest => cases t <;> simp [step, allAnswers, ChoiceTree.results, List.append_assoc]

theorem SearchMachine.runBudget_complete (fuel : Nat) (s : SearchMachine α) (enough : s.remaining ≤ fuel) :
    runBudget fuel s = .complete s.allAnswers := by
  have hp := (finished_iff fuel s).mpr enough
  have ha := allAnswers_advance fuel s
  simpa [runBudget, observe, hp, allAnswers] using congrArg (BudgetOutcome.complete (α := α))
    (show (advance fuel s).answers = s.allAnswers by simpa [allAnswers, hp] using ha)

/-- The first branching step queues two alternatives. -/
example :
    (SearchMachine.advance 1 (SearchMachine.start
      (ChoiceTree.choose (fun b => ChoiceTree.pure (if b then 2 else 1))))).pending.length = 2 := by
  rfl

/-- The first branch and second branch share the same three-step budget. -/
example :
    (SearchMachine.advance 3 (SearchMachine.start
      (ChoiceTree.choose (fun b => ChoiceTree.pure (if b then 2 else 1))))).answers = [1, 2] := by
  rfl

/-- In contrast, two steps can only produce the first answer. -/
example :
    (SearchMachine.advance 2 (SearchMachine.start
      (ChoiceTree.choose (fun b => ChoiceTree.pure (if b then 2 else 1))))).answers = [1] := by
  rfl

end Proto
