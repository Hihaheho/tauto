import Proto.Handlers

/-!
# Handler control in the stack VM

Frame lists in the VM grow on the right. A suspended program counter is read
as the term to execute on receiving one result. An active body additionally
delimits its return clause and arm. An inactive body, arm or ordinary caller
has only its pending code. The fragment has unguarded, single-argument arms
whose operation test is `handles`. Environments and code are parameters.
-/

namespace Proto.Handlers.VM

variable {Op Val : Type}

inductive Scope (Op Val : Type) where
  | ordinary
  | body (ret : Val → Tm Op Val) (handles : Op → Bool) (arm : Op → Val → Tm Op Val)

structure Suspended (Op Val : Type) where
  base : Nat
  code : Val → Tm Op Val
  scope : Scope Op Val

def Suspended.read (f : Suspended Op Val) : List (Frame Op Val) :=
  match f.scope with
  | .ordinary => [.bindF f.code]
  | .body r h a => [.bindF f.code, .handleF r h a]

/-- Read VM frames from the innermost to the outermost. -/
def readStack (fs : List (Suspended Op Val)) : List (Frame Op Val) :=
  fs.reverse.flatMap Suspended.read

theorem readStack_append (xs ys : List (Suspended Op Val)) :
    readStack (xs ++ ys) = readStack ys ++ readStack xs := by
  simp [readStack]

structure Catch (Op Val : Type) where
  outer : List (Suspended Op Val)
  bodyBase : Nat
  bodyCode : Val → Tm Op Val
  ret : Val → Tm Op Val
  handles : Op → Bool
  arm : Op → Val → Tm Op Val
  inner : List (Suspended Op Val)

def Catch.body (c : Catch Op Val) : Suspended Op Val :=
  ⟨c.bodyBase, c.bodyCode, .body c.ret c.handles c.arm⟩

def Catch.saved (c : Catch Op Val) := c.body :: c.inner

def Catch.skipped (c : Catch Op Val) : List (Frame Op Val) :=
  readStack c.inner ++ [.bindF c.bodyCode]

/-- Scan the reversed vector, accumulating the skipped suffix in VM order. -/
private def search (o : Op) (inner : List (Suspended Op Val)) :
    List (Suspended Op Val) → Option (Catch Op Val)
  | [] => none
  | f :: fs =>
    match f.scope with
    | .ordinary => search o (f :: inner) fs
    | .body r h a =>
      if h o then some ⟨fs.reverse, f.base, f.code, r, h, a, inner⟩
      else search o (f :: inner) fs

def findCatch (o : Op) (stack : List (Suspended Op Val)) := search o [] stack.reverse

private theorem noHandler_append {o : Op} {K : List (Frame Op Val)} (h : NoHandler o K)
    {L : List (Frame Op Val)} (g : NoHandler o L) : NoHandler o (K ++ L) := by
  induction K with
  | nil => exact g
  | cons f K ih =>
    cases f with
    | bindF => exact ih h
    | handleF => exact ⟨h.1, ih h.2⟩

private theorem search_spec (o : Op) (fs inner : List (Suspended Op Val))
    (skip : NoHandler o (readStack inner)) (c : Catch Op Val)
    (found : search o inner fs = some c) :
    fs.reverse ++ inner = c.outer ++ c.saved ∧
    NoHandler o c.skipped ∧ c.handles o = true := by
  induction fs generalizing inner with
  | nil => cases found
  | cons f fs ih =>
    obtain ⟨b, k, scope⟩ := f
    cases scope with
    | ordinary =>
      have hs := noHandler_append skip (K := readStack inner)
        (L := [.bindF k]) (by trivial)
      simpa [List.append_assoc] using ih (_ :: inner) (by simpa [readStack, Suspended.read] using hs) found
    | body r h a =>
      cases hh : h o with
      | false =>
        have hs := noHandler_append skip (K := readStack inner)
          (L := [.bindF k, .handleF r h a]) (by exact ⟨hh, True.intro⟩)
        simp only [search, hh, Bool.false_eq_true, ↓reduceIte] at found
        simpa [List.append_assoc] using ih (_ :: inner) (by simpa [readStack, Suspended.read] using hs) found
      | true =>
        simp only [search, hh, ↓reduceIte, Option.some.injEq] at found
        subst c
        refine ⟨by simp [Catch.saved, Catch.body], ?_, hh⟩
        exact noHandler_append skip (L := [.bindF k]) (by trivial)

theorem findCatch_spec {o : Op} {stack : List (Suspended Op Val)} {c : Catch Op Val}
    (h : findCatch o stack = some c) :
    stack = c.outer ++ c.saved ∧ NoHandler o c.skipped ∧ c.handles o = true := by
  simpa using search_spec o stack.reverse [] (by trivial) c h

private theorem search_misses (o : Op) (fs inner : List (Suspended Op Val)) :
    search o inner fs = none ↔ NoHandler o (readStack fs.reverse) := by
  induction fs generalizing inner with
  | nil => simp [search, readStack, NoHandler]
  | cons f fs ih =>
    obtain ⟨b, k, scope⟩ := f
    cases scope with
    | ordinary => simpa [search, readStack, Suspended.read, NoHandler] using ih (_ :: inner)
    | body r h a =>
      cases hh : h o <;> simp [search, readStack, Suspended.read, NoHandler, hh, ih]

/-- Falling through the frame scan corresponds exactly to an operation with
no handler on this stack. The subsequent host action is external. -/
theorem findCatch_none {o : Op} {stack : List (Suspended Op Val)} :
    findCatch o stack = none ↔ NoHandler o (readStack stack) := by
  simpa [findCatch] using search_misses o stack.reverse []

theorem Catch.read_saved (c : Catch Op Val) :
    readStack c.saved = c.skipped ++ [.handleF c.ret c.handles c.arm] := by
  simp [Catch.saved, Catch.skipped, Catch.body, readStack, Suspended.read, List.append_assoc]

/-- Dispatch discards the selected suffix and runs the arm outside the body.
The continuation restores both the body's remaining code and its delimiter. -/
theorem perform_simulates {o : Op} {v : Val} {stack : List (Suspended Op Val)} {c : Catch Op Val}
    (found : findCatch o stack = some c) :
    Step (readStack stack, .perform o v)
      (readStack c.outer, substK (fun x => plug (readStack c.saved) (.ret x)) (c.arm o v)) := by
  obtain ⟨eq, no, yes⟩ := findCatch_spec found
  rw [eq, readStack_append, c.read_saved, List.append_assoc]
  exact .perform no yes

private theorem steps_trans {c d e : List (Frame Op Val) × Tm Op Val}
    (p : Steps c d) (q : Steps d e) : Steps c e := by
  induction p with
  | refl => exact q
  | step h _ ih => exact .step h (ih q)

private theorem enter_plug (saved caller : List (Frame Op Val)) (t : Tm Op Val) :
    Steps (caller, plug saved t) (saved ++ caller, t) := by
  induction saved generalizing t with
  | nil => exact .refl
  | cons f rest ih =>
    cases f with
    | bindF => exact steps_trans (ih _) (.step .bind .refl)
    | handleF => exact steps_trans (ih _) (.step .handle .refl)

/-- Returning a resumed frame drops its own temporaries and leaves the same
saved operand prefix, shifted above the new caller's stack. -/
theorem return_rebased (caller old temp : List Val) (v : Val) (origin base : Nat)
    (lo : origin ≤ base) (hi : base ≤ old.length) :
    (caller ++ old.drop origin ++ temp).take (caller.length + (base - origin)) ++ [v] =
      caller ++ (old.take base).drop origin ++ [v] := by
  have len : base - origin - (old.length - origin) = 0 := by omega
  rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega)]
  simp [List.take_append, Nat.add_sub_cancel_left, len, List.take_drop, Nat.add_sub_of_le lo, List.append_assoc]

/-! ## Instruction sequences

A running frame is separate from the vector of suspended callers. The
operand list in `run` and `arm` omits the operands of the focused instruction
(its one argument or result is in the term). In `deliver` the value has
actually been pushed. `deliver` consuming this value in the suspended code is
an administrative transition. A literal return clause runs after Unhandle.
-/

def Scope.delimiter : Scope Op Val → List (Frame Op Val)
  | .ordinary => []
  | .body r h a => [.handleF r h a]

/-- A suspended arm retains the continuation bound in its environment. Its
remaining code may call that continuation again after a previous call returns. -/
inductive RuntimeFrame (Op Val : Type) where
  | code (f : Suspended Op Val)
  | arm (base : Nat) (saved : List (RuntimeFrame Op Val)) (operands : List Val)
      (next : Val → Tm Op Val)

mutual
  def RuntimeFrame.erase : RuntimeFrame Op Val → Suspended Op Val
    | .code f => f
    | .arm b saved _ next =>
      ⟨b, fun x => substK (fun v => plug (readStack (eraseFrames saved)) (.ret v)) (next x),
        .ordinary⟩

  def eraseFrames : List (RuntimeFrame Op Val) → List (Suspended Op Val)
    | [] => []
    | f :: fs => f.erase :: eraseFrames fs
end

private theorem eraseFrames_eq (fs : List (RuntimeFrame Op Val)) :
    eraseFrames fs = fs.map RuntimeFrame.erase := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [eraseFrames, ih]

def RuntimeFrame.rebase (shift : Nat → Nat) : RuntimeFrame Op Val → RuntimeFrame Op Val
  | .code f => .code { f with base := shift f.base }
  | .arm b saved operands next => .arm (shift b) saved operands next

structure Saved (Op Val : Type) where
  frames : List (RuntimeFrame Op Val)
  operands : List Val

abbrev ControlStack (fs : List (RuntimeFrame Op Val)) := readStack (fs.map RuntimeFrame.erase)

def Saved.applyTerm (k : Saved Op Val) (v : Val) := plug (ControlStack k.frames) (.ret v)

private theorem control_append (xs ys : List (RuntimeFrame Op Val)) :
    ControlStack (xs ++ ys) = ControlStack ys ++ ControlStack xs := by
  simp [ControlStack, readStack_append]

private theorem control_rebase (fs : List (RuntimeFrame Op Val)) (shift : Nat → Nat) :
    ControlStack (fs.map (RuntimeFrame.rebase shift)) = ControlStack fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have eq : (RuntimeFrame.erase (f.rebase shift)).read = f.erase.read := by
      cases f <;> rfl
    simpa [ControlStack, readStack, eq] using congrArg (· ++ f.erase.read) ih

/-- Save the actual runtime suffix, including the environments of suspended arms. -/
def save (fs : List (RuntimeFrame Op Val)) (ops : List Val) (c : Catch Op Val) : Saved Op Val :=
  ⟨(fs.drop c.outer.length).map (RuntimeFrame.rebase (· - c.bodyBase)), ops.drop c.bodyBase⟩

inductive Config (Op Val : Type) where
  | run (outer : List (RuntimeFrame Op Val)) (base : Nat) (scope : Scope Op Val)
      (operands : List Val) (code : Tm Op Val)
  | arm (outer : List (RuntimeFrame Op Val)) (base : Nat) (operands : List Val)
      (k : Saved Op Val) (code : Tm Op Val)
  | deliver (frames : List (RuntimeFrame Op Val)) (operands : List Val) (result : Val)

def Config.decode : Config Op Val → List (Frame Op Val) × Tm Op Val
  | .run outer _ scope _ code => (scope.delimiter ++ ControlStack outer, code)
  | .arm outer _ _ k code => (ControlStack outer, substK k.applyTerm code)
  | .deliver frames _ result => (ControlStack frames, .ret result)

private def dispatch (fs : List (RuntimeFrame Op Val)) (ops : List Val) (c : Catch Op Val)
    (o : Op) (v : Val) : Config Op Val :=
  .arm (fs.take c.outer.length) c.bodyBase (ops.take c.bodyBase) (save fs ops c) (c.arm o v)

private def enterCall (outer : List (RuntimeFrame Op Val)) (base : Nat) (ops : List Val)
    (k : Saved Op Val) (v : Val) (next : Val → Tm Op Val) : Config Op Val :=
  let caller := outer ++ [.arm base k.frames k.operands next]
  .deliver (caller ++ k.frames.map (RuntimeFrame.rebase (ops.length + ·))) (ops ++ k.operands ++ [v]) v

inductive InstrStep : Config Op Val → Config Op Val → Prop where
  | handle {outer base scope ops body r h a next} :
      InstrStep (.run outer base scope ops (.bind (.handle r h a body) next))
        (.run (outer ++ [.code ⟨base, next, scope⟩]) ops.length (.body r h a) ops body)
  | perform {outer base scope ops o v next c}
      (hit : findCatch o ((outer ++ [.code ⟨base, next, scope⟩]).map RuntimeFrame.erase) = some c) :
      InstrStep (.run outer base scope ops (.bind (.perform o v) next))
        (dispatch (outer ++ [.code ⟨base, next, scope⟩]) ops c o v)
  | armPerform {outer base ops k o v next c}
      (hit : findCatch o ((outer ++ [.arm base k.frames k.operands next]).map RuntimeFrame.erase) = some c) :
      InstrStep (.arm outer base ops k (.bind (.perform o v) next))
        (dispatch (outer ++ [.arm base k.frames k.operands next]) ops c o v)
  | call {outer base ops k v next} :
      InstrStep (.arm outer base ops k (.bind (.resume v) next)) (enterCall outer base ops k v next)
  | unhandle {outer base ops r h a v} :
      InstrStep (.run outer base (.body r h a) ops (.ret v)) (.run outer base .ordinary ops (r v))
  | ret {outer base ops v} :
      InstrStep (.run outer base .ordinary ops (.ret v)) (.deliver outer (ops.take base ++ [v]) v)
  | armRet {outer base ops k v} :
      InstrStep (.arm outer base ops k (.ret v)) (.deliver outer (ops.take base ++ [v]) v)
  | deliver {outer f ops v} :
      InstrStep (.deliver (outer ++ [.code f]) (ops ++ [v]) v) (.run outer f.base f.scope ops (f.code v))
  | deliverArm {outer base saved kept next ops v} :
      InstrStep (.deliver (outer ++ [.arm base saved kept next]) (ops ++ [v]) v)
        (.arm outer base ops ⟨saved, kept⟩ (next v))

private theorem pause_code (outer : List (RuntimeFrame Op Val)) (f : Suspended Op Val) :
    ControlStack (outer ++ [.code f]) = .bindF f.code :: f.scope.delimiter ++ ControlStack outer := by
  rw [control_append]
  obtain ⟨b, k, scope⟩ := f
  cases scope <;> rfl

private theorem pause_arm (outer : List (RuntimeFrame Op Val)) (b : Nat) (k : Saved Op Val)
    (next : Val → Tm Op Val) :
    ControlStack (outer ++ [.arm b k.frames k.operands next]) =
      .bindF (fun v => substK k.applyTerm (next v)) :: ControlStack outer := by
  rw [control_append]
  simp [ControlStack, readStack, RuntimeFrame.erase, Suspended.read, eraseFrames_eq]
  rfl

private theorem dispatch_step {o : Op} {v : Val} {fs : List (RuntimeFrame Op Val)} {ops : List Val}
    {c : Catch Op Val} (hit : findCatch o (fs.map RuntimeFrame.erase) = some c) :
    Step (ControlStack fs, .perform o v) (dispatch fs ops c o v).decode := by
  have split := (findCatch_spec hit).1
  have taken : (fs.take c.outer.length).map RuntimeFrame.erase = c.outer := by
    rw [List.map_take, split]; simp
  have dropped : (fs.drop c.outer.length).map RuntimeFrame.erase = c.saved := by
    rw [List.map_drop, split]; simp
  have k : (save fs ops c).applyTerm = fun v => plug (readStack c.saved) (.ret v) := by
    funext v
    dsimp only [Saved.applyTerm, save]
    rw [control_rebase]
    simp only [ControlStack, dropped]
  simpa only [dispatch, Config.decode, k, ControlStack, taken] using perform_simulates (v := v) hit

theorem InstrStep.simulates {c d : Config Op Val} (h : InstrStep c d) :
    Steps c.decode d.decode := by
  cases h with
  | handle =>
    simp only [Config.decode, pause_code, Scope.delimiter, List.cons_append, List.nil_append]
    exact .step .bind (.step .handle .refl)
  | @perform outer base scope ops o v next c hit =>
    apply Steps.step Step.bind
    have op := dispatch_step (v := v) (ops := ops) hit
    rw [pause_code] at op
    exact .step op .refl
  | @armPerform outer base ops k o v next c hit =>
    apply Steps.step Step.bind
    have op := dispatch_step (v := v) (ops := ops) hit
    rw [pause_arm outer base k next] at op
    exact .step op .refl
  | @call outer base ops k v next =>
    simp only [enterCall, Config.decode, substK]
    rw [control_append, control_rebase, pause_arm outer base k next]
    exact .step .bind (enter_plug _ _ _)
  | unhandle => exact .step .ret_handle .refl
  | ret | armRet => exact .refl
  | deliver =>
    simp only [Config.decode, pause_code]
    exact .step .ret_bind .refl
  | @deliverArm outer base saved kept next ops v =>
    simp only [Config.decode]
    rw [pause_arm outer base ⟨saved, kept⟩ next]
    exact .step .ret_bind .refl

inductive Run : Config Op Val → Config Op Val → Prop where
  | done (c) : Run c c
  | next {c d e} : InstrStep c d → Run d e → Run c e

theorem Run.simulates {c d : Config Op Val} (run : Run c d) : Steps c.decode d.decode := by
  induction run with
  | done => exact .refl
  | next step _ ih => exact steps_trans step.simulates ih

/-- A returning instruction sequence has the value of the corresponding
handler tree. The focused code starts in the root frame with an empty
operand stack and returns its sole result to an empty caller vector. -/
theorem Run.adequate {κ : Val → Tree Op Val} {t : Tm Op Val} {T : Tree Op Val} {v : Val}
    (den : Den κ t T) (trace : Run (.run [] 0 .ordinary [] t) (.deliver [] [v] v)) :
    T = .pure v := by
  exact Handlers.adequate trace.simulates den

/-- Each operation receives the previous resumption's argument. -/
def performChain : List Op → Val → Tm Op Val
  | [], v => .ret v
  | o :: tail, v => .bind (.perform o v) (performChain tail)

/-- An arm may return immediately or resume and choose its next action from
the value delivered by that call. -/
inductive ArmPlan (Val : Type) where
  | done (v : Val)
  | call (v : Val) (next : Val → ArmPlan Val)

def ArmPlan.code : ArmPlan Val → Tm Op Val
  | .done v => .ret v
  | .call v next => .bind (.resume v) (fun x => (next x).code)

def ArmPlan.eval (resume : Val → Val) : ArmPlan Val → Val
  | .done v => v
  | .call v next => (next (resume v)).eval resume

def foldChain (finish : Val → Val) (arm : Op → Val → ArmPlan Val) : List Op → Val → Val
  | [], v => finish v
  | o :: tail, v => (arm o v).eval (foldChain finish arm tail)

private theorem Run.trans {c d e : Config Op Val} (first : Run c d) (last : Run d e) : Run c e := by
  induction first with
  | done => exact last
  | next step _ ih => exact .next step (ih last)

private theorem run_armPlan (scope : Scope Op Val) (body : Val → Tm Op Val)
    (resume : Val → Val) (ops : List Val)
    (replay : ∀ v caller, Run (.run caller ops.length scope ops (body v))
      (.deliver caller (ops ++ [resume v]) (resume v)))
    (outer : List (RuntimeFrame Op Val)) (plan : ArmPlan Val) :
    let k : Saved Op Val := ⟨[.code ⟨0, body, scope⟩], []⟩
    Run (.arm outer ops.length ops k plan.code)
      (.deliver outer (ops ++ [plan.eval resume]) (plan.eval resume)) := by
  induction plan with
  | done v =>
    apply Run.next InstrStep.armRet
    simp [ArmPlan.eval, Run.done]
  | call v next ih =>
    let k : Saved Op Val := ⟨[.code ⟨0, body, scope⟩], []⟩
    let caller := outer ++ [.arm ops.length k.frames k.operands (fun x => (next x).code)]
    apply Run.next InstrStep.call
    have delivered := InstrStep.deliver (outer := caller) (f := ⟨ops.length, body, scope⟩)
      (ops := ops) (v := v)
    apply Run.next (by simpa [enterCall, caller, k, RuntimeFrame.rebase] using delivered)
    apply Run.trans (replay v caller)
    apply Run.next (InstrStep.deliverArm (outer := outer) (ops := ops))
    exact ih (resume v)

/-- The instruction trace of a chain of operations realizes the fold for
any finite, result-dependent arm plan. Each call replays the entire tail
under the handler. Returning preserves the operand prefix and caller vector. -/
theorem run_performChain (finish : Val → Val) (arm : Op → Val → ArmPlan Val)
    (events : List Op) (v : Val) (outer : List (RuntimeFrame Op Val)) (ops : List Val) :
    let result := foldChain finish arm events v
    Run (.run outer ops.length (.body (fun x => .ret (finish x)) (fun _ => true)
        (fun o x => (arm o x).code)) ops (performChain events v))
      (.deliver outer (ops ++ [result]) result) := by
  induction events generalizing outer v with
  | nil =>
    apply Run.next InstrStep.unhandle
    simpa [foldChain] using Run.next (InstrStep.ret (outer := outer) (ops := ops) (base := ops.length)
      (v := finish v)) (.done _)
  | cons o tail ih =>
    let scope : Scope Op Val := .body (fun x => .ret (finish x)) (fun _ => true)
      (fun op x => (arm op x).code)
    let f : Suspended Op Val := ⟨ops.length, performChain tail, scope⟩
    let c : Catch Op Val := ⟨outer.map RuntimeFrame.erase, ops.length, performChain tail,
      fun x => .ret (finish x), fun _ => true, fun op x => (arm op x).code, []⟩
    have hit : findCatch o ((outer ++ [RuntimeFrame.code f]).map RuntimeFrame.erase) = some c := by
      simp [findCatch, search, f, scope, c, RuntimeFrame.erase]
    apply Run.next (InstrStep.perform (v := v) (ops := ops) hit)
    simpa [dispatch, save, c, RuntimeFrame.rebase, foldChain] using
      run_armPlan scope (performChain tail) (foldChain finish arm tail) ops ih outer (arm o v)

/-- A resumed operation executes the rest of the body, the return clause,
the arm's remaining code and the outer caller in that order. -/
example :
    let t : Tm Unit Nat := .bind (.handle (fun n => .ret (n * 10 + 2)) (fun _ => true)
      (fun _ n => .bind (.resume n) (fun x => .ret (x * 10 + 3)))
      (.bind (.perform () 0) (fun x => .ret (x * 10 + 1)))) (fun x => .ret (x * 10 + 4))
    Run (.run [] 0 .ordinary [] t) (.deliver [] [1234] 1234) := by
  dsimp only
  apply Run.next InstrStep.handle
  apply Run.next (InstrStep.perform (by rfl))
  apply Run.next InstrStep.call
  apply Run.next (InstrStep.deliver (ops := []) (v := 0) (outer := [_, _]))
  apply Run.next InstrStep.unhandle
  apply Run.next InstrStep.ret
  apply Run.next (InstrStep.deliverArm (ops := []) (v := 12) (outer := [_]))
  apply Run.next InstrStep.armRet
  apply Run.next (InstrStep.deliver (ops := []) (v := 123) (outer := []))
  apply Run.next InstrStep.ret
  exact .done _

/-- Each call reinstalls the same captured body; both body returns go back
to the arm. The outer caller receives only the arm's final value. -/
example :
    let t : Tm Unit Nat := .bind (.handle (fun n => .ret (n * 10 + 2)) (fun _ => true)
      (fun _ n => .bind (.resume n) (fun x => .bind (.resume x) (fun y => .ret (y * 10 + 3))))
      (.bind (.perform () 0) (fun x => .ret (x * 10 + 1)))) (fun x => .ret (x * 10 + 4))
    Run (.run [] 0 .ordinary [] t) (.deliver [] [121234] 121234) := by
  dsimp only
  apply Run.next InstrStep.handle
  apply Run.next (InstrStep.perform (by rfl))
  apply Run.next InstrStep.call
  apply Run.next (InstrStep.deliver (ops := []) (v := 0) (outer := [_, _]))
  apply Run.next InstrStep.unhandle
  apply Run.next InstrStep.ret
  apply Run.next (InstrStep.deliverArm (ops := []) (v := 12) (outer := [_]))
  apply Run.next InstrStep.call
  apply Run.next (InstrStep.deliver (ops := []) (v := 12) (outer := [_, _]))
  apply Run.next InstrStep.unhandle
  apply Run.next InstrStep.ret
  apply Run.next (InstrStep.deliverArm (ops := []) (v := 1212) (outer := [_]))
  apply Run.next InstrStep.armRet
  apply Run.next (InstrStep.deliver (ops := []) (v := 12123) (outer := []))
  apply Run.next InstrStep.ret
  exact .done _

end Proto.Handlers.VM
