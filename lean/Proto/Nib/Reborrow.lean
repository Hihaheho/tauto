/-!
# Named reborrows at a suspension

A binding slot records a holder and whether the borrow is mutable. A live
authority also identifies its root and field path. Within a captured scope
the binding checker keeps the parent's slot while a reborrow is active.
Execution replaces the parent authority by the child and restores it at scope
exit. Events in the two traces are matched in execution order.
-/

namespace Proto.Nib.Reborrow

structure Slot where
  holder : Nat
  mutable : Bool
  deriving DecidableEq

structure Authority where
  slot : Slot
  root : Nat
  path : List Nat

/-- The part of a body inside the capturing handler. A scope borrows the
named parent, runs its body, then continues outside the child binding. -/
inductive Code where
  | ret
  | use (holder : Nat) (rest : Code)
  | perform (many : Bool) (rest : Code)
  | scope (parent : Nat) (child : Slot) (suffix : List Nat) (body rest : Code)

/-- Evaluation of a mutable argument has bound a temporary slot. Later
arguments execute in its scope; the caller's continuation runs after the
callee returns the loan. -/
def Code.heldArgument (parent : Nat) (temporary : Nat) (suffix : List Nat)
    (later afterCall : Code) : Code :=
  .scope parent ⟨temporary, true⟩ suffix later afterCall

structure Event (α : Type) where
  many : Bool
  held : List α

/-- The binding walk sees modes and scope, independently of dynamic paths. -/
def scan (slots : List Slot) : Code → List (Event Slot)
  | .ret => []
  | .use _ rest => scan slots rest
  | .perform many rest => ⟨many, slots⟩ :: scan slots rest
  | .scope _ child _ body rest => scan (child :: slots) body ++ scan slots rest

def accepts (events : List (Event Slot)) : Bool :=
  events.all fun e => !e.many || e.held.all (fun s => !s.mutable)

/-- Only the active parent is replaced. The suspended parent and its
authority are restored before execution continues after the scope. -/
inductive Run : Code → List Authority → List Authority → List (Event Authority) → Prop where
  | ret : Run .ret outside live []
  | use (present : loan ∈ live) : Run rest outside live tail →
      Run (.use loan.slot.holder rest) outside live tail
  | perform : Run rest outside live tail →
      Run (.perform many rest) outside live (⟨many, live⟩ :: tail)
  | scope (p : Authority) (child : Slot) (suffix : List Nat)
      (fresh : ∀ loan ∈ outside ++ pre ++ p :: post, loan.slot.holder ≠ child.holder)
      (perm : child.mutable = true → p.slot.mutable = true)
      (inside : Run body outside (⟨child, p.root, p.path ++ suffix⟩ :: (pre ++ post)) inner)
      (after : Run rest outside (pre ++ p :: post) outer) :
      Run (.scope p.slot.holder child suffix body rest) outside (pre ++ p :: post) (inner ++ outer)
  | lendOuter (p : Authority) (child : Slot) (suffix : List Nat)
      (fresh : ∀ loan ∈ pre ++ p :: post ++ live, loan.slot.holder ≠ child.holder)
      (perm : child.mutable = true → p.slot.mutable = true)
      (inside : Run body (pre ++ post) (⟨child, p.root, p.path ++ suffix⟩ :: live) inner)
      (after : Run rest (pre ++ p :: post) live outer) :
      Run (.scope p.slot.holder child suffix body rest) (pre ++ p :: post) live (inner ++ outer)

/-- A reborrow keeps the root, may extend the path and cannot acquire write
permission from a shared parent. -/
def Authority.Derived (source held : Authority) : Prop :=
  held.root = source.root ∧ (∃ suffix, held.path = source.path ++ suffix) ∧
    (held.slot.mutable = true → source.slot.mutable = true)

private theorem run_invariant (run : Run code outside live events) (P : Authority → Prop)
    (childOk : ∀ (p : Authority) (child : Slot) (suffix : List Nat), P p →
      (child.mutable = true → p.slot.mutable = true) → P ⟨child, p.root, p.path ++ suffix⟩)
    (initial : ∀ loan ∈ outside ++ live, P loan) :
    ∀ event ∈ events, ∀ loan ∈ event.held, P loan := by
  induction run with
  | ret => simp
  | use _ _ ih => exact ih initial
  | perform _ ih =>
    intro event member loan active
    rcases List.mem_cons.mp member with rfl | later
    · exact initial loan (List.mem_append_right _ active)
    · exact ih initial event later loan active
  | scope p child suffix _ perm _ _ ihBody ihRest
  | lendOuter p child suffix _ perm _ _ ihBody ihRest =>
    intro event member loan active
    rcases List.mem_append.mp member with inner | outer
    · apply ihBody _ event inner loan active
      intro held present
      simp only [List.mem_append, List.mem_cons] at present initial
      have inherited := childOk p child suffix (initial p (by grind)) perm
      rcases present with _ | _
      all_goals grind
    · exact ihRest initial event outer loan active

/-- At every suspension, each held authority derives from a single initial
authority, including loans brought across a delimiter by nested reborrows. -/
theorem Run.authority_origin (run : Run code outside live events)
    (member : event ∈ events) (active : loan ∈ event.held) :
    ∃ source ∈ outside ++ live, source.Derived loan := by
  apply run_invariant run (fun held => ∃ source ∈ outside ++ live, source.Derived held) _ _
    event member loan active
  · intro p child suffix hp perm
    obtain ⟨source, mem, root, ⟨path, eq⟩, mutable⟩ := hp
    exact ⟨source, mem, root, ⟨path ++ suffix, by simp [eq]⟩, fun h => mutable (perm h)⟩
  · intro held present
    exact ⟨held, present, rfl, ⟨[], by simp⟩, id⟩

/-- Two authorities may cover a common field only if both are shared. -/
def Authority.Compatible (a b : Authority) : Prop :=
  ∀ path, a.root = b.root → a.path <+: path → b.path <+: path →
    a.slot.mutable = false ∧ b.slot.mutable = false

private theorem Authority.Compatible.symm (h : Authority.Compatible a b) : b.Compatible a :=
  fun path eq hb ha => (h path eq.symm ha hb).symm

private theorem Authority.Compatible.reborrow (h : Authority.Compatible p other)
    (perm : child.mutable = true → p.slot.mutable = true) (suffix : List Nat) :
    Authority.Compatible ⟨child, p.root, p.path ++ suffix⟩ other := by
  intro path same lhs rhs
  obtain ⟨shared, otherShared⟩ := h path same ((List.prefix_append _ suffix).trans lhs) rhs
  exact ⟨by cases hc : child.mutable <;> simp_all, otherShared⟩

/-- All authorities at a suspension can coexist if the entry authorities
can coexist. This includes shared reborrows of mutable parents and
reborrows from outside the capturing delimiter. -/
theorem Run.compatible_at_suspension (run : Run code outside live events)
    (initial : (outside ++ live).Pairwise Authority.Compatible) :
    ∀ event ∈ events, event.held.Pairwise Authority.Compatible := by
  induction run with
  | ret => simp
  | use _ _ ih => exact ih initial
  | perform _ ih =>
    intro event member
    rcases List.mem_cons.mp member with rfl | later
    · exact (List.pairwise_append.mp initial).2.1
    · exact ih initial event later
  | scope p child suffix _ perm _ _ ihBody ihRest
  | lendOuter p child suffix _ perm _ _ ihBody ihRest =>
    intro event member
    rcases List.mem_append.mp member with inner | outer
    · apply ihBody _ event inner
      simp only [List.pairwise_append, List.pairwise_cons, List.mem_append, List.mem_cons] at initial ⊢
      grind [Authority.Compatible.reborrow, Authority.Compatible.symm]
    · exact ihRest initial event outer

/-- Each dynamic event is paired with the checker's event at that point.
The checker may additionally retain a suspended parent. -/
def Covers (slots : List Slot) (live : List Authority) : Prop :=
  ∀ loan ∈ live, loan.slot ∈ slots

def EventCovers (static : Event Slot) (runtime : Event Authority) : Prop :=
  static.many = runtime.many ∧ Covers static.held runtime.held

inductive TraceCovers : List (Event Slot) → List (Event Authority) → Prop where
  | nil : TraceCovers [] []
  | cons : EventCovers s r → TraceCovers ss rs → TraceCovers (s :: ss) (r :: rs)

theorem TraceCovers.append (lhs : TraceCovers ss rs) (rhs : TraceCovers ss' rs') :
    TraceCovers (ss ++ ss') (rs ++ rs') := by
  induction lhs with
  | nil => exact rhs
  | cons rel _ ih => exact .cons rel ih

theorem run_covered {code outside live events} (run : Run code outside live events)
    (slots : List Slot) (cover : Covers slots live) :
    TraceCovers (scan slots code) events := by
  induction run generalizing slots with
  | ret => exact .nil
  | use _ _ ih => exact ih slots cover
  | perform _ ih => exact .cons ⟨rfl, cover⟩ (ih slots cover)
  | scope p child suffix _ _ _ _ ihBody ihRest =>
    apply TraceCovers.append
    · apply ihBody (child :: slots)
      intro loan member
      rcases List.mem_cons.mp member with rfl | hm
      · exact List.mem_cons_self
      · apply List.mem_cons_of_mem
        apply cover loan
        rcases List.mem_append.mp hm with hl | hr
        · exact List.mem_append_left _ hl
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hr)
    · exact ihRest slots cover

  | lendOuter p child suffix _ _ _ _ ihBody ihRest =>
    apply TraceCovers.append
    · apply ihBody (child :: slots)
      intro loan member
      rcases List.mem_cons.mp member with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (cover loan hm)
    · exact ihRest slots cover

private theorem covered_shared {static runtime} (matched : TraceCovers static runtime)
    (ok : accepts static = true) {event : Event Authority} (member : event ∈ runtime)
    (many : event.many = true) {loan : Authority} (active : loan ∈ event.held) :
    loan.slot.mutable = false := by
  induction matched with
  | nil => cases member
  | cons rel _ ih =>
    rw [accepts, List.all_cons, Bool.and_eq_true] at ok
    rcases List.mem_cons.mp member with rfl | later
    · obtain ⟨same, covers⟩ := rel
      have allShared := ok.1
      simp only [same, many, Bool.not_true, Bool.false_or] at allShared
      simpa using List.all_eq_true.mp allShared _ (covers loan active)
    · exact ih ok.2 later

private theorem scan_held (slots operands : List Slot) (code : Code) :
    scan (slots ++ operands) code =
      (scan slots code).map (fun e => ⟨e.many, e.held ++ operands⟩) := by
  induction code generalizing slots with
  | ret => rfl
  | use _ _ ih => exact ih slots
  | perform _ _ ih => simp [scan, ih]
  | scope _ child _ _ _ ih ir =>
    rw [scan, scan, List.map_append, ← ir slots, ← ih (child :: slots)]
    rfl

private theorem TraceCovers.anyMany (h : TraceCovers static runtime) :
    static.any (·.many) = runtime.any (·.many) := by
  induction h with
  | nil => rfl
  | cons pair _ ih => simp [pair.1, ih]

/-- Exactly when retaining earlier operands affects the check for the
remaining operand evaluations, including events under further reborrows.
The slots of an earlier operand remain held even while its parent authority
is suspended. -/
theorem held_operands_verdict {code outside live events} (run : Run code outside live events)
    (slots operands : List Slot) (cover : Covers (slots ++ operands) live) :
    accepts (scan (slots ++ operands) code) =
      (accepts (scan slots code) && (!events.any (·.many) || operands.all (fun s => !s.mutable))) := by
  have modes := (run_covered run _ cover).anyMany
  rw [scan_held] at modes ⊢
  simp only [List.any_map, Function.comp_def] at modes
  rw [← modes]
  generalize scan slots code = trace
  induction trace with
  | nil => simp [accepts]
  | cons event rest ih =>
    simp only [List.map_cons, accepts, List.all_cons, List.all_append, List.any_cons] at ih ⊢
    revert ih
    cases event.many <;> cases event.held.all (fun s => !s.mutable) <;>
      cases operands.all (fun s => !s.mutable) <;> cases rest.any (·.many) <;> simp

/-- The body excludes outer places used solely to form a reborrow; the
return arm includes those names. Local child slots are still counted from
acquisition through the end of their scope. -/
def freeHolders (borrowRoots : Bool) : Code → List Nat
  | .ret => []
  | .use x rest => x :: freeHolders borrowRoots rest
  | .perform _ rest => freeHolders borrowRoots rest
  | .scope p child _ body rest =>
    (if borrowRoots then [p] else []) ++
      (freeHolders borrowRoots body).filter (· != child.holder) ++ freeHolders borrowRoots rest

/-- An outer holder retained by a body or return arm. A root merely lent by
the body is available for a fresh reborrow without being copied itself. -/
inductive Uses (borrowRoots : Bool) : Code → Nat → Prop where
  | here : Uses borrowRoots (.use x rest) x
  | use : Uses borrowRoots rest x → Uses borrowRoots (.use y rest) x
  | perform : Uses borrowRoots rest x → Uses borrowRoots (.perform q rest) x
  | parent : borrowRoots = true → Uses borrowRoots (.scope p child suffix body rest) p
  | inside : x ≠ child.holder → Uses borrowRoots body x →
      Uses borrowRoots (.scope p child suffix body rest) x
  | after : Uses borrowRoots rest x → Uses borrowRoots (.scope p child suffix body rest) x

theorem Uses.mem_free (use_ : Uses q c x) : x ∈ freeHolders q c := by
  induction use_ with
  | here => simp [freeHolders]
  | parent q => simp [freeHolders, q]
  | use _ ih => simp [freeHolders, ih]
  | perform _ ih => exact ih
  | inside ne _ ih => simp [freeHolders, ne, ih]
  | after _ ih => simp [freeHolders, ih]

def capturedSlots (outer : List Slot) (body returnArm : Code) : List Slot :=
  outer.filter fun s => (freeHolders false body ++ freeHolders true returnArm).contains s.holder

def Retained (body returnArm : Code) (s : Slot) : Prop :=
  Uses false body s.holder ∨ Uses true returnArm s.holder

/-- The caller supplies addresses independently of the binding modes. -/
def authorityAt (address : Nat → Nat × List Nat) (slot : Slot) : Authority :=
  ⟨slot, (address slot.holder).1, (address slot.holder).2⟩

noncomputable def capture (outer : List Slot) (address : Nat → Nat × List Nat)
    (body returnArm : Code) : List Authority := by
  classical
  exact (outer.filter (fun s => decide (Retained body returnArm s))).map (authorityAt address)

noncomputable def outsideCapture (outer : List Slot) (address : Nat → Nat × List Nat)
    (body returnArm : Code) : List Authority := by
  classical
  exact (outer.filter (fun s => decide (¬Retained body returnArm s))).map (authorityAt address)

theorem capture_covered (outer : List Slot) (address : Nat → Nat × List Nat) (body returnArm : Code) :
    Covers (capturedSlots outer body returnArm) (capture outer address body returnArm) := by
  classical
  intro loan member
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp member
  obtain ⟨bound, used⟩ := List.mem_filter.mp hs
  apply List.mem_filter.mpr
  refine ⟨bound, ?_⟩
  rcases of_decide_eq_true used with h | h <;> simp [authorityAt, h.mem_free]

/-- An accepted handler body cannot suspend with an active mutable reborrow
at a multi-shot operation, including when the holder comes from outside the
handler. The capture and slot scan run independently. -/
theorem checked_perform_shared {body returnArm outer address events}
    (run : Run body (outsideCapture outer address body returnArm)
      (capture outer address body returnArm) events)
    (ok : accepts (scan (capturedSlots outer body returnArm) body) = true)
    {event : Event Authority} (member : event ∈ events) (many : event.many = true)
    {loan : Authority} (active : loan ∈ event.held) : loan.slot.mutable = false :=
  covered_shared (run_covered run _ (capture_covered outer address body returnArm)) ok member many active

/-- A field reborrow is the only active authority at the first operation;
the second sees the restored parent. Only the many-shot first operation
fails the binding scan. -/
theorem field_reborrow_trace (many : Bool) :
    let parent : Authority := ⟨⟨0, true⟩, 3, []⟩
    let child : Authority := ⟨⟨1, true⟩, 3, [2]⟩
    let code := Code.scope 0 child.slot [2] (.perform many (.use 1 .ret))
      (.perform false (.use 0 .ret))
    Run code [] (capture [parent.slot] (fun _ => (3, [])) code .ret)
      [⟨many, [child]⟩, ⟨false, [parent]⟩] ∧
      accepts (scan (capturedSlots [parent.slot] code .ret) code) = !many := by
  intro parent child code
  have used : Uses false code parent.slot.holder := .after (.perform .here)
  have entered : capture [parent.slot] (fun _ => (3, [])) code .ret = [parent] := by
    classical
    simp [capture, Retained, used, parent, authorityAt]
  rw [entered]
  constructor
  · apply Run.scope (pre := []) (post := []) (inner := [⟨many, [child]⟩])
      (outer := [⟨false, [parent]⟩]) parent child.slot [2]
    · simp [parent, child]
    · simp [parent]
    · exact .perform (.use (List.mem_cons_self (a := child)) .ret)
    · exact .perform (.use (List.mem_cons_self (a := parent)) .ret)
  · cases many <;> rfl

/-- The body only reborrows the outer parent, so the handler captures no
outer slot. Its evaluated operand is nevertheless active during the second
argument and makes a multi-shot suspension invalid. -/
theorem held_argument_trace (many : Bool) :
    let parent : Authority := ⟨⟨0, true⟩, 3, [2]⟩
    let temporary : Authority := ⟨⟨1, true⟩, 3, [2]⟩
    let code := Code.heldArgument 0 1 [] (.perform many .ret) .ret
    Run code (outsideCapture [parent.slot] (fun _ => (3, [2])) code .ret)
      (capture [parent.slot] (fun _ => (3, [2])) code .ret) [⟨many, [temporary]⟩] ∧
      accepts (scan (capturedSlots [parent.slot] code .ret) code) = !many := by
  intro parent temporary code
  have outside : ¬Retained code .ret parent.slot := by
    rintro (h | h)
    · have := h.mem_free
      simp [code, Code.heldArgument, freeHolders] at this
    · cases h
  classical
  simp only [outsideCapture, capture, List.filter_cons, outside, decide_true, decide_false,
    Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.map_nil, List.map_cons, not_false_eq_true]
  constructor
  · apply Run.lendOuter (pre := []) (post := []) (live := []) (inner := [⟨many, [temporary]⟩])
      (outer := []) parent temporary.slot []
    · simp [parent, temporary]
    · simp [parent]
    · exact .perform .ret
    · exact .ret
  · cases many <;> rfl

/-- Frames are ordered from the suspension toward the caller. Each frame
owns the operands held since its delimiter; only the answering delimiter
contributes its captures from outside that frame. -/
structure HandlerFrame (α : Type) where
  answers : List Nat
  locals : List α
  captures : List α

/-- The binding checker stops at the nearest answering delimiter. -/
def scannedAt (op : Nat) : List (HandlerFrame Slot) → Option (List Slot)
  | [] => none
  | frame :: rest =>
    if frame.answers.contains op then some (frame.locals ++ frame.captures)
    else (scannedAt op rest).map (frame.locals ++ ·)

/-- Runtime dispatch retains the intervening frames' local authorities. -/
inductive Dispatch (op : Nat) : List (HandlerFrame Authority) → List Authority → Prop where
  | answer (hit : op ∈ frame.answers) :
      Dispatch op (frame :: rest) (frame.locals ++ frame.captures)
  | forward (miss : op ∉ frame.answers) (outer : Dispatch op rest held) :
      Dispatch op (frame :: rest) (frame.locals ++ held)

/-- The nearest answering handler determines the captured authorities uniquely. -/
theorem Dispatch.deterministic (first : Dispatch op frames captured)
    (second : Dispatch op frames other) : captured = other := by
  induction first generalizing other with
  | answer hit =>
    cases second with
    | answer => rfl
    | forward miss _ => exact False.elim (miss hit)
  | forward miss _ ih =>
    cases second with
    | answer hit => exact False.elim (miss hit)
    | forward _ outer => rw [ih outer]

def FrameCovers (s : HandlerFrame Slot) (r : HandlerFrame Authority) : Prop :=
  s.answers = r.answers ∧ Covers s.locals r.locals ∧ Covers s.captures r.captures

inductive FramesCover : List (HandlerFrame Slot) → List (HandlerFrame Authority) → Prop where
  | nil : FramesCover [] []
  | cons : FrameCovers s r → FramesCover ss rs → FramesCover (s :: ss) (r :: rs)

/-- At a delimiter, lexical uses supply the captures and the active binding
scope supplies the locals. Addresses do not participate in the scan. -/
theorem frame_covered (ops : List Nat) (outer slots : List Slot) (address : Nat → Nat × List Nat)
    (body returnArm : Code) (live : List Authority) (locals : Covers slots live) :
    FrameCovers ⟨ops, slots, capturedSlots outer body returnArm⟩
      ⟨ops, live, capture outer address body returnArm⟩ :=
  ⟨rfl, locals, capture_covered outer address body returnArm⟩

private theorem Covers.append (a : Covers slots live) (b : Covers slots' live') :
    Covers (slots ++ slots') (live ++ live') := by
  intro loan member
  rcases List.mem_append.mp member with h | h
  · exact List.mem_append_left _ (a loan h)
  · exact List.mem_append_right _ (b loan h)

/-- For any number of skipped handlers, the checker finds the same
delimiter as dispatch and covers every authority in the captured prefix. -/
theorem dispatch_covered (dispatch : Dispatch op runtime held)
    (frames : FramesCover static runtime) :
    ∃ slots, scannedAt op static = some slots ∧ Covers slots held := by
  induction dispatch generalizing static with
  | answer hit =>
    cases frames with
    | cons frame _ =>
      obtain ⟨same, locals, captures⟩ := frame
      exact ⟨_, by simp [scannedAt, same, hit], locals.append captures⟩
  | forward miss _ ih =>
    cases frames with
    | cons frame tail =>
      obtain ⟨same, locals, _⟩ := frame
      obtain ⟨slots, found, covers⟩ := ih tail
      exact ⟨_, by simp [scannedAt, same, miss, found], locals.append covers⟩

/-- A successful scan always has a runtime delimiter, even when intervening
frames retain static slots whose authorities are suspended. -/
theorem dispatch_of_scan (frames : FramesCover static runtime)
    (found : scannedAt op static = some slots) :
    ∃ held, Dispatch op runtime held ∧ Covers slots held := by
  induction frames generalizing slots with
  | nil => simp [scannedAt] at found
  | @cons s r ss rs frame _ ih =>
    obtain ⟨same, locals, captures⟩ := frame
    by_cases hit : op ∈ r.answers
    · simp [scannedAt, same, hit] at found
      subst slots
      exact ⟨_, .answer hit, locals.append captures⟩
    · cases outer : scannedAt op ss with
      | none => simp [scannedAt, same, hit, outer] at found
      | some tail =>
        simp [scannedAt, same, hit, outer] at found
        subst slots
        obtain ⟨held, dispatch, covered⟩ := ih outer
        exact ⟨_, .forward hit dispatch, locals.append covered⟩

theorem checked_dispatch_shared (dispatch : Dispatch op runtime held)
    (frames : FramesCover static runtime)
    (found : scannedAt op static = some slots)
    (ok : accepts [⟨true, slots⟩] = true) {loan : Authority} (active : loan ∈ held) :
    loan.slot.mutable = false := by
  obtain ⟨seen, eq, covers⟩ := dispatch_covered dispatch frames
  rw [found] at eq
  cases eq
  exact covered_shared (runtime := [⟨true, held⟩]) (.cons ⟨rfl, covers⟩ .nil) ok
    (event := ⟨true, held⟩) List.mem_cons_self rfl active

/-- A mutable operand evaluated before entering an inner handler is in
the outer frame. An inner answer excludes it; forwarding the operation
to the outer handler retains it. -/
theorem held_argument_delimiter (op : Nat) (innerOps : List Nat) (loan : Authority)
    (mutableSlot : loan.slot.mutable = true) (callers : List (HandlerFrame Authority)) :
    let inner : HandlerFrame Authority := ⟨innerOps, [], []⟩
    let outer : HandlerFrame Authority := ⟨[op], [loan], []⟩
    let static : List (HandlerFrame Slot) := [⟨innerOps, [], []⟩, ⟨[op], [loan.slot], []⟩]
    (if op ∈ innerOps then Dispatch op (inner :: outer :: callers) []
      else Dispatch op (inner :: outer :: callers) [loan]) ∧
    (scannedAt op static).map (fun held => accepts [⟨true, held⟩]) = some (innerOps.contains op) := by
  intro inner outer static
  by_cases hit : op ∈ innerOps
  · simp [hit, static, scannedAt, accepts]
    exact Dispatch.answer (frame := inner) hit
  · simp [hit, static, scannedAt, accepts, mutableSlot]
    exact Dispatch.forward (frame := inner) hit (Dispatch.answer (frame := outer) (by simp [outer]))

end Proto.Nib.Reborrow
