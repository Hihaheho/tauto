import Proto.Nib.Safety

/-!
# A term of empty row is not captured part-way

A handler captures the frames between it and a `perform` it answers
(`Step.capture`), and none of them answers that operation. A term whose row
is empty answers every operation it performs itself, so while it runs no
handler around it captures its frames: what it has taken apart is not seen
by an arm, and is not held by a continuation.

* `empty_row_answered`: a `perform` that a run of a term of empty row waits
  on has a handler for it among the term's own frames.
* `empty_row_not_captured`: so the frames a handler captures never reach
  into a running term of empty row.

Both hold under any variables and places. That the term stops is `halts`,
for a closed program.
-/

namespace Proto.Nib

/-- A `perform` that a run of a term of empty row waits on is answered by a
handler among the term's own frames. -/
theorem empty_row_answered {sg} (hb : Builtins sg) (hsig : SigOk sg) (hd : DefsOk sg)
    {Γ t X} {E : List Frame} {e : Eff} {vs : List Tm} (ht : HasType sg Γ t X [])
    (hs : Steps sg t (plug E (.perform e vs))) (hv : ∀ v ∈ vs, Value v) :
    ∃ F ∈ E, Frame.Handles e F := by
  apply Classical.byContradiction
  intro hno
  have hm := plug_perform_mem hb hv E (fun F hF hh => hno ⟨F, hF, hh⟩)
    (preservation_steps hb hsig hd hs ht)
  cases hm

/-- The frames `Eo ++ Ei` that a handler of `e` would capture
(`Step.capture`) do not reach into a running term of empty row: with `Ei`
the frames of that term around the `perform`, one of them answers `e`. -/
theorem empty_row_not_captured {sg} (hb : Builtins sg) (hsig : SigOk sg) (hd : DefsOk sg)
    {Γ t X} {Ei : List Frame} {e : Eff} {vs : List Tm} (ht : HasType sg Γ t X [])
    (hs : Steps sg t (plug Ei (.perform e vs))) (hv : ∀ v ∈ vs, Value v) (Eo : List Frame) :
    ¬ ∀ F ∈ Eo ++ Ei, ¬ Frame.Handles e F := by
  intro hno
  obtain ⟨F, hF, hh⟩ := empty_row_answered hb hsig hd ht hs hv
  exact hno F (List.mem_append_right _ hF) hh

end Proto.Nib
