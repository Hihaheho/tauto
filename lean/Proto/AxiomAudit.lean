import Proto

/-!
# Axiom audit

Prints the axioms each main theorem depends on. Every line should list only
`propext`, `Classical.choice` and `Quot.sound` (or none); a `sorryAx` or any
other axiom means the claim in `lean/README.md` does not hold. This file is not
part of the default `lake build` target; run it after the build with

    lake env lean Proto/AxiomAudit.lean
-/

-- Kernel
#print axioms Proto.Kernel.subject_reduction
#print axioms Proto.Kernel.runHead_complete
#print axioms Proto.Kernel.conv_iff_reds_nf
#print axioms Proto.Kernel.typed_normal_form
#print axioms Proto.Kernel.typedP_sn
#print axioms Proto.Kernel.consistent_pred
#print axioms Proto.Kernel.consistent_of_sn
#print axioms Proto.Kernel.NatBody.check_iff
#print axioms Proto.Kernel.Bi.lambdaAppBoundary
#print axioms Proto.Kernel.discardedArgumentIff
#print axioms Proto.Kernel.Bi.polyIdFormation
#print axioms Proto.Kernel.Bi.noInferLambdaApp
#print axioms Proto.Kernel.bi_complete
#print axioms Proto.Kernel.consistent_quot_sound
#print axioms Proto.Kernel.NatCompare.eqShortcut
#print axioms Proto.Kernel.NatCompare.ltShortcut
-- Nib
#print axioms Proto.Nib.type_safety
#print axioms Proto.Nib.preservation
#print axioms Proto.Nib.empty_row_answered
#print axioms Proto.Nib.empty_row_not_captured
#print axioms Proto.Nib.lin_preservation
#print axioms Proto.Nib.captured_noOwned
#print axioms Proto.Nib.captured_noLin
#print axioms Proto.Nib.init_step
#print axioms Proto.Nib.owned_unique
#print axioms Proto.Nib.move_twice_rejected
#print axioms Proto.Nib.linear_kept
#print axioms Proto.Nib.Tm.touch_subst
#print axioms Proto.Nib.Bc.subst_gen
#print axioms Proto.Nib.touch_mono
#print axioms Proto.Nib.bc_preservation
#print axioms Proto.Nib.bc_steps
#print axioms Proto.Nib.call_apart
#print axioms Proto.Nib.mut_args_distinct
#print axioms Proto.Nib.mut_shared_distinct
#print axioms Proto.Nib.two_mut_rejected
#print axioms Proto.Nib.two_mut_accepted
#print axioms Proto.Nib.call_heap_adequate
#print axioms Proto.Nib.halts
#print axioms Proto.Nib.Strat.of_names
#print axioms Proto.Nib.halts_of_strat
#print axioms Proto.Nib.Strat.not_self_param
-- Core renaming and effect identity
#print axioms Proto.Core.ren_ren
#print axioms Proto.Core.Step.next
#print axioms Proto.Core.next_is_step
#print axioms Proto.Core.stopped_runs_agree
#print axioms Proto.Core.runFor_typed
#print axioms Proto.Core.stopped_iff_value
#print axioms Proto.row_union_congr
-- State handlers
#print axioms Proto.Handlers.Tree.runStore_bind
#print axioms Proto.Handlers.Tree.runStore_relocate
#print axioms Proto.Handlers.Tree.runStore_frame
#print axioms Proto.Handlers.VM.Run.simulates
#print axioms Proto.Handlers.VM.Run.adequate
#print axioms Proto.Handlers.VM.run_performChain
#print axioms Proto.Handlers.VM.return_rebased
-- Search and collection
#print axioms Proto.SearchMachine.finished_iff
#print axioms Proto.SearchMachine.runBudget_complete
#print axioms Proto.SearchMachine.resume_runBudget
#print axioms Proto.Collect.drain_reach_iff
-- Ownership analysis
#print axioms Analysis.analysis_sound
#print axioms Proto.Nib.capture_store_acyclic
-- Macros
#print axioms Proto.Macro.expandItems_call_bound
#print axioms Proto.Macro.plug_typing
#print axioms Proto.Nib.UseSpot.replaceReturn
#print axioms Proto.Nib.PartUse.appArg
#print axioms Proto.Nib.LinClause.replaceGuard
#print axioms Proto.Nib.UseSpot.replaceChecked
#print axioms Proto.Nib.PartUse.ofTyping
#print axioms Proto.Nib.PartUse.writeBorrow
#print axioms Proto.Nib.unitBranchArgument
#print axioms Proto.Nib.HandlerBody.replaceBody
#print axioms Proto.Nib.HandlerBody.replaceClause
#print axioms Proto.Nib.linearBranchSummary
-- A freeze ends at the last use
#print axioms Proto.Nib.sink_same
#print axioms Proto.Nib.float_ite_same
#print axioms Proto.Nib.move_let_same
#print axioms Proto.Nib.EffectLend.many_ok_shared
#print axioms Proto.Nib.Reborrow.Run.authority_origin
#print axioms Proto.Nib.Reborrow.Run.compatible_at_suspension
#print axioms Proto.Nib.Reborrow.checked_perform_shared
#print axioms Proto.Nib.Reborrow.held_operands_verdict
#print axioms Proto.Nib.Reborrow.held_argument_trace
#print axioms Proto.Nib.Inst.noBv_iff
#print axioms Proto.Nib.Inst.NoBv.comp
#print axioms Proto.Nib.Reborrow.dispatch_of_scan
#print axioms Proto.Nib.Reborrow.checked_dispatch_shared
#print axioms Proto.Nib.Reborrow.held_argument_delimiter
