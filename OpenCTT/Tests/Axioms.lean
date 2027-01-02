/-
Complete axiom census for the theory and example modules under `OpenCTT/`:
`#print axioms` for every exported top-level declaration of those 37 modules.
The refinement-only census is in `OpenCTT/Refinement/Axioms.lean`; the
bridge census is in `bridge/OpenCTTBridge/Tests/Axioms.lean`.
-/

import OpenCTT.Core.Realisation
import OpenCTT.Core.Support
import OpenCTT.Core.Extension
import OpenCTT.Interactive.GreatestFixpoint
import OpenCTT.Interactive.Machine
import OpenCTT.Interactive.Behaviour
import OpenCTT.Interactive.Bisimulation
import OpenCTT.Interactive.Factorisation
import OpenCTT.Interactive.Model
import OpenCTT.Interactive.Representation
import OpenCTT.Refinement.Specification
import OpenCTT.Refinement.InclusionLaws
import OpenCTT.Refinement.Preorder
import OpenCTT.Resources.Server
import OpenCTT.Resources.Cell
import OpenCTT.Resources.Rejections
import OpenCTT.Resources.Client
import OpenCTT.Resources.Third
import OpenCTT.Linking.Network
import OpenCTT.Linking.Progress
import OpenCTT.Linking.Composition
import OpenCTT.Concurrency.Interference
import OpenCTT.Concurrency.Opening
import OpenCTT.Concurrency.SharedQueue
import OpenCTT.Concurrency.Cell
import OpenCTT.Concurrency.Assessment
import OpenCTT.Examples.Booleans
import OpenCTT.Examples.ModelExample
import OpenCTT.Examples.Queue
import OpenCTT.Examples.Interactive
import OpenCTT.Examples.Refinement
import OpenCTT.Examples.CellServer
import OpenCTT.Examples.CellClient
import OpenCTT.Examples.CellRejections
import OpenCTT.Examples.CellThird
import OpenCTT.Examples.Linking
import OpenCTT.Examples.Concurrency

#print axioms OpenCTT.Model
#print axioms OpenCTT.Same
#print axioms OpenCTT.Supports
#print axioms OpenCTT.ProgramSupported
#print axioms OpenCTT.same_iff_realises
#print axioms OpenCTT.same_symm
#print axioms OpenCTT.same_trans
#print axioms OpenCTT.same_self_iff_programSupported
#print axioms OpenCTT.PER
#print axioms OpenCTT.PER.Mem
#print axioms OpenCTT.Tagged
#print axioms OpenCTT.taggedRel
#print axioms OpenCTT.taggedRel_iff_same
#print axioms OpenCTT.taggedPER
#print axioms OpenCTT.taggedPER_mem_iff
#print axioms OpenCTT.taggedPER_mem_at_iff
#print axioms OpenCTT.TaggedAdmitted
#print axioms OpenCTT.taggedQuotRel
#print axioms OpenCTT.TaggedQuotient
#print axioms OpenCTT.admittedBehaviour
#print axioms OpenCTT.admittedBehaviour_spec
#print axioms OpenCTT.admittedBehaviour_eq_of_rel
#print axioms OpenCTT.taggedQuotientToCarrier
#print axioms OpenCTT.taggedQuotientToCarrier_mk
#print axioms OpenCTT.taggedQuotientToCarrier_injective
#print axioms OpenCTT.exists_tagged_realises_of_quotient
#print axioms OpenCTT.exists_quotient_of_tagged_realises
#print axioms OpenCTT.mem_range_iff
#print axioms OpenCTT.taggedSupports_iff
#print axioms OpenCTT.mem_range_iff_exists_supports
#print axioms OpenCTT.UniquenessFailure.NonFunctionalModel
#print axioms OpenCTT.UniquenessFailure.weakSame
#print axioms OpenCTT.UniquenessFailure.leftModel
#print axioms OpenCTT.UniquenessFailure.middleModel
#print axioms OpenCTT.UniquenessFailure.rightModel
#print axioms OpenCTT.UniquenessFailure.middle_realises_false
#print axioms OpenCTT.UniquenessFailure.middle_realises_true
#print axioms OpenCTT.UniquenessFailure.middle_not_unique
#print axioms OpenCTT.UniquenessFailure.weakSame_left_middle
#print axioms OpenCTT.UniquenessFailure.weakSame_middle_right
#print axioms OpenCTT.UniquenessFailure.not_weakSame_left_right
#print axioms OpenCTT.UniquenessFailure.weakSame_transitivity_fails

#print axioms OpenCTT.RelComp
#print axioms OpenCTT.SameComp
#print axioms OpenCTT.sameComp_iff
#print axioms OpenCTT.SupportCoverage
#print axioms OpenCTT.sameComp_eq_iff_supportCoverage
#print axioms OpenCTT.SupportsSubset
#print axioms OpenCTT.supportsSubset_refl
#print axioms OpenCTT.supportsSubset_trans
#print axioms OpenCTT.AdmittedProg
#print axioms OpenCTT.TotalCompilerPreserves
#print axioms OpenCTT.supportsSubset_of_totalCompiler
#print axioms OpenCTT.PartialCompilerPreserves
#print axioms OpenCTT.SuccessfulImage
#print axioms OpenCTT.supports_of_partialCompiler
#print axioms OpenCTT.ValidatorSound
#print axioms OpenCTT.supports_of_validator
#print axioms OpenCTT.SupportsEqual
#print axioms OpenCTT.KeepClear.Behaviour
#print axioms OpenCTT.KeepClear.fullModel
#print axioms OpenCTT.KeepClear.keepOnlyModel
#print axioms OpenCTT.KeepClear.cModel
#print axioms OpenCTT.KeepClear.zigModel
#print axioms OpenCTT.KeepClear.llvmModel
#print axioms OpenCTT.KeepClear.supports_full_keep
#print axioms OpenCTT.KeepClear.supports_full_clear
#print axioms OpenCTT.KeepClear.supports_keepOnly_keep
#print axioms OpenCTT.KeepClear.not_supports_keepOnly_clear
#print axioms OpenCTT.KeepClear.clear_endpoints_same
#print axioms OpenCTT.KeepClear.no_zig_witness_for_clear
#print axioms OpenCTT.KeepClear.completed_triangles_commute
#print axioms OpenCTT.KeepClear.zig_factorisation_fails
#print axioms OpenCTT.KeepClear.zig_supportCoverage_fails
#print axioms OpenCTT.KeepClear.Tag
#print axioms OpenCTT.KeepClear.beforeExtension
#print axioms OpenCTT.KeepClear.zigExtended
#print axioms OpenCTT.KeepClear.zigExtended_supportCoverage
#print axioms OpenCTT.KeepClear.zigExtended_factorisation
#print axioms OpenCTT.KeepClear.zigExtended_supports_clear
#print axioms OpenCTT.KeepClear.freshExtension
#print axioms OpenCTT.KeepClear.freshExtension_fresh_supports_clear
#print axioms OpenCTT.KeepClear.freshExtension_oldZig_not_supports_clear
#print axioms OpenCTT.KeepClear.freshTag_supportCoverage
#print axioms OpenCTT.KeepClear.freshExtension_oldZig_factorisation_fails

#print axioms OpenCTT.extendFamily
#print axioms OpenCTT.taggedInclusion
#print axioms OpenCTT.taggedRel_extend_iff
#print axioms OpenCTT.taggedPER_mem_inclusion_iff
#print axioms OpenCTT.supports_extend_inl_iff
#print axioms OpenCTT.programSupported_extend_inl_iff
#print axioms OpenCTT.TaggedSupport
#print axioms OpenCTT.taggedSupport_extend_old
#print axioms OpenCTT.taggedSupport_extend_new

#print axioms OpenCTT.Interactive.PredMono
#print axioms OpenCTT.Interactive.PostFixed
#print axioms OpenCTT.Interactive.gfp
#print axioms OpenCTT.Interactive.gfp_coind
#print axioms OpenCTT.Interactive.gfp_postfixed
#print axioms OpenCTT.Interactive.gfp_prefixed
#print axioms OpenCTT.Interactive.gfp_unfold
#print axioms OpenCTT.Interactive.gfp_mono

#print axioms OpenCTT.Interactive.Machine
#print axioms OpenCTT.Interactive.Machine.Total
#print axioms OpenCTT.Interactive.runStepDet
#print axioms OpenCTT.Interactive.machineOfRun
#print axioms OpenCTT.Interactive.runSteps
#print axioms OpenCTT.Interactive.RunTo
#print axioms OpenCTT.Interactive.LastReply
#print axioms OpenCTT.Interactive.runTo_machineOfRun_exists
#print axioms OpenCTT.Interactive.lastReply_machineOfRun_exists
#print axioms OpenCTT.Interactive.Reachable
#print axioms OpenCTT.Interactive.Reachable.extend
#print axioms OpenCTT.Interactive.ResponsiveAt
#print axioms OpenCTT.Interactive.Responsive
#print axioms OpenCTT.Interactive.runTo_det
#print axioms OpenCTT.Interactive.lastReply_det
#print axioms OpenCTT.Interactive.lastReply_nil_iff
#print axioms OpenCTT.Interactive.runTo_cons_inv

#print axioms OpenCTT.Interactive.Behaviour
#print axioms OpenCTT.Interactive.Realises
#print axioms OpenCTT.Interactive.realises_unique
#print axioms OpenCTT.Interactive.residual
#print axioms OpenCTT.Interactive.realises_residual_of_step
#print axioms OpenCTT.Interactive.realises_head_step

#print axioms OpenCTT.Interactive.BisimTransformer
#print axioms OpenCTT.Interactive.Bisim
#print axioms OpenCTT.Interactive.bisimTransformer_mono
#print axioms OpenCTT.Interactive.bisim_unfold
#print axioms OpenCTT.Interactive.bisim_coind
#print axioms OpenCTT.Interactive.bisim_symm
#print axioms OpenCTT.Interactive.bisim_trans
#print axioms OpenCTT.Interactive.bisim_self_step
#print axioms OpenCTT.Interactive.bisim_self_of_reachable
#print axioms OpenCTT.Interactive.bisim_self_iff_responsive
#print axioms OpenCTT.Interactive.bisim_self_of_isEmpty

#print axioms OpenCTT.Interactive.bisim_runTo_exists
#print axioms OpenCTT.Interactive.bisim_lastReply_exists
#print axioms OpenCTT.Interactive.commonBehaviour
#print axioms OpenCTT.Interactive.commonBehaviour_spec
#print axioms OpenCTT.Interactive.bisim_implies_realises
#print axioms OpenCTT.Interactive.common_realises_postfixed
#print axioms OpenCTT.Interactive.bisim_of_common_realises
#print axioms OpenCTT.Interactive.bisim_iff_exists_behaviour
#print axioms OpenCTT.Interactive.bisim_iff_realises_of_certified
#print axioms OpenCTT.Interactive.extendMachines
#print axioms OpenCTT.Interactive.bisim_extend_old_iff
#print axioms OpenCTT.Interactive.realises_extend_old_iff
#print axioms OpenCTT.Interactive.extendMachines_interface

#print axioms OpenCTT.Interactive.machineModel
#print axioms OpenCTT.Interactive.bisim_iff_same
#print axioms OpenCTT.Interactive.exists_realises_iff_responsive
#print axioms OpenCTT.Interactive.same_iff_realises_of_certified
#print axioms OpenCTT.Interactive.machineFamily
#print axioms OpenCTT.Interactive.taggedRel_machineFamily_iff
#print axioms OpenCTT.Interactive.taggedPER_machineFamily_mem_iff

#print axioms OpenCTT.Interactive.PERAdmitted
#print axioms OpenCTT.Interactive.admittedSetoid
#print axioms OpenCTT.Interactive.PERQuot
#print axioms OpenCTT.Interactive.perClass
#print axioms OpenCTT.Interactive.perClass_eq_iff
#print axioms OpenCTT.Interactive.per_rel_mem_left
#print axioms OpenCTT.Interactive.per_rel_mem_right
#print axioms OpenCTT.Interactive.HistoryRelated
#print axioms OpenCTT.Interactive.historyRelated_refl
#print axioms OpenCTT.Interactive.historyRelated_append
#print axioms OpenCTT.Interactive.quotientList
#print axioms OpenCTT.Interactive.quotientList_eq_of_historyRelated
#print axioms OpenCTT.Interactive.RealisesPER
#print axioms OpenCTT.Interactive.realisesPER_representative_independent
#print axioms OpenCTT.Interactive.realisesPER_input_independent
#print axioms OpenCTT.Interactive.PERBisimTransformer
#print axioms OpenCTT.Interactive.PERBisim
#print axioms OpenCTT.Interactive.perBisimTransformer_mono
#print axioms OpenCTT.Interactive.perBisim_unfold
#print axioms OpenCTT.Interactive.perBisim_coind
#print axioms OpenCTT.Interactive.perBisim_symm
#print axioms OpenCTT.Interactive.perBisim_trans
#print axioms OpenCTT.Interactive.runTo_snoc
#print axioms OpenCTT.Interactive.PERResponds
#print axioms OpenCTT.Interactive.PERExtensional
#print axioms OpenCTT.Interactive.PERResponsive
#print axioms OpenCTT.Interactive.perBisim_runTo_exists
#print axioms OpenCTT.Interactive.perBisim_self_iff_perResponsive
#print axioms OpenCTT.Interactive.realisesPER_implies_perResponsive
#print axioms OpenCTT.Interactive.realisesPER_implies_perBisim_self
#print axioms OpenCTT.Interactive.perResponsive_iff_exists_realisesPER
#print axioms OpenCTT.Interactive.perBisim_self_iff_exists_realisesPER

#print axioms OpenCTT.Refinement.Spec
#print axioms OpenCTT.Refinement.Spec.singleton
#print axioms OpenCTT.Refinement.Spec.empty
#print axioms OpenCTT.Refinement.SpecType
#print axioms OpenCTT.Refinement.SpecIncluded
#print axioms OpenCTT.Refinement.ResolvesTo
#print axioms OpenCTT.Refinement.Resolves
#print axioms OpenCTT.Refinement.RealisesSpec
#print axioms OpenCTT.Refinement.pointModel
#print axioms OpenCTT.Refinement.resolvesTo_unique
#print axioms OpenCTT.Refinement.resolves_iff_supported_and_included
#print axioms OpenCTT.Refinement.realisesSpec_iff_exists_allowed_supports
#print axioms OpenCTT.Refinement.resolves_singleton_iff

#print axioms OpenCTT.Refinement.specIncluded_refl
#print axioms OpenCTT.Refinement.specIncluded_trans
#print axioms OpenCTT.Refinement.specIncluded_iff_typeInclusion
#print axioms OpenCTT.Refinement.resolves_of_specIncluded
#print axioms OpenCTT.Refinement.realisesSpec_of_specIncluded
#print axioms OpenCTT.Refinement.realisesSpec_of_supportsSubset

#print axioms OpenCTT.Refinement.NonemptySpec
#print axioms OpenCTT.Refinement.Refines
#print axioms OpenCTT.Refinement.refines_refl
#print axioms OpenCTT.Refinement.refines_trans
#print axioms OpenCTT.Refinement.refines_antisymm
#print axioms OpenCTT.Refinement.resolves_of_refines
#print axioms OpenCTT.Refinement.realisesSpec_of_refines
#print axioms OpenCTT.Refinement.refines_iff_all_implementations
#print axioms OpenCTT.Refinement.refines_singleton_iff
#print axioms OpenCTT.Refinement.resolves_iff_singleton_refines

#print axioms OpenCTT.Resources.Server
#print axioms OpenCTT.Resources.Server.toMachine
#print axioms OpenCTT.Resources.Boundary
#print axioms OpenCTT.Resources.BoundaryState
#print axioms OpenCTT.Resources.boundaryStateOf
#print axioms OpenCTT.Resources.BoundaryStep
#print axioms OpenCTT.Resources.PublicObservation
#print axioms OpenCTT.Resources.observeBoundary
#print axioms OpenCTT.Resources.boundaryStep_public_observation

#print axioms OpenCTT.Resources.OneRequestRule
#print axioms OpenCTT.Resources.BoundaryRun
#print axioms OpenCTT.Resources.oneRequest_safe_progress
#print axioms OpenCTT.Resources.oneRequest_frame_preserved
#print axioms OpenCTT.Resources.oneRequest_ownership_return
#print axioms OpenCTT.Resources.oneRequest_successor_closed
#print axioms OpenCTT.Resources.oneRequest_boundary_step
#print axioms OpenCTT.Resources.boundaryRun_runTo
#print axioms OpenCTT.Resources.admittedBoundaryRun_exists
#print axioms OpenCTT.Resources.admittedRun_lastReply
#print axioms OpenCTT.Resources.oneRequest_responsive
#print axioms OpenCTT.Resources.oneRequest_realises

#print axioms OpenCTT.Resources.not_oneRequestRule_of_framePreservedFailure
#print axioms OpenCTT.Resources.not_oneRequestRule_of_ownershipReturnFailure
#print axioms OpenCTT.Resources.not_oneRequestRule_of_safeProgressFailure
#print axioms OpenCTT.Resources.boundaryStep_absent_of_unowned
#print axioms OpenCTT.Resources.boundaryStep_absent_of_incompatible
#print axioms OpenCTT.Resources.boundaryStep_absent_of_stuck
#print axioms OpenCTT.Resources.not_realises_of_stuck_after_boundaryRun

#print axioms OpenCTT.Resources.TwoStepClient
#print axioms OpenCTT.Resources.clientRequests
#print axioms OpenCTT.Resources.ClientAdvance
#print axioms OpenCTT.Resources.clientAdvance_exists
#print axioms OpenCTT.Resources.client_twoStep_run
#print axioms OpenCTT.Resources.client_ownership_return
#print axioms OpenCTT.Resources.client_frame_preserved
#print axioms OpenCTT.Resources.client_successor_closed
#print axioms OpenCTT.Resources.ClientSpec
#print axioms OpenCTT.Resources.client_spec
#print axioms OpenCTT.Resources.client_boundaryRun_exists
#print axioms OpenCTT.Resources.client_lastReply_exists
#print axioms OpenCTT.Resources.client_responsive
#print axioms OpenCTT.Resources.client_realises
#print axioms OpenCTT.Resources.client_replacement

#print axioms OpenCTT.Resources.QueueRep
#print axioms OpenCTT.Resources.QueueRep.empty
#print axioms OpenCTT.Resources.QueueRep.toList
#print axioms OpenCTT.Resources.QueueRep.push
#print axioms OpenCTT.Resources.QueueRep.toList_empty
#print axioms OpenCTT.Resources.QueueRep.toList_push
#print axioms OpenCTT.Resources.QueueRep.toList_push_length
#print axioms OpenCTT.Resources.third_replacement

#print axioms OpenCTT.Linking.Resume
#print axioms OpenCTT.Linking.Run
#print axioms OpenCTT.Linking.linkStep_deterministic
#print axioms OpenCTT.Linking.LinkMachine
#print axioms OpenCTT.Linking.link_not_responsive_of_noExternal

#print axioms OpenCTT.Linking.LinkProgress
#print axioms OpenCTT.Linking.link_progress
#print axioms OpenCTT.Linking.link_realises

#print axioms OpenCTT.Linking.FeedForwardClient
#print axioms OpenCTT.Linking.feedForward_linkProgress
#print axioms OpenCTT.Linking.feedForward_composition

#print axioms OpenCTT.Concurrency.ThreadSystem
#print axioms OpenCTT.Concurrency.otherSteps
#print axioms OpenCTT.Concurrency.Stable
#print axioms OpenCTT.Concurrency.Star
#print axioms OpenCTT.Concurrency.stable_star
#print axioms OpenCTT.Concurrency.star_trans
#print axioms OpenCTT.Concurrency.stable_other_of_steps

#print axioms OpenCTT.Concurrency.OpenProtocol
#print axioms OpenCTT.Concurrency.OpenProtocol.Valid
#print axioms OpenCTT.Concurrency.OpenedStep
#print axioms OpenCTT.Concurrency.openedStep_invariant

#print axioms OpenCTT.Concurrency.Event
#print axioms OpenCTT.Concurrency.ExecTo
#print axioms OpenCTT.Concurrency.threadEvents
#print axioms OpenCTT.Concurrency.Linearises
#print axioms OpenCTT.Concurrency.SharedQueue
#print axioms OpenCTT.Concurrency.SharedQueue.Valid
#print axioms OpenCTT.Concurrency.SharedQueue.SectionStep
#print axioms OpenCTT.Concurrency.queueSystem
#print axioms OpenCTT.Concurrency.sharedSection_invariant
#print axioms OpenCTT.Concurrency.sharedSection_linearises
#print axioms OpenCTT.Concurrency.queue_interference_stable
#print axioms OpenCTT.Concurrency.queue_interference_star_stable
#print axioms OpenCTT.Concurrency.ConcRun
#print axioms OpenCTT.Concurrency.concRun_invariant
#print axioms OpenCTT.Concurrency.concRun_execTo
#print axioms OpenCTT.Concurrency.concRun_linearises
#print axioms OpenCTT.Concurrency.linearises_reply_at

#print axioms OpenCTT.Concurrency.serverSystem
#print axioms OpenCTT.Concurrency.oneRequest_thread_stable
#print axioms OpenCTT.Concurrency.oneRequest_interference_stable
#print axioms OpenCTT.Concurrency.oneRequest_interference_star_stable
#print axioms OpenCTT.Concurrency.boundaryRun_invariant
#print axioms OpenCTT.Concurrency.serverQueue
#print axioms OpenCTT.Concurrency.serverQueue_valid
#print axioms OpenCTT.Concurrency.serverQueue_interference_stable

#print axioms OpenCTT.Concurrency.InvApprox
#print axioms OpenCTT.Concurrency.invApprox_eq_of_stable
#print axioms OpenCTT.Concurrency.mixedStar_invariant
#print axioms OpenCTT.Concurrency.clientRun_invariant

#print axioms OpenCTT.Booleans.oldBoolModel
#print axioms OpenCTT.Booleans.freshBoolModel
#print axioms OpenCTT.Booleans.oldBool_supports_false
#print axioms OpenCTT.Booleans.not_oldBool_supports_true
#print axioms OpenCTT.Booleans.freshBool_supports_true
#print axioms OpenCTT.Booleans.freshBool_supports_false
#print axioms OpenCTT.Booleans.idFun
#print axioms OpenCTT.Booleans.constFalseFun
#print axioms OpenCTT.Booleans.idFun_ne_constFalseFun
#print axioms OpenCTT.Booleans.AgreeOn
#print axioms OpenCTT.Booleans.oldProducible
#print axioms OpenCTT.Booleans.newProducible
#print axioms OpenCTT.Booleans.old_agree_id_constFalse
#print axioms OpenCTT.Booleans.new_not_agree_id_constFalse
#print axioms OpenCTT.Booleans.observation_on_producible_inputs_not_conservative
#print axioms OpenCTT.Booleans.agreeOn_all_iff_eq
#print axioms OpenCTT.Booleans.fixed_domain_separates_id_constFalse
#print axioms OpenCTT.Booleans.oldFunModel
#print axioms OpenCTT.Booleans.freshFunModel
#print axioms OpenCTT.Booleans.oldFun_supports_constFalse
#print axioms OpenCTT.Booleans.not_oldFun_supports_id
#print axioms OpenCTT.Booleans.freshFun_supports_id
#print axioms OpenCTT.Booleans.freshFun_supports_constFalse
#print axioms OpenCTT.Booleans.OldInput
#print axioms OpenCTT.Booleans.oldRestrictedFunModel
#print axioms OpenCTT.Booleans.restrictedIdentity
#print axioms OpenCTT.Booleans.oldRestricted_supports_identity
#print axioms OpenCTT.Booleans.oldFunctionFamily
#print axioms OpenCTT.Booleans.freshFunctionLanguage
#print axioms OpenCTT.Booleans.old_fun_relation_preserved
#print axioms OpenCTT.Booleans.freshFun_support_grows
#print axioms OpenCTT.Booleans.oldBoolFamily
#print axioms OpenCTT.Booleans.freshBoolLanguage
#print axioms OpenCTT.Booleans.bool_support_grows

#print axioms OpenCTT.Example.fullBool
#print axioms OpenCTT.Example.trueOnly
#print axioms OpenCTT.Example.transitivity_example

#print axioms OpenCTT.Queue.QueueReq
#print axioms OpenCTT.Queue.QueueResp
#print axioms OpenCTT.Queue.queueReqPER
#print axioms OpenCTT.Queue.queueRespPER
#print axioms OpenCTT.Queue.queueBound
#print axioms OpenCTT.Queue.runReference
#print axioms OpenCTT.Queue.referenceMachine
#print axioms OpenCTT.Queue.CircularState
#print axioms OpenCTT.Queue.circularEmpty
#print axioms OpenCTT.Queue.circularTail
#print axioms OpenCTT.Queue.circularList
#print axioms OpenCTT.Queue.circularInv
#print axioms OpenCTT.Queue.runCircular
#print axioms OpenCTT.Queue.circularMachine
#print axioms OpenCTT.Queue.circularWrapState
#print axioms OpenCTT.Queue.TwoStackState
#print axioms OpenCTT.Queue.twoStackEmpty
#print axioms OpenCTT.Queue.twoStackList
#print axioms OpenCTT.Queue.runTwoStack
#print axioms OpenCTT.Queue.twoStackMachine
#print axioms OpenCTT.Queue.twoStackTransferState
#print axioms OpenCTT.Queue.queueBehaviour
#print axioms OpenCTT.Queue.queueReqPER_two_representatives
#print axioms OpenCTT.Queue.queueRespPER_two_representatives
#print axioms OpenCTT.Queue.reference_fifo_example
#print axioms OpenCTT.Queue.reference_bound_example
#print axioms OpenCTT.Queue.circular_wraparound_example
#print axioms OpenCTT.Queue.twoStack_transfer_example
#print axioms OpenCTT.Queue.reference_realises_queueBehaviour
#print axioms OpenCTT.Queue.circular_realises_queueBehaviour
#print axioms OpenCTT.Queue.twoStack_realises_queueBehaviour
#print axioms OpenCTT.Queue.reference_circular_bisim
#print axioms OpenCTT.Queue.reference_twoStack_bisim
#print axioms OpenCTT.Queue.circular_twoStack_bisim
#print axioms OpenCTT.Queue.reference_perBisim_self
#print axioms OpenCTT.Queue.reference_circular_perBisim
#print axioms OpenCTT.Queue.reference_twoStack_perBisim
#print axioms OpenCTT.Queue.circular_twoStack_perBisim
#print axioms OpenCTT.Queue.same_reference_circular
#print axioms OpenCTT.Queue.replacement_via_common_behaviour
#print axioms OpenCTT.Queue.third_representation_replacement

#print axioms OpenCTT.InteractiveExample.boolEqPER
#print axioms OpenCTT.InteractiveExample.failLimit
#print axioms OpenCTT.InteractiveExample.failingServer
#print axioms OpenCTT.InteractiveExample.SpinReq
#print axioms OpenCTT.InteractiveExample.spinServer
#print axioms OpenCTT.InteractiveExample.splitServer
#print axioms OpenCTT.InteractiveExample.RingResp
#print axioms OpenCTT.InteractiveExample.ringRespPER
#print axioms OpenCTT.InteractiveExample.runReferenceExposed
#print axioms OpenCTT.InteractiveExample.referenceExposedMachine
#print axioms OpenCTT.InteractiveExample.runCircularExposed
#print axioms OpenCTT.InteractiveExample.circularExposedMachine
#print axioms OpenCTT.InteractiveExample.interactive_representation_independence
#print axioms OpenCTT.InteractiveExample.interactive_representative_independence
#print axioms OpenCTT.InteractiveExample.failingServer_reaches_limit
#print axioms OpenCTT.InteractiveExample.failingServer_not_responsive
#print axioms OpenCTT.InteractiveExample.failingServer_no_realises
#print axioms OpenCTT.InteractiveExample.spinServer_spins_on_reachable_request
#print axioms OpenCTT.InteractiveExample.spinServer_not_responsive
#print axioms OpenCTT.InteractiveExample.spinServer_no_realises
#print axioms OpenCTT.InteractiveExample.ringExposure_violates_response_PER
#print axioms OpenCTT.InteractiveExample.ringExposure_no_common_realisesPER
#print axioms OpenCTT.InteractiveExample.representativeSplitting_distinguishes
#print axioms OpenCTT.InteractiveExample.representativeSplitting_no_realisesPER

#print axioms OpenCTT.Refinement.Examples.fullBoolModel
#print axioms OpenCTT.Refinement.Examples.trueOnlyBoolModel
#print axioms OpenCTT.Refinement.Examples.partialBoolModel
#print axioms OpenCTT.Refinement.Examples.specTrue
#print axioms OpenCTT.Refinement.Examples.specFalse
#print axioms OpenCTT.Refinement.Examples.specChoice
#print axioms OpenCTT.Refinement.Examples.no_model_program_two_behaviours
#print axioms OpenCTT.Refinement.Examples.choice_resolved_by_two_implementations
#print axioms OpenCTT.Refinement.Examples.inclusion_does_not_lift_implementation
#print axioms OpenCTT.Refinement.Examples.empty_included_without_implementation
#print axioms OpenCTT.Refinement.Examples.unsupported_program_included_without_resolution
#print axioms OpenCTT.Refinement.Examples.inclusion_not_refinement

#print axioms OpenCTT.Resources.CellServer.CellOp
#print axioms OpenCTT.Resources.CellServer.Heap
#print axioms OpenCTT.Resources.CellServer.singleton
#print axioms OpenCTT.Resources.CellServer.emptyHeap
#print axioms OpenCTT.Resources.CellServer.heapCompatible
#print axioms OpenCTT.Resources.CellServer.heapJoin
#print axioms OpenCTT.Resources.CellServer.framePreserved
#print axioms OpenCTT.Resources.CellServer.cellOwned
#print axioms OpenCTT.Resources.CellServer.cellHandover
#print axioms OpenCTT.Resources.CellServer.CellState
#print axioms OpenCTT.Resources.CellServer.cellPublic
#print axioms OpenCTT.Resources.CellServer.cellPrivate
#print axioms OpenCTT.Resources.CellServer.cellReply
#print axioms OpenCTT.Resources.CellServer.cellTransfer
#print axioms OpenCTT.Resources.CellServer.cellServer
#print axioms OpenCTT.Resources.CellServer.cellInv
#print axioms OpenCTT.Resources.CellServer.cellResourcePER
#print axioms OpenCTT.Resources.CellServer.cellOutPER
#print axioms OpenCTT.Resources.CellServer.cellStart
#print axioms OpenCTT.Resources.CellServer.cellAfterAdd2
#print axioms OpenCTT.Resources.CellServer.cellStart_witness
#print axioms OpenCTT.Resources.CellServer.cellBoundary_example
#print axioms OpenCTT.Resources.CellServer.cellOneRequestRule

#print axioms OpenCTT.Resources.CellClient.cellClientRead
#print axioms OpenCTT.Resources.CellClient.cellClientFollowUp
#print axioms OpenCTT.Resources.CellClient.cellClient
#print axioms OpenCTT.Resources.CellClient.cellSingletonCompatible
#print axioms OpenCTT.Resources.CellClient.cellAfterSecond
#print axioms OpenCTT.Resources.CellClient.cellClient_branch_witness
#print axioms OpenCTT.Resources.CellClient.cellClient_read_witness
#print axioms OpenCTT.Resources.CellClient.cellClient_first_advance
#print axioms OpenCTT.Resources.CellClient.cellClient_second_advance
#print axioms OpenCTT.Resources.CellClient.cellClient_twoStep
#print axioms OpenCTT.Resources.CellClient.cellClient_spec
#print axioms OpenCTT.Resources.CellClient.cellClient_realises

#print axioms OpenCTT.Resources.CellRejections.corruptingResult
#print axioms OpenCTT.Resources.CellRejections.corruptingTransfer
#print axioms OpenCTT.Resources.CellRejections.corruptingCellServer
#print axioms OpenCTT.Resources.CellRejections.corruptOwned
#print axioms OpenCTT.Resources.CellRejections.corruptingStart
#print axioms OpenCTT.Resources.CellRejections.retainingTransfer
#print axioms OpenCTT.Resources.CellRejections.retainingCellServer
#print axioms OpenCTT.Resources.CellRejections.retainingStart
#print axioms OpenCTT.Resources.CellRejections.divergingTransfer
#print axioms OpenCTT.Resources.CellRejections.divergingCellServer
#print axioms OpenCTT.Resources.CellRejections.divergingStart
#print axioms OpenCTT.Resources.CellRejections.divergingAfter
#print axioms OpenCTT.Resources.CellRejections.corruptingCellServer_witness
#print axioms OpenCTT.Resources.CellRejections.corruptingCellServer_not_oneRequestRule
#print axioms OpenCTT.Resources.CellRejections.corruptingCellServer_no_boundaryStep
#print axioms OpenCTT.Resources.CellRejections.retainingCellServer_witness
#print axioms OpenCTT.Resources.CellRejections.retainingCellServer_not_oneRequestRule
#print axioms OpenCTT.Resources.CellRejections.retainingCellServer_no_boundaryStep
#print axioms OpenCTT.Resources.CellRejections.divergingCellServer_witness
#print axioms OpenCTT.Resources.CellRejections.divergingCellServer_not_oneRequestRule
#print axioms OpenCTT.Resources.CellRejections.divergingCellServer_no_boundaryStep
#print axioms OpenCTT.Resources.CellRejections.divergingCellServer_not_realises

#print axioms OpenCTT.Resources.CellThird.CellThirdState
#print axioms OpenCTT.Resources.CellThird.cellThirdPublic
#print axioms OpenCTT.Resources.CellThird.cellThirdPrivate
#print axioms OpenCTT.Resources.CellThird.cellThirdTransfer
#print axioms OpenCTT.Resources.CellThird.cellThirdTransfer_deterministic
#print axioms OpenCTT.Resources.CellThird.cellThirdServer
#print axioms OpenCTT.Resources.CellThird.cellThirdInv
#print axioms OpenCTT.Resources.CellThird.cellThirdStart
#print axioms OpenCTT.Resources.CellThird.cellThirdAfterAdd2
#print axioms OpenCTT.Resources.CellThird.cellThirdAfterSecond
#print axioms OpenCTT.Resources.CellThird.cellThirdClient
#print axioms OpenCTT.Resources.CellThird.cellExecValue
#print axioms OpenCTT.Resources.CellThird.cellBehaviourFrom
#print axioms OpenCTT.Resources.CellThird.cellThirdStart_witness
#print axioms OpenCTT.Resources.CellThird.cellThirdBoundary_example
#print axioms OpenCTT.Resources.CellThird.cellThird_client_twoStep
#print axioms OpenCTT.Resources.CellThird.cellThirdOneRequestRule
#print axioms OpenCTT.Resources.CellThird.cellServer_lastReply_from
#print axioms OpenCTT.Resources.CellThird.cellThird_lastReply_from
#print axioms OpenCTT.Resources.CellThird.cellServer_realises_cellBehaviour
#print axioms OpenCTT.Resources.CellThird.cellThird_realises_cellBehaviour
#print axioms OpenCTT.Resources.CellThird.cellThird_replacement
#print axioms OpenCTT.Resources.CellThird.cellThird_spec
#print axioms OpenCTT.Resources.CellThird.cellThird_client_realises

#print axioms OpenCTT.LinkingExample.oneCellClientRun
#print axioms OpenCTT.LinkingExample.oneCellClient
#print axioms OpenCTT.LinkingExample.loopClientRun
#print axioms OpenCTT.LinkingExample.loopClient
#print axioms OpenCTT.LinkingExample.loopServiceRun
#print axioms OpenCTT.LinkingExample.loopService
#print axioms OpenCTT.LinkingExample.oneCellClient_feedForward
#print axioms OpenCTT.LinkingExample.cellServer_component_responsive
#print axioms OpenCTT.LinkingExample.oneCellLink_step
#print axioms OpenCTT.LinkingExample.oneCellLink_realises
#print axioms OpenCTT.LinkingExample.loopComponents_responsive
#print axioms OpenCTT.LinkingExample.loopClient_noExternal
#print axioms OpenCTT.LinkingExample.loopFeedback_continues
#print axioms OpenCTT.LinkingExample.loopLink_not_responsive

#print axioms OpenCTT.ConcurrencyExample.Thread
#print axioms OpenCTT.ConcurrencyExample.CountedState
#print axioms OpenCTT.ConcurrencyExample.countedInv
#print axioms OpenCTT.ConcurrencyExample.countedRun
#print axioms OpenCTT.ConcurrencyExample.countedMachine
#print axioms OpenCTT.ConcurrencyExample.QueueCell
#print axioms OpenCTT.ConcurrencyExample.queuePInv
#print axioms OpenCTT.ConcurrencyExample.queueOpen
#print axioms OpenCTT.ConcurrencyExample.queueBody
#print axioms OpenCTT.ConcurrencyExample.queueRestore
#print axioms OpenCTT.ConcurrencyExample.queueSharedQueue
#print axioms OpenCTT.ConcurrencyExample.queueSharedQueue_valid
#print axioms OpenCTT.ConcurrencyExample.cellSharedQueue
#print axioms OpenCTT.ConcurrencyExample.queuePush1Event
#print axioms OpenCTT.ConcurrencyExample.queuePush2Event
#print axioms OpenCTT.ConcurrencyExample.queuePopEvent
#print axioms OpenCTT.ConcurrencyExample.queueSectionStep
#print axioms OpenCTT.ConcurrencyExample.queue_opening_example
#print axioms OpenCTT.ConcurrencyExample.queue_interference_example
#print axioms OpenCTT.ConcurrencyExample.queue_prefix_invariant_example
#print axioms OpenCTT.ConcurrencyExample.queue_linearisation_orders_example
#print axioms OpenCTT.ConcurrencyExample.queue_pop_linearisation_example
#print axioms OpenCTT.ConcurrencyExample.invApprox_unindexed_example
#print axioms OpenCTT.ConcurrencyExample.clientRun_invariant_example
#print axioms OpenCTT.ConcurrencyExample.cell_sharedQueue_opened_example
