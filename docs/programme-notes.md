# Open CTT programme notes

Current record of the programme's deliverables and main statements, companion to
the [research handoff](open-ctt-research-handoff.md) and the
[README](../README.md). Repository instructions are in [AGENTS.md](../AGENTS.md);
the bridge manifest is [bridge/lakefile.toml](../bridge/lakefile.toml).

The generic theory is independent of operational semantics. The bridge to
`imperative-ctt` is a separate integration target under `bridge/`; `OpenCTT.lean`
imports every module under `OpenCTT/`, including both axiom censuses.

## Core

- `OpenCTT/Core/Realisation.lean` defines `OpenCTT.Model`, `OpenCTT.Same`,
  `OpenCTT.Supports` and `OpenCTT.ProgramSupported`, with `OpenCTT.same_iff_realises`,
  `OpenCTT.same_symm`, `OpenCTT.same_trans` and
  `OpenCTT.same_self_iff_programSupported`. It defines `OpenCTT.PER` with domain
  membership `OpenCTT.PER.Mem`, tagged programs `OpenCTT.Tagged`, the relation
  `OpenCTT.taggedRel` and `OpenCTT.taggedRel_iff_same`, the induced PER
  `OpenCTT.taggedPER` with `OpenCTT.taggedPER_mem_iff` and
  `OpenCTT.taggedPER_mem_at_iff`, the admitted domain `OpenCTT.TaggedAdmitted`,
  `OpenCTT.taggedQuotRel`, the quotient `OpenCTT.TaggedQuotient`,
  `OpenCTT.admittedBehaviour` with `OpenCTT.admittedBehaviour_spec` and
  `OpenCTT.admittedBehaviour_eq_of_rel`, the embedding
  `OpenCTT.taggedQuotientToCarrier` with `OpenCTT.taggedQuotientToCarrier_mk` and
  `OpenCTT.taggedQuotientToCarrier_injective`, the correspondence results
  `OpenCTT.exists_tagged_realises_of_quotient` and
  `OpenCTT.exists_quotient_of_tagged_realises`, and the image description
  `OpenCTT.mem_range_iff`, `OpenCTT.taggedSupports_iff` and
  `OpenCTT.mem_range_iff_exists_supports`. The `OpenCTT.UniquenessFailure`
  negative control consists of `OpenCTT.UniquenessFailure.NonFunctionalModel`,
  `OpenCTT.UniquenessFailure.weakSame`, `OpenCTT.UniquenessFailure.leftModel`,
  `OpenCTT.UniquenessFailure.middleModel`, `OpenCTT.UniquenessFailure.rightModel`,
  `OpenCTT.UniquenessFailure.middle_realises_false`,
  `OpenCTT.UniquenessFailure.middle_realises_true`,
  `OpenCTT.UniquenessFailure.middle_not_unique`,
  `OpenCTT.UniquenessFailure.weakSame_left_middle`,
  `OpenCTT.UniquenessFailure.weakSame_middle_right`,
  `OpenCTT.UniquenessFailure.not_weakSame_left_right` and
  `OpenCTT.UniquenessFailure.weakSame_transitivity_fails`.
- `OpenCTT/Core/Support.lean` defines `OpenCTT.RelComp`, `OpenCTT.SameComp` and
  `OpenCTT.sameComp_iff` (exact coverage via an intermediate program whose
  behaviour is supported by the middle model). `OpenCTT.SupportCoverage` is the
  middle support condition; `OpenCTT.sameComp_eq_iff_supportCoverage` states that
  pointwise equality of composite and direct `OpenCTT.Same` relations holds exactly when
  the middle model covers the intersection of the endpoint supports. The support
  preorder is `OpenCTT.SupportsSubset`, with `OpenCTT.supportsSubset_refl` and
  `OpenCTT.supportsSubset_trans`. `OpenCTT.AdmittedProg`,
  `OpenCTT.TotalCompilerPreserves` and `OpenCTT.supportsSubset_of_totalCompiler`
  give support inclusion from a total behaviour-preserving compiler;
  `OpenCTT.PartialCompilerPreserves`, `OpenCTT.SuccessfulImage` and
  `OpenCTT.supports_of_partialCompiler` give it on the successful source image;
  `OpenCTT.ValidatorSound` and `OpenCTT.supports_of_validator` supply individual
  witnesses; `OpenCTT.SupportsEqual` records equality from two inclusions.
- `OpenCTT/Core/Support.lean` also contains the `OpenCTT.KeepClear` counterexample
  on the two-behaviour carrier `OpenCTT.KeepClear.Behaviour`: models
  `OpenCTT.KeepClear.fullModel`, `OpenCTT.KeepClear.keepOnlyModel`,
  `OpenCTT.KeepClear.cModel`, `OpenCTT.KeepClear.zigModel` and
  `OpenCTT.KeepClear.llvmModel`; the results
  `OpenCTT.KeepClear.supports_full_keep`,
  `OpenCTT.KeepClear.supports_full_clear`,
  `OpenCTT.KeepClear.supports_keepOnly_keep`,
  `OpenCTT.KeepClear.not_supports_keepOnly_clear`,
  `OpenCTT.KeepClear.clear_endpoints_same`,
  `OpenCTT.KeepClear.no_zig_witness_for_clear`,
  `OpenCTT.KeepClear.completed_triangles_commute`,
  `OpenCTT.KeepClear.zig_factorisation_fails` and
  `OpenCTT.KeepClear.zig_supportCoverage_fails`. Extension of the middle language
  itself uses `OpenCTT.KeepClear.Tag`, `OpenCTT.KeepClear.beforeExtension`,
  `OpenCTT.KeepClear.zigExtended`,
  `OpenCTT.KeepClear.zigExtended_supportCoverage`,
  `OpenCTT.KeepClear.zigExtended_factorisation` and
  `OpenCTT.KeepClear.zigExtended_supports_clear`. Adding a fresh language tag
  uses `OpenCTT.KeepClear.freshExtension`,
  `OpenCTT.KeepClear.freshExtension_fresh_supports_clear`,
  `OpenCTT.KeepClear.freshExtension_oldZig_not_supports_clear`,
  `OpenCTT.KeepClear.freshTag_supportCoverage` and
  `OpenCTT.KeepClear.freshExtension_oldZig_factorisation_fails`.
- `OpenCTT/Core/Extension.lean` defines `OpenCTT.extendFamily` and the canonical
  tagged inclusion `OpenCTT.taggedInclusion`, with
  `OpenCTT.taggedRel_extend_iff`, `OpenCTT.taggedPER_mem_inclusion_iff`,
  `OpenCTT.supports_extend_inl_iff`, `OpenCTT.programSupported_extend_inl_iff`,
  `OpenCTT.TaggedSupport`, `OpenCTT.taggedSupport_extend_old` and
  `OpenCTT.taggedSupport_extend_new`.
- `OpenCTT/Examples/Booleans.lean` formalises the function-type trap and
  fixed-domain resolution: models `OpenCTT.Booleans.oldBoolModel` and
  `OpenCTT.Booleans.freshBoolModel`; support results
  `OpenCTT.Booleans.oldBool_supports_false`,
  `OpenCTT.Booleans.not_oldBool_supports_true`,
  `OpenCTT.Booleans.freshBool_supports_true`,
  `OpenCTT.Booleans.freshBool_supports_false`;
  functions `OpenCTT.Booleans.idFun` and `OpenCTT.Booleans.constFalseFun` with
  `OpenCTT.Booleans.idFun_ne_constFalseFun`; agreement predicates
  `OpenCTT.Booleans.AgreeOn`, `OpenCTT.Booleans.oldProducible` and
  `OpenCTT.Booleans.newProducible`; and results
  `OpenCTT.Booleans.old_agree_id_constFalse`,
  `OpenCTT.Booleans.new_not_agree_id_constFalse`,
  `OpenCTT.Booleans.observation_on_producible_inputs_not_conservative`,
  `OpenCTT.Booleans.agreeOn_all_iff_eq` and
  `OpenCTT.Booleans.fixed_domain_separates_id_constFalse`. The fixed-domain
  models are `OpenCTT.Booleans.oldFunModel` and
  `OpenCTT.Booleans.freshFunModel`, with
  `OpenCTT.Booleans.oldFun_supports_constFalse`,
  `OpenCTT.Booleans.not_oldFun_supports_id`,
  `OpenCTT.Booleans.freshFun_supports_id` and
  `OpenCTT.Booleans.freshFun_supports_constFalse`. The explicitly restricted old
  interface uses `OpenCTT.Booleans.OldInput`,
  `OpenCTT.Booleans.oldRestrictedFunModel`, `OpenCTT.Booleans.restrictedIdentity`
  and `OpenCTT.Booleans.oldRestricted_supports_identity`. Language families are
  `OpenCTT.Booleans.oldFunctionFamily`,
  `OpenCTT.Booleans.freshFunctionLanguage`,
  `OpenCTT.Booleans.old_fun_relation_preserved`,
  `OpenCTT.Booleans.freshFun_support_grows`, `OpenCTT.Booleans.oldBoolFamily`,
  `OpenCTT.Booleans.freshBoolLanguage` and `OpenCTT.Booleans.bool_support_grows`.
- `OpenCTT/Examples/ModelExample.lean` supplies `OpenCTT.Example.fullBool`,
  `OpenCTT.Example.trueOnly` and `OpenCTT.Example.transitivity_example`.

## Interactive

- `OpenCTT/Interactive/GreatestFixpoint.lean` defines `OpenCTT.Interactive.PredMono`,
  `OpenCTT.Interactive.PostFixed` and `OpenCTT.Interactive.gfp` as the union of
  post-fixed predicates, with `OpenCTT.Interactive.gfp_coind`,
  `OpenCTT.Interactive.gfp_postfixed`, `OpenCTT.Interactive.gfp_prefixed`,
  `OpenCTT.Interactive.gfp_unfold` and `OpenCTT.Interactive.gfp_mono`.
- `OpenCTT/Interactive/Machine.lean` defines deterministic partial machines
  `OpenCTT.Interactive.Machine`, `OpenCTT.Interactive.Machine.Total`,
  `OpenCTT.Interactive.runStepDet`, `OpenCTT.Interactive.machineOfRun`,
  `OpenCTT.Interactive.runSteps`, `OpenCTT.Interactive.RunTo`,
  `OpenCTT.Interactive.LastReply`,
  `OpenCTT.Interactive.runTo_machineOfRun_exists`,
  `OpenCTT.Interactive.lastReply_machineOfRun_exists`,
  `OpenCTT.Interactive.Reachable`, `OpenCTT.Interactive.Reachable.extend`,
  `OpenCTT.Interactive.ResponsiveAt`, `OpenCTT.Interactive.Responsive`,
  `OpenCTT.Interactive.runTo_det`, `OpenCTT.Interactive.lastReply_det`,
  `OpenCTT.Interactive.lastReply_nil_iff` and
  `OpenCTT.Interactive.runTo_cons_inv`.
- `OpenCTT/Interactive/Behaviour.lean` defines `OpenCTT.Interactive.Behaviour`,
  `OpenCTT.Interactive.Realises`, `OpenCTT.Interactive.realises_unique`,
  `OpenCTT.Interactive.residual`,
  `OpenCTT.Interactive.realises_residual_of_step` and
  `OpenCTT.Interactive.realises_head_step`.
- `OpenCTT/Interactive/Bisimulation.lean` defines
  `OpenCTT.Interactive.BisimTransformer`, `OpenCTT.Interactive.Bisim`,
  `OpenCTT.Interactive.bisimTransformer_mono`,
  `OpenCTT.Interactive.bisim_unfold`, `OpenCTT.Interactive.bisim_coind`,
  `OpenCTT.Interactive.bisim_symm`, `OpenCTT.Interactive.bisim_trans`,
  `OpenCTT.Interactive.bisim_self_step`,
  `OpenCTT.Interactive.bisim_self_of_reachable`,
  `OpenCTT.Interactive.bisim_self_iff_responsive` and
  `OpenCTT.Interactive.bisim_self_of_isEmpty`.
- `OpenCTT/Interactive/Factorisation.lean` proves
  `OpenCTT.Interactive.bisim_runTo_exists`,
  `OpenCTT.Interactive.bisim_lastReply_exists`,
  `OpenCTT.Interactive.commonBehaviour`,
  `OpenCTT.Interactive.commonBehaviour_spec`,
  `OpenCTT.Interactive.bisim_implies_realises`,
  `OpenCTT.Interactive.common_realises_postfixed`,
  `OpenCTT.Interactive.bisim_of_common_realises`,
  `OpenCTT.Interactive.bisim_iff_exists_behaviour`,
  `OpenCTT.Interactive.bisim_iff_realises_of_certified`,
  `OpenCTT.Interactive.extendMachines`,
  `OpenCTT.Interactive.bisim_extend_old_iff`,
  `OpenCTT.Interactive.realises_extend_old_iff` and
  `OpenCTT.Interactive.extendMachines_interface`.
- `OpenCTT/Interactive/Model.lean` defines `OpenCTT.Interactive.machineModel`,
  `OpenCTT.Interactive.bisim_iff_same`,
  `OpenCTT.Interactive.exists_realises_iff_responsive`,
  `OpenCTT.Interactive.same_iff_realises_of_certified`,
  `OpenCTT.Interactive.machineFamily`,
  `OpenCTT.Interactive.taggedRel_machineFamily_iff` and
  `OpenCTT.Interactive.taggedPER_machineFamily_mem_iff`.
- `OpenCTT/Interactive/Representation.lean` develops representation independence:
  `OpenCTT.Interactive.PERAdmitted`, `OpenCTT.Interactive.admittedSetoid`,
  `OpenCTT.Interactive.PERQuot`, `OpenCTT.Interactive.perClass`,
  `OpenCTT.Interactive.perClass_eq_iff`, `OpenCTT.Interactive.per_rel_mem_left`,
  `OpenCTT.Interactive.per_rel_mem_right`,
  `OpenCTT.Interactive.HistoryRelated`,
  `OpenCTT.Interactive.historyRelated_refl`,
  `OpenCTT.Interactive.historyRelated_append`,
  `OpenCTT.Interactive.quotientList`,
  `OpenCTT.Interactive.quotientList_eq_of_historyRelated`,
  `OpenCTT.Interactive.RealisesPER`,
  `OpenCTT.Interactive.realisesPER_representative_independent`,
  `OpenCTT.Interactive.realisesPER_input_independent`,
  `OpenCTT.Interactive.PERBisimTransformer`,
  `OpenCTT.Interactive.PERBisim`,
  `OpenCTT.Interactive.perBisimTransformer_mono`,
  `OpenCTT.Interactive.perBisim_unfold`,
  `OpenCTT.Interactive.perBisim_coind`,
  `OpenCTT.Interactive.perBisim_symm`,
  `OpenCTT.Interactive.perBisim_trans`,
  `OpenCTT.Interactive.runTo_snoc`,
  `OpenCTT.Interactive.PERResponds`,
  `OpenCTT.Interactive.PERExtensional`,
  `OpenCTT.Interactive.PERResponsive`,
  `OpenCTT.Interactive.perBisim_runTo_exists`,
  `OpenCTT.Interactive.perBisim_self_iff_perResponsive`,
  `OpenCTT.Interactive.realisesPER_implies_perResponsive`,
  `OpenCTT.Interactive.realisesPER_implies_perBisim_self`,
  `OpenCTT.Interactive.perResponsive_iff_exists_realisesPER` and
  `OpenCTT.Interactive.perBisim_self_iff_exists_realisesPER`.
- `OpenCTT/Examples/Queue.lean` models bounded FIFO queues with
  `OpenCTT.Queue.QueueReq`, `OpenCTT.Queue.QueueResp`,
  `OpenCTT.Queue.queueReqPER`, `OpenCTT.Queue.queueRespPER` and
  `OpenCTT.Queue.queueBound`. The three representations are the list reference
  `OpenCTT.Queue.runReference` / `OpenCTT.Queue.referenceMachine`, the two-slot
  circular buffer `OpenCTT.Queue.CircularState` /
  `OpenCTT.Queue.circularMachine` and the two-stack queue
  `OpenCTT.Queue.TwoStackState` / `OpenCTT.Queue.twoStackMachine`. They share
  `OpenCTT.Queue.queueBehaviour`, with
  `OpenCTT.Queue.reference_realises_queueBehaviour`,
  `OpenCTT.Queue.circular_realises_queueBehaviour` and
  `OpenCTT.Queue.twoStack_realises_queueBehaviour`; pairwise and PER
  bisimulations are `OpenCTT.Queue.reference_circular_bisim`,
  `OpenCTT.Queue.reference_twoStack_bisim`,
  `OpenCTT.Queue.circular_twoStack_bisim`,
  `OpenCTT.Queue.reference_perBisim_self`,
  `OpenCTT.Queue.reference_circular_perBisim`,
  `OpenCTT.Queue.reference_twoStack_perBisim` and
  `OpenCTT.Queue.circular_twoStack_perBisim`; replacement follows through
  `OpenCTT.Queue.same_reference_circular`,
  `OpenCTT.Queue.replacement_via_common_behaviour` and
  `OpenCTT.Queue.third_representation_replacement`.
- `OpenCTT/Examples/Interactive.lean` contains
  `OpenCTT.InteractiveExample.interactive_representation_independence`,
  `OpenCTT.InteractiveExample.interactive_representative_independence` and four
  negative controls under `OpenCTT.InteractiveExample`: the failing server
  `OpenCTT.InteractiveExample.failingServer` with
  `OpenCTT.InteractiveExample.failingServer_reaches_limit`,
  `OpenCTT.InteractiveExample.failingServer_not_responsive` and
  `OpenCTT.InteractiveExample.failingServer_no_realises`; the spinning server
  `OpenCTT.InteractiveExample.spinServer` with
  `OpenCTT.InteractiveExample.spinServer_spins_on_reachable_request`,
  `OpenCTT.InteractiveExample.spinServer_not_responsive` and
  `OpenCTT.InteractiveExample.spinServer_no_realises`; ring-head exposure
  `OpenCTT.InteractiveExample.ringRespPER`,
  `OpenCTT.InteractiveExample.ringExposure_violates_response_PER` and
  `OpenCTT.InteractiveExample.ringExposure_no_common_realisesPER`; and
  representative splitting `OpenCTT.InteractiveExample.splitServer`,
  `OpenCTT.InteractiveExample.representativeSplitting_distinguishes` and
  `OpenCTT.InteractiveExample.representativeSplitting_no_realisesPER`.

## Refinement

- `OpenCTT/Refinement/Specification.lean` defines `OpenCTT.Refinement.Spec`,
  `OpenCTT.Refinement.Spec.singleton`, `OpenCTT.Refinement.Spec.empty`,
  `OpenCTT.Refinement.SpecType`, `OpenCTT.Refinement.SpecIncluded`,
  `OpenCTT.Refinement.ResolvesTo`, `OpenCTT.Refinement.Resolves`,
  `OpenCTT.Refinement.RealisesSpec` and `OpenCTT.Refinement.pointModel`, with
  `OpenCTT.Refinement.resolvesTo_unique`,
  `OpenCTT.Refinement.resolves_iff_supported_and_included`,
  `OpenCTT.Refinement.realisesSpec_iff_exists_allowed_supports` and
  `OpenCTT.Refinement.resolves_singleton_iff`.
- `OpenCTT/Refinement/InclusionLaws.lean` proves
  `OpenCTT.Refinement.specIncluded_refl`,
  `OpenCTT.Refinement.specIncluded_trans`,
  `OpenCTT.Refinement.specIncluded_iff_typeInclusion`,
  `OpenCTT.Refinement.resolves_of_specIncluded`,
  `OpenCTT.Refinement.realisesSpec_of_specIncluded` and
  `OpenCTT.Refinement.realisesSpec_of_supportsSubset`.
- `OpenCTT/Refinement/Preorder.lean` defines `OpenCTT.Refinement.NonemptySpec`
  and `OpenCTT.Refinement.Refines`, with `OpenCTT.Refinement.refines_refl`,
  `OpenCTT.Refinement.refines_trans`, `OpenCTT.Refinement.refines_antisymm`,
  `OpenCTT.Refinement.resolves_of_refines`,
  `OpenCTT.Refinement.realisesSpec_of_refines`,
  `OpenCTT.Refinement.refines_iff_all_implementations`,
  `OpenCTT.Refinement.refines_singleton_iff` and
  `OpenCTT.Refinement.resolves_iff_singleton_refines`.
- `OpenCTT/Examples/Refinement.lean` supplies
  `OpenCTT.Refinement.Examples.fullBoolModel`,
  `OpenCTT.Refinement.Examples.trueOnlyBoolModel`,
  `OpenCTT.Refinement.Examples.partialBoolModel`,
  `OpenCTT.Refinement.Examples.specTrue`,
  `OpenCTT.Refinement.Examples.specFalse`,
  `OpenCTT.Refinement.Examples.specChoice`,
  `OpenCTT.Refinement.Examples.no_model_program_two_behaviours`,
  `OpenCTT.Refinement.Examples.choice_resolved_by_two_implementations`,
  `OpenCTT.Refinement.Examples.inclusion_does_not_lift_implementation`,
  `OpenCTT.Refinement.Examples.empty_included_without_implementation`,
  `OpenCTT.Refinement.Examples.unsupported_program_included_without_resolution`
  and `OpenCTT.Refinement.Examples.inclusion_not_refinement`.
- `OpenCTT/Refinement/Axioms.lean` is the existing refinement-only `#print axioms`
  census for the refinement modules; its entries are subsumed by the complete
  census in `OpenCTT/Tests/Axioms.lean`.

## Resources

- `OpenCTT/Resources/Server.lean` defines `OpenCTT.Resources.Server`,
  `OpenCTT.Resources.Server.toMachine`, `OpenCTT.Resources.Boundary`,
  `OpenCTT.Resources.BoundaryState`, `OpenCTT.Resources.boundaryStateOf`,
  `OpenCTT.Resources.BoundaryStep`, `OpenCTT.Resources.PublicObservation`,
  `OpenCTT.Resources.observeBoundary` and
  `OpenCTT.Resources.boundaryStep_public_observation`.
- `OpenCTT/Resources/Cell.lean` defines `OpenCTT.Resources.OneRequestRule`
  (safe progress, successor closure, frame compatibility, frame preservation and
  ownership return), `OpenCTT.Resources.BoundaryRun`,
  `OpenCTT.Resources.oneRequest_safe_progress`,
  `OpenCTT.Resources.oneRequest_frame_preserved`,
  `OpenCTT.Resources.oneRequest_ownership_return`,
  `OpenCTT.Resources.oneRequest_successor_closed`,
  `OpenCTT.Resources.oneRequest_boundary_step`,
  `OpenCTT.Resources.boundaryRun_runTo`,
  `OpenCTT.Resources.admittedBoundaryRun_exists`,
  `OpenCTT.Resources.admittedRun_lastReply`,
  `OpenCTT.Resources.oneRequest_responsive` and
  `OpenCTT.Resources.oneRequest_realises`.
- `OpenCTT/Resources/Rejections.lean` proves
  `OpenCTT.Resources.not_oneRequestRule_of_framePreservedFailure`,
  `OpenCTT.Resources.not_oneRequestRule_of_ownershipReturnFailure`,
  `OpenCTT.Resources.not_oneRequestRule_of_safeProgressFailure`,
  `OpenCTT.Resources.boundaryStep_absent_of_unowned`,
  `OpenCTT.Resources.boundaryStep_absent_of_incompatible`,
  `OpenCTT.Resources.boundaryStep_absent_of_stuck` and
  `OpenCTT.Resources.not_realises_of_stuck_after_boundaryRun`.
- `OpenCTT/Resources/Client.lean` proves the frozen two-request client:
  `OpenCTT.Resources.TwoStepClient`, `OpenCTT.Resources.clientRequests`,
  `OpenCTT.Resources.ClientAdvance`, `OpenCTT.Resources.ClientSpec`,
  `OpenCTT.Resources.clientAdvance_exists`, `OpenCTT.Resources.client_twoStep_run`,
  `OpenCTT.Resources.client_ownership_return`,
  `OpenCTT.Resources.client_frame_preserved`,
  `OpenCTT.Resources.client_successor_closed`, `OpenCTT.Resources.client_spec`,
  `OpenCTT.Resources.client_boundaryRun_exists`,
  `OpenCTT.Resources.client_lastReply_exists`,
  `OpenCTT.Resources.client_responsive`, `OpenCTT.Resources.client_realises` and
  `OpenCTT.Resources.client_replacement`. The public specification and proof are
  frozen before the third representation and reused without editing.
- `OpenCTT/Resources/Third.lean` defines `OpenCTT.Resources.QueueRep`,
  `OpenCTT.Resources.QueueRep.empty`, `OpenCTT.Resources.QueueRep.toList`,
  `OpenCTT.Resources.QueueRep.push`,
  `OpenCTT.Resources.QueueRep.toList_empty`,
  `OpenCTT.Resources.QueueRep.toList_push`,
  `OpenCTT.Resources.QueueRep.toList_push_length` and
  `OpenCTT.Resources.third_replacement`. Replacement is by common realisation
  through `OpenCTT.Same`, not a new pairwise bisimulation.
- `OpenCTT/Examples/CellServer.lean` defines
  `OpenCTT.Resources.CellServer.CellOp`, `OpenCTT.Resources.CellServer.Heap`,
  `OpenCTT.Resources.CellServer.singleton`,
  `OpenCTT.Resources.CellServer.emptyHeap`,
  `OpenCTT.Resources.CellServer.heapCompatible`,
  `OpenCTT.Resources.CellServer.heapJoin`,
  `OpenCTT.Resources.CellServer.framePreserved`,
  `OpenCTT.Resources.CellServer.cellOwned`,
  `OpenCTT.Resources.CellServer.cellHandover`,
  `OpenCTT.Resources.CellServer.CellState`,
  `OpenCTT.Resources.CellServer.cellPublic`,
  `OpenCTT.Resources.CellServer.cellPrivate`,
  `OpenCTT.Resources.CellServer.cellReply`,
  `OpenCTT.Resources.CellServer.cellTransfer`,
  `OpenCTT.Resources.CellServer.cellServer`,
  `OpenCTT.Resources.CellServer.cellInv`,
  `OpenCTT.Resources.CellServer.cellResourcePER`,
  `OpenCTT.Resources.CellServer.cellOutPER`,
  `OpenCTT.Resources.CellServer.cellStart`,
  `OpenCTT.Resources.CellServer.cellAfterAdd2`,
  `OpenCTT.Resources.CellServer.cellStart_witness`,
  `OpenCTT.Resources.CellServer.cellBoundary_example` and
  `OpenCTT.Resources.CellServer.cellOneRequestRule`.
- `OpenCTT/Examples/CellClient.lean` defines
  `OpenCTT.Resources.CellClient.cellClientRead`,
  `OpenCTT.Resources.CellClient.cellClientFollowUp`,
  `OpenCTT.Resources.CellClient.cellClient`,
  `OpenCTT.Resources.CellClient.cellSingletonCompatible`,
  `OpenCTT.Resources.CellClient.cellAfterSecond`,
  `OpenCTT.Resources.CellClient.cellClient_branch_witness`,
  `OpenCTT.Resources.CellClient.cellClient_read_witness`,
  `OpenCTT.Resources.CellClient.cellClient_first_advance`,
  `OpenCTT.Resources.CellClient.cellClient_second_advance`,
  `OpenCTT.Resources.CellClient.cellClient_twoStep`,
  `OpenCTT.Resources.CellClient.cellClient_spec` and
  `OpenCTT.Resources.CellClient.cellClient_realises`.
- `OpenCTT/Examples/CellRejections.lean` defines the corrupting server
  `OpenCTT.Resources.CellRejections.corruptingResult`,
  `OpenCTT.Resources.CellRejections.corruptingTransfer`,
  `OpenCTT.Resources.CellRejections.corruptingCellServer`,
  `OpenCTT.Resources.CellRejections.corruptOwned`,
  `OpenCTT.Resources.CellRejections.corruptingStart`,
  `OpenCTT.Resources.CellRejections.corruptingCellServer_witness`,
  `OpenCTT.Resources.CellRejections.corruptingCellServer_not_oneRequestRule`,
  `OpenCTT.Resources.CellRejections.corruptingCellServer_no_boundaryStep`; the
  retaining server `OpenCTT.Resources.CellRejections.retainingTransfer`,
  `OpenCTT.Resources.CellRejections.retainingCellServer`,
  `OpenCTT.Resources.CellRejections.retainingStart`,
  `OpenCTT.Resources.CellRejections.retainingCellServer_witness`,
  `OpenCTT.Resources.CellRejections.retainingCellServer_not_oneRequestRule`,
  `OpenCTT.Resources.CellRejections.retainingCellServer_no_boundaryStep`; and
  the diverging server `OpenCTT.Resources.CellRejections.divergingTransfer`,
  `OpenCTT.Resources.CellRejections.divergingCellServer`,
  `OpenCTT.Resources.CellRejections.divergingStart`,
  `OpenCTT.Resources.CellRejections.divergingAfter`,
  `OpenCTT.Resources.CellRejections.divergingCellServer_witness`,
  `OpenCTT.Resources.CellRejections.divergingCellServer_not_oneRequestRule`,
  `OpenCTT.Resources.CellRejections.divergingCellServer_no_boundaryStep` and
  `OpenCTT.Resources.CellRejections.divergingCellServer_not_realises`.
- `OpenCTT/Examples/CellThird.lean` defines
  `OpenCTT.Resources.CellThird.CellThirdState`,
  `OpenCTT.Resources.CellThird.cellThirdPublic`,
  `OpenCTT.Resources.CellThird.cellThirdPrivate`,
  `OpenCTT.Resources.CellThird.cellThirdTransfer`,
  `OpenCTT.Resources.CellThird.cellThirdTransfer_deterministic`,
  `OpenCTT.Resources.CellThird.cellThirdServer`,
  `OpenCTT.Resources.CellThird.cellThirdInv`,
  `OpenCTT.Resources.CellThird.cellThirdStart`,
  `OpenCTT.Resources.CellThird.cellThirdAfterAdd2`,
  `OpenCTT.Resources.CellThird.cellThirdAfterSecond`,
  `OpenCTT.Resources.CellThird.cellThirdClient`,
  `OpenCTT.Resources.CellThird.cellExecValue`,
  `OpenCTT.Resources.CellThird.cellBehaviourFrom`,
  `OpenCTT.Resources.CellThird.cellThirdStart_witness`,
  `OpenCTT.Resources.CellThird.cellThirdBoundary_example`,
  `OpenCTT.Resources.CellThird.cellThird_client_twoStep`,
  `OpenCTT.Resources.CellThird.cellThirdOneRequestRule`,
  `OpenCTT.Resources.CellThird.cellServer_lastReply_from`,
  `OpenCTT.Resources.CellThird.cellThird_lastReply_from`,
  `OpenCTT.Resources.CellThird.cellServer_realises_cellBehaviour`,
  `OpenCTT.Resources.CellThird.cellThird_realises_cellBehaviour`,
  `OpenCTT.Resources.CellThird.cellThird_replacement`,
  `OpenCTT.Resources.CellThird.cellThird_spec` and
  `OpenCTT.Resources.CellThird.cellThird_client_realises`. Replacement uses
  common realisation through `OpenCTT.Same`
  (`OpenCTT.Resources.third_replacement`,
  `OpenCTT.Resources.CellThird.cellThird_replacement`).

## Linking

- `OpenCTT/Linking/Network.lean` defines `OpenCTT.Linking.Resume`,
  `OpenCTT.Linking.Run`, `OpenCTT.Linking.linkStep_deterministic`,
  `OpenCTT.Linking.LinkMachine` and
  `OpenCTT.Linking.link_not_responsive_of_noExternal`.
- `OpenCTT/Linking/Progress.lean` defines `OpenCTT.Linking.LinkProgress` and
  proves `OpenCTT.Linking.link_progress` and `OpenCTT.Linking.link_realises`.
- `OpenCTT/Linking/Composition.lean` defines the restricted feed-forward client
  predicate `OpenCTT.Linking.FeedForwardClient` and proves
  `OpenCTT.Linking.feedForward_linkProgress` and
  `OpenCTT.Linking.feedForward_composition`.
- `OpenCTT/Examples/Linking.lean` contains the one-cell feed-forward example
  `OpenCTT.LinkingExample.oneCellClientRun`,
  `OpenCTT.LinkingExample.oneCellClient`,
  `OpenCTT.LinkingExample.oneCellClient_feedForward`,
  `OpenCTT.LinkingExample.cellServer_component_responsive`,
  `OpenCTT.LinkingExample.oneCellLink_step` and
  `OpenCTT.LinkingExample.oneCellLink_realises`; and the feedback obstruction
  `OpenCTT.LinkingExample.loopClientRun`, `OpenCTT.LinkingExample.loopClient`,
  `OpenCTT.LinkingExample.loopServiceRun`,
  `OpenCTT.LinkingExample.loopService`,
  `OpenCTT.LinkingExample.loopComponents_responsive`,
  `OpenCTT.LinkingExample.loopClient_noExternal`,
  `OpenCTT.LinkingExample.loopFeedback_continues` and
  `OpenCTT.LinkingExample.loopLink_not_responsive`.

## Concurrency

- `OpenCTT/Concurrency/Interference.lean` defines
  `OpenCTT.Concurrency.ThreadSystem`, `OpenCTT.Concurrency.otherSteps`,
  `OpenCTT.Concurrency.Stable`, `OpenCTT.Concurrency.Star` and the laws
  `OpenCTT.Concurrency.stable_star`, `OpenCTT.Concurrency.star_trans` and
  `OpenCTT.Concurrency.stable_other_of_steps`.
- `OpenCTT/Concurrency/Opening.lean` defines `OpenCTT.Concurrency.OpenProtocol`,
  `OpenCTT.Concurrency.OpenProtocol.Valid`, `OpenCTT.Concurrency.OpenedStep`
  and `OpenCTT.Concurrency.openedStep_invariant`.
- `OpenCTT/Concurrency/SharedQueue.lean` defines `OpenCTT.Concurrency.Event`,
  `OpenCTT.Concurrency.ExecTo`, `OpenCTT.Concurrency.threadEvents`,
  `OpenCTT.Concurrency.Linearises`, `OpenCTT.Concurrency.SharedQueue`,
  `OpenCTT.Concurrency.SharedQueue.Valid`,
  `OpenCTT.Concurrency.SharedQueue.SectionStep`,
  `OpenCTT.Concurrency.queueSystem`,
  `OpenCTT.Concurrency.sharedSection_invariant`,
  `OpenCTT.Concurrency.sharedSection_linearises`,
  `OpenCTT.Concurrency.queue_interference_stable`,
  `OpenCTT.Concurrency.queue_interference_star_stable`,
  `OpenCTT.Concurrency.ConcRun`, `OpenCTT.Concurrency.concRun_invariant`,
  `OpenCTT.Concurrency.concRun_execTo`,
  `OpenCTT.Concurrency.concRun_linearises` and
  `OpenCTT.Concurrency.linearises_reply_at`.
- `OpenCTT/Concurrency/Cell.lean` connects the one-request cell rule to shared
  queues: `OpenCTT.Concurrency.serverSystem`,
  `OpenCTT.Concurrency.oneRequest_thread_stable`,
  `OpenCTT.Concurrency.oneRequest_interference_stable`,
  `OpenCTT.Concurrency.oneRequest_interference_star_stable`,
  `OpenCTT.Concurrency.boundaryRun_invariant`,
  `OpenCTT.Concurrency.serverQueue`, `OpenCTT.Concurrency.serverQueue_valid`
  and `OpenCTT.Concurrency.serverQueue_interference_stable`.
- `OpenCTT/Concurrency/Assessment.lean` records the step-indexing assessment: no
  step index is needed in the shared-queue model or the frozen client proofs;
  shared predicates are plain proposition-valued predicates on concrete states,
  traces are finite inductives, and the checkable witnesses are
  `OpenCTT.Concurrency.InvApprox`,
  `OpenCTT.Concurrency.invApprox_eq_of_stable`,
  `OpenCTT.Concurrency.mixedStar_invariant` and
  `OpenCTT.Concurrency.clientRun_invariant`.
- `OpenCTT/Examples/Concurrency.lean` supplies the counted bounded FIFO queue
  model `OpenCTT.ConcurrencyExample.Thread`,
  `OpenCTT.ConcurrencyExample.CountedState`,
  `OpenCTT.ConcurrencyExample.countedInv`,
  `OpenCTT.ConcurrencyExample.countedRun`,
  `OpenCTT.ConcurrencyExample.countedMachine`,
  `OpenCTT.ConcurrencyExample.QueueCell`,
  `OpenCTT.ConcurrencyExample.queuePInv`,
  `OpenCTT.ConcurrencyExample.queueOpen`,
  `OpenCTT.ConcurrencyExample.queueBody`,
  `OpenCTT.ConcurrencyExample.queueRestore`,
  `OpenCTT.ConcurrencyExample.queueSharedQueue`,
  `OpenCTT.ConcurrencyExample.queueSharedQueue_valid`, the cell instance
  `OpenCTT.ConcurrencyExample.cellSharedQueue`, events
  `OpenCTT.ConcurrencyExample.queuePush1Event`,
  `OpenCTT.ConcurrencyExample.queuePush2Event`,
  `OpenCTT.ConcurrencyExample.queuePopEvent`, the section step
  `OpenCTT.ConcurrencyExample.queueSectionStep`, and executable examples
  `OpenCTT.ConcurrencyExample.queue_opening_example`,
  `OpenCTT.ConcurrencyExample.queue_interference_example`,
  `OpenCTT.ConcurrencyExample.queue_prefix_invariant_example`,
  `OpenCTT.ConcurrencyExample.queue_linearisation_orders_example`,
  `OpenCTT.ConcurrencyExample.queue_pop_linearisation_example`,
  `OpenCTT.ConcurrencyExample.invApprox_unindexed_example`,
  `OpenCTT.ConcurrencyExample.clientRun_invariant_example` and
  `OpenCTT.ConcurrencyExample.cell_sharedQueue_opened_example`. These examples
  validate the assessment as documented; no step-indexed program logic or
  general concurrency liveness theorem is claimed.

## Bridge

`bridge/` is the separate `OpenCTTBridge` integration package over
`imperative-ctt` pinned at
`1c8a8999af5b8914c389d64ee2dfa59ddf3f9e1a`; its manifest is
[bridge/lakefile.toml](../bridge/lakefile.toml). `OpenCTTBridge.ImperativeCTT`
defines `OpenCTTBridge.imperativeModel` and recovers agreement between
`OpenCTT.Same` and the imperative model's procedure equality
(`OpenCTTBridge.same_imperative_def`,
`OpenCTTBridge.same_imperative_iff_procEq`), the generic factorisation
equivalence (`OpenCTTBridge.procEq_iff_exists_common_realises_via_model`) and
pointwise uniqueness
(`OpenCTTBridge.exists_unique_common_realises_of_procEq_via_model`). The
empty-domain results are `OpenCTTBridge.realises_imperative_empty_iff`,
`OpenCTTBridge.same_empty_iff_wellFormed`,
`OpenCTTBridge.procEq_iff_wellFormed_of_empty_domain_via_model` and
`OpenCTTBridge.exists_common_realises_of_empty_domain_via_model`; the
empty-domain case is the vacuous edge case, while empirical demonstrations
require an inhabited input domain. The bridge census in
`bridge/OpenCTTBridge/Tests/Axioms.lean` has nine `#print axioms` entries and is
built with the bridge target.

## Axiom census

`OpenCTT/Tests/Axioms.lean` imports all 37 theory and example modules and prints
`#print axioms` for every exported top-level declaration of those modules: 553
entries, comprising 298 theorems and 255 definitions, structures, inductives and
abbrevs. Private declarations, structure fields and projections, inductive
constructors, derived instances and unnamed `example` commands are excluded.
`OpenCTT/Refinement/Axioms.lean` remains a refinement-only census whose entries
are a subset of the central census. Every audited declaration must remain within
the allowed axioms `propext`, `Classical.choice` and `Quot.sound`, with no
`sorryAx`.

## Build, replay and pins

Lean builds and checks run on a Cloud worker, not on the development host:

```bash
lake build                      # default OpenCTT target; builds all modules and prints the axiom census
cd bridge && lake build         # OpenCTTBridge target over the pinned imperative-ctt
```

The default `lake build` compiles the whole module tree because `OpenCTT.lean`
imports every module under `OpenCTT/`, including `OpenCTT.Tests.Axioms`. A clean
build (a worker checkout with no `.lake` build directory) prints the full
`#print axioms` census from `OpenCTT/Tests/Axioms.lean` and the refinement census
from `OpenCTT/Refinement/Axioms.lean`; the bridge build prints the nine-entry
audit from `bridge/OpenCTTBridge/Tests/Axioms.lean`.

Exact pins:

- Lean `4.35.0` (`lean-toolchain` and `bridge/lean-toolchain`)
- `imperative-ctt` `1c8a8999af5b8914c389d64ee2dfa59ddf3f9e1a` (`bridge/lakefile.toml`)

`lake update` and `lake upgrade` are not used; change the pinned revision in
`bridge/lakefile.toml`. The bridge manifest is generated by Lake on first build
and is not tracked.
