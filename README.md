# Open CTT

One type theory, many languages of realisers.

This package contains the generic Lean theory described in
[docs/open-ctt-research-handoff.md](docs/open-ctt-research-handoff.md) and the
current record in [docs/programme-notes.md](docs/programme-notes.md). It is
independent of any operational semantics; the bridge to `imperative-ctt` lives
in the separate `bridge/` integration package so that the core builds alone.

## Package layout

| Module | Contents |
| --- | --- |
| `OpenCTT.lean` | Default `OpenCTT` target importing every module under `OpenCTT/`, including both axiom audits |
| `OpenCTT.Core.Realisation` | `OpenCTT.Model`, `OpenCTT.Same`, `OpenCTT.Supports`, the tagged PER, the quotient embedding into the behaviour carrier, and the non-unique-middle negative control |
| `OpenCTT.Core.Support` | `OpenCTT.RelComp` and `OpenCTT.SameComp`, the exact coverage theorem, the support condition, the support preorder, total/partial compiler and validator corollaries, and the keep/clear counterexample |
| `OpenCTT.Core.Extension` | `OpenCTT.extendFamily`, canonical tagged inclusion, preservation and reflection of old relations and membership, and support growth |
| `OpenCTT.Interactive.GreatestFixpoint` | Monotone predicate transformers, the greatest fixed point as the union of post-fixed predicates, coinduction and unfolding laws |
| `OpenCTT.Interactive.Machine` | Deterministic partial request/response machines, finite runs, reachability and responsiveness |
| `OpenCTT.Interactive.Behaviour` | History-based behaviours, realisation and residual behaviour |
| `OpenCTT.Interactive.Bisimulation` | Coinductive bisimulation of deterministic partial machines, symmetry, transitivity and self-membership |
| `OpenCTT.Interactive.Factorisation` | Factorisation of coinductive equality through a common history behaviour, and extension of old equalities |
| `OpenCTT.Interactive.Model` | The machine model instance, agreement between bisimulation and `OpenCTT.Same`, and certified replacement |
| `OpenCTT.Interactive.Representation` | Representation independence for requests and responses up to PERs |
| `OpenCTT.Refinement.Specification` | Nondeterministic specifications, deterministic resolution and basic resolution lemmas |
| `OpenCTT.Refinement.InclusionLaws` | Laws from permitted-behaviour type inclusion and model support inclusion |
| `OpenCTT.Refinement.Preorder` | The directed refinement preorder on inhabited specifications and its laws |
| `OpenCTT.Resources.Server` | Boundary server protocol, public observations, boundary steps and server-to-machine conversion |
| `OpenCTT.Resources.Cell` | One-request rule, boundary runs, ownership return, frame preservation, responsiveness and realisation |
| `OpenCTT.Resources.Rejections` | Generic rejection theorems for failed one-request rules and stuck boundary runs |
| `OpenCTT.Resources.Client` | Frozen two-request client specification, run, replacement and realisation theorems |
| `OpenCTT.Resources.Third` | Queue representation and the third-representation replacement theorem |
| `OpenCTT.Linking.Network` | Link machine, resume and run steps, and non-responsiveness without external requests |
| `OpenCTT.Linking.Progress` | Link progress condition and its realisation theorem |
| `OpenCTT.Linking.Composition` | Restricted feed-forward clients and their composition |
| `OpenCTT.Concurrency.Interference` | Thread-labelled transition systems, other-thread interference, stability and finite closure |
| `OpenCTT.Concurrency.Opening` | Invariant opening and restoration around private cell bodies |
| `OpenCTT.Concurrency.SharedQueue` | Shared-queue sections, concurrent runs, invariants and linearisation |
| `OpenCTT.Concurrency.Cell` | Connection of the one-request cell rule to shared queues, with interference stability |
| `OpenCTT.Concurrency.Assessment` | Step-indexing assessment with bounded-step approximation and plain finite-run invariant witnesses |
| `OpenCTT.Examples.Booleans` | Function-type trap and fixed-domain resolution with an explicitly restricted old interface |
| `OpenCTT.Examples.ModelExample` | Small models and a transitivity example |
| `OpenCTT.Examples.Queue` | Bounded FIFO queue models: reference list, two-slot circular buffer, two-stack representation, bisimulations and replacement |
| `OpenCTT.Examples.Interactive` | Representation-independence example and failing, spinning, ring-head-exposing and representative-splitting controls |
| `OpenCTT.Examples.Refinement` | Boolean models, specifications and refinement/inclusion counterexamples and witnesses |
| `OpenCTT.Examples.CellServer` | Concrete caller-owned cell server and one-request rule witness |
| `OpenCTT.Examples.CellClient` | Concrete two-step client over the cell server |
| `OpenCTT.Examples.CellRejections` | Corrupting, retaining and diverging cell-server rejection controls |
| `OpenCTT.Examples.CellThird` | Third cell server representation, client reuse, common realisation and replacement |
| `OpenCTT.Examples.Linking` | One-cell feed-forward composition and looping feedback obstruction |
| `OpenCTT.Examples.Concurrency` | Counted bounded FIFO queue, shared-queue opening, interference, linearisation and assessment examples |
| `OpenCTT.Tests.Axioms` | Complete `#print axioms` census for every exported top-level declaration of the 37 theory and example modules |
| `OpenCTT.Refinement.Axioms` | Refinement-only `#print axioms` census, a subset of the central census |
| `bridge/` | Separate `OpenCTTBridge` integration target over `imperative-ctt` at `1c8a8999af5b8914c389d64ee2dfa59ddf3f9e1a`, including `bridge/OpenCTTBridge/Tests/Axioms.lean` |
| `docs/` | [Programme notes](docs/programme-notes.md) and the [research handoff](docs/open-ctt-research-handoff.md) |

## Main statements

### Core

`OpenCTT.Model`, `OpenCTT.Same`, `OpenCTT.Supports` and
`OpenCTT.ProgramSupported` define realisation models and heterogeneous program
equality. `OpenCTT.Same` is symmetric and transitive by uniqueness of the
middle program's behaviour (`OpenCTT.same_symm`, `OpenCTT.same_trans`). The
tagged relation `OpenCTT.taggedRel` is a partial equivalence relation
`OpenCTT.taggedPER`, whose domain is `OpenCTT.TaggedAdmitted`; its quotient
`OpenCTT.TaggedQuotient` maps injectively into the behaviour carrier
(`OpenCTT.taggedQuotientToCarrier_injective`) with image exactly the union of
the language supports (`OpenCTT.taggedSupports_iff`,
`OpenCTT.mem_range_iff_exists_supports`). The `OpenCTT.UniquenessFailure`
negative control (`OpenCTT.UniquenessFailure.NonFunctionalModel`,
`OpenCTT.UniquenessFailure.weakSame`,
`OpenCTT.UniquenessFailure.weakSame_transitivity_fails`) shows that
transitivity needs unique realised behaviour. `OpenCTT.PER.Mem` is membership
in the domain of an `OpenCTT.PER`.

For three models C, Z and L on a common carrier:

- `OpenCTT.RelComp` is relational composition by an actual intermediate
  witness, and `OpenCTT.SameComp` composes `OpenCTT.Same` through an
  intermediate model.
- `OpenCTT.sameComp_iff`:
  ```
  (∃ q, OpenCTT.Same C Z p q ∧ OpenCTT.Same Z L q r) ↔
    ∃ a, C.realises p a ∧ L.realises r a ∧ OpenCTT.Supports Z a
  ```
- `OpenCTT.SupportCoverage` is the condition that every behaviour supported by
  both endpoints is supported by the middle model.
- `OpenCTT.sameComp_eq_iff_supportCoverage`:
  ```
  (∀ p r, OpenCTT.SameComp C Z L p r ↔ OpenCTT.Same C L p r) ↔
    OpenCTT.SupportCoverage C Z L
  ```
- `OpenCTT.SupportsSubset` is the support preorder (written with infix ⪯), with
  `OpenCTT.supportsSubset_refl` and `OpenCTT.supportsSubset_trans`.
  `OpenCTT.supportsSubset_of_totalCompiler` gives support inclusion from a
  total behaviour-preserving compiler on `OpenCTT.AdmittedProg`;
  `OpenCTT.supports_of_partialCompiler` gives it on the successful image
  `OpenCTT.SuccessfulImage` of a partial compiler; and
  `OpenCTT.supports_of_validator` gives individual witnesses from a
  `OpenCTT.ValidatorSound` checker. `OpenCTT.SupportsEqual` records equality
  from two directed inclusions.

`OpenCTT.KeepClear` proves that a middle language implementing only keep
fails exact coverage for the clear endpoint equality
(`OpenCTT.KeepClear.clear_endpoints_same`,
`OpenCTT.KeepClear.no_zig_witness_for_clear`,
`OpenCTT.KeepClear.zig_factorisation_fails`,
`OpenCTT.KeepClear.zig_supportCoverage_fails`), while completed triangles still
commute (`OpenCTT.KeepClear.completed_triangles_commute`). Extending that same
language with clear gives factorisation and coverage
(`OpenCTT.KeepClear.zigExtended_factorisation`,
`OpenCTT.KeepClear.zigExtended_supportCoverage`,
`OpenCTT.KeepClear.zigExtended_supports_clear`); adding a fresh language tag
with clear is a different operation
(`OpenCTT.KeepClear.freshExtension_oldZig_not_supports_clear`,
`OpenCTT.KeepClear.freshExtension_oldZig_factorisation_fails`,
`OpenCTT.KeepClear.freshTag_supportCoverage`).

`OpenCTT.Core.Extension` defines `OpenCTT.extendFamily` and the canonical
inclusion `OpenCTT.taggedInclusion`. Extension preserves and reflects old
relations and membership (`OpenCTT.taggedRel_extend_iff`,
`OpenCTT.taggedPER_mem_inclusion_iff`, `OpenCTT.supports_extend_inl_iff`,
`OpenCTT.programSupported_extend_inl_iff`); `OpenCTT.TaggedSupport` records
global support, which is unchanged for old languages
(`OpenCTT.taggedSupport_extend_old`) and may grow with fresh languages
(`OpenCTT.taggedSupport_extend_new`).

`OpenCTT.Examples.Booleans` formalises the function-type trap: the language
`OpenCTT.Booleans.oldBoolModel` produces only false while
`OpenCTT.Booleans.freshBoolModel` also produces true; `OpenCTT.Booleans.idFun`
and `OpenCTT.Booleans.constFalseFun` agree on all currently producible inputs
but differ on the new one
(`OpenCTT.Booleans.observation_on_producible_inputs_not_conservative`). The
fixed-domain design uses `OpenCTT.Booleans.AgreeOn`,
`OpenCTT.Booleans.oldProducible`, `OpenCTT.Booleans.newProducible`,
`OpenCTT.Booleans.oldFunModel`, `OpenCTT.Booleans.freshFunModel` and the
explicitly restricted `OpenCTT.Booleans.oldRestrictedFunModel` with
`OpenCTT.Booleans.OldInput`, `OpenCTT.Booleans.restrictedIdentity`,
`OpenCTT.Booleans.oldFunctionFamily` and
`OpenCTT.Booleans.freshFunctionLanguage`. The results include
`OpenCTT.Booleans.old_fun_relation_preserved`,
`OpenCTT.Booleans.freshFun_support_grows` and
`OpenCTT.Booleans.bool_support_grows`.
`OpenCTT.Examples.ModelExample` supplies `OpenCTT.Example.fullBool`,
`OpenCTT.Example.trueOnly` and `OpenCTT.Example.transitivity_example`.

### Interactive

- Greatest fixed points: `OpenCTT.Interactive.PredMono`,
  `OpenCTT.Interactive.PostFixed`, `OpenCTT.Interactive.gfp`,
  `OpenCTT.Interactive.gfp_coind`,
  `OpenCTT.Interactive.gfp_postfixed`,
  `OpenCTT.Interactive.gfp_prefixed`,
  `OpenCTT.Interactive.gfp_unfold` and
  `OpenCTT.Interactive.gfp_mono`.
- Machines: `OpenCTT.Interactive.Machine`,
  `OpenCTT.Interactive.Machine.Total`, `OpenCTT.Interactive.runStepDet`,
  `OpenCTT.Interactive.machineOfRun`, `OpenCTT.Interactive.runSteps`,
  `OpenCTT.Interactive.RunTo`, `OpenCTT.Interactive.LastReply`,
  `OpenCTT.Interactive.runTo_machineOfRun_exists`,
  `OpenCTT.Interactive.lastReply_machineOfRun_exists`,
  `OpenCTT.Interactive.Reachable`, `OpenCTT.Interactive.Reachable.extend`,
  `OpenCTT.Interactive.ResponsiveAt`, `OpenCTT.Interactive.Responsive`,
  `OpenCTT.Interactive.runTo_det`, `OpenCTT.Interactive.lastReply_det`,
  `OpenCTT.Interactive.lastReply_nil_iff` and
  `OpenCTT.Interactive.runTo_cons_inv`.
- Behaviours: `OpenCTT.Interactive.Behaviour`,
  `OpenCTT.Interactive.Realises`, `OpenCTT.Interactive.realises_unique`,
  `OpenCTT.Interactive.residual`,
  `OpenCTT.Interactive.realises_residual_of_step` and
  `OpenCTT.Interactive.realises_head_step`.
- Bisimulation: `OpenCTT.Interactive.BisimTransformer`,
  `OpenCTT.Interactive.Bisim`,
  `OpenCTT.Interactive.bisimTransformer_mono`,
  `OpenCTT.Interactive.bisim_unfold`,
  `OpenCTT.Interactive.bisim_coind`, `OpenCTT.Interactive.bisim_symm`,
  `OpenCTT.Interactive.bisim_trans`,
  `OpenCTT.Interactive.bisim_self_step`,
  `OpenCTT.Interactive.bisim_self_of_reachable`,
  `OpenCTT.Interactive.bisim_self_iff_responsive` and
  `OpenCTT.Interactive.bisim_self_of_isEmpty`.
- Factorisation: `OpenCTT.Interactive.bisim_runTo_exists`,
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
- Model: `OpenCTT.Interactive.machineModel`,
  `OpenCTT.Interactive.bisim_iff_same`,
  `OpenCTT.Interactive.exists_realises_iff_responsive`,
  `OpenCTT.Interactive.same_iff_realises_of_certified`,
  `OpenCTT.Interactive.machineFamily`,
  `OpenCTT.Interactive.taggedRel_machineFamily_iff` and
  `OpenCTT.Interactive.taggedPER_machineFamily_mem_iff`.
- Representation independence:
  `OpenCTT.Interactive.PERAdmitted`,
  `OpenCTT.Interactive.admittedSetoid`, `OpenCTT.Interactive.PERQuot`,
  `OpenCTT.Interactive.perClass`, `OpenCTT.Interactive.perClass_eq_iff`,
  `OpenCTT.Interactive.per_rel_mem_left`,
  `OpenCTT.Interactive.per_rel_mem_right`,
  `OpenCTT.Interactive.HistoryRelated`,
  `OpenCTT.Interactive.historyRelated_refl`,
  `OpenCTT.Interactive.historyRelated_append`,
  `OpenCTT.Interactive.quotientList`,
  `OpenCTT.Interactive.quotientList_eq_of_historyRelated`,
  `OpenCTT.Interactive.RealisesPER`,
  `OpenCTT.Interactive.realisesPER_representative_independent`,
  `OpenCTT.Interactive.realisesPER_input_independent`,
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

`OpenCTT.Examples.Queue` models bounded FIFO queues
(`OpenCTT.Queue.QueueReq`, `OpenCTT.Queue.QueueResp`,
`OpenCTT.Queue.queueReqPER`, `OpenCTT.Queue.queueRespPER`, with
`OpenCTT.Queue.queueBound` equal to 2) with ignored Boolean request and response
tags. It provides the list reference `OpenCTT.Queue.runReference` /
`OpenCTT.Queue.referenceMachine`, the two-slot circular buffer
`OpenCTT.Queue.CircularState` / `OpenCTT.Queue.circularMachine`, the two-stack
queue `OpenCTT.Queue.TwoStackState` / `OpenCTT.Queue.twoStackMachine`, and the
common behaviour `OpenCTT.Queue.queueBehaviour`, realised by all three
(`OpenCTT.Queue.reference_realises_queueBehaviour`,
`OpenCTT.Queue.circular_realises_queueBehaviour`,
`OpenCTT.Queue.twoStack_realises_queueBehaviour`). Pairwise bisimulations and
PER bisimulations are `OpenCTT.Queue.reference_circular_bisim`,
`OpenCTT.Queue.reference_twoStack_bisim`,
`OpenCTT.Queue.circular_twoStack_bisim`,
`OpenCTT.Queue.reference_perBisim_self`,
`OpenCTT.Queue.reference_circular_perBisim`,
`OpenCTT.Queue.reference_twoStack_perBisim`,
`OpenCTT.Queue.circular_twoStack_perBisim`; replacement follows through common
behaviour (`OpenCTT.Queue.same_reference_circular`,
`OpenCTT.Queue.replacement_via_common_behaviour`,
`OpenCTT.Queue.third_representation_replacement`).

`OpenCTT.Examples.Interactive` contains the representation-independence
example (`OpenCTT.InteractiveExample.interactive_representation_independence`,
`OpenCTT.InteractiveExample.interactive_representative_independence`) and four
negative controls under `OpenCTT.InteractiveExample`: the failing server
(`OpenCTT.InteractiveExample.failingServer`,
`OpenCTT.InteractiveExample.failingServer_reaches_limit`,
`OpenCTT.InteractiveExample.failingServer_not_responsive`,
`OpenCTT.InteractiveExample.failingServer_no_realises`); the spinning server
(`OpenCTT.InteractiveExample.spinServer`,
`OpenCTT.InteractiveExample.spinServer_spins_on_reachable_request`,
`OpenCTT.InteractiveExample.spinServer_not_responsive`,
`OpenCTT.InteractiveExample.spinServer_no_realises`); ring-head exposure
(`OpenCTT.InteractiveExample.ringRespPER`,
`OpenCTT.InteractiveExample.ringExposure_violates_response_PER`,
`OpenCTT.InteractiveExample.ringExposure_no_common_realisesPER`); and
representative splitting (`OpenCTT.InteractiveExample.splitServer`,
`OpenCTT.InteractiveExample.representativeSplitting_distinguishes`,
`OpenCTT.InteractiveExample.representativeSplitting_no_realisesPER`).

### Refinement

`OpenCTT.Refinement.Spec` is a set-valued contract, with
`OpenCTT.Refinement.Spec.singleton` and `OpenCTT.Refinement.Spec.empty`;
`OpenCTT.Refinement.SpecType` is its permitted-behaviour subtype,
`OpenCTT.Refinement.SpecIncluded` compares permitted behaviours, and
`OpenCTT.Refinement.ResolvesTo` / `OpenCTT.Refinement.Resolves` /
`OpenCTT.Refinement.RealisesSpec` relate programs and models to contracts
(`OpenCTT.Refinement.pointModel`, `OpenCTT.Refinement.resolvesTo_unique`,
`OpenCTT.Refinement.resolves_iff_supported_and_included`,
`OpenCTT.Refinement.realisesSpec_iff_exists_allowed_supports`,
`OpenCTT.Refinement.resolves_singleton_iff`). Inclusion laws are
`OpenCTT.Refinement.specIncluded_refl`,
`OpenCTT.Refinement.specIncluded_trans`,
`OpenCTT.Refinement.specIncluded_iff_typeInclusion`,
`OpenCTT.Refinement.resolves_of_specIncluded`,
`OpenCTT.Refinement.realisesSpec_of_specIncluded` and
`OpenCTT.Refinement.realisesSpec_of_supportsSubset`.

The directed refinement preorder on inhabited contracts
(`OpenCTT.Refinement.NonemptySpec`, `OpenCTT.Refinement.Refines`) has
`OpenCTT.Refinement.refines_refl`, `OpenCTT.Refinement.refines_trans`,
`OpenCTT.Refinement.refines_antisymm`,
`OpenCTT.Refinement.resolves_of_refines`,
`OpenCTT.Refinement.realisesSpec_of_refines`,
`OpenCTT.Refinement.refines_iff_all_implementations`,
`OpenCTT.Refinement.refines_singleton_iff` and
`OpenCTT.Refinement.resolves_iff_singleton_refines`.
`OpenCTT.Examples.Refinement` provides
`OpenCTT.Refinement.Examples.fullBoolModel`,
`OpenCTT.Refinement.Examples.trueOnlyBoolModel`,
`OpenCTT.Refinement.Examples.partialBoolModel`,
`OpenCTT.Refinement.Examples.specTrue`,
`OpenCTT.Refinement.Examples.specFalse`,
`OpenCTT.Refinement.Examples.specChoice` and the separating negative controls
`OpenCTT.Refinement.Examples.no_model_program_two_behaviours`,
`OpenCTT.Refinement.Examples.choice_resolved_by_two_implementations`,
`OpenCTT.Refinement.Examples.inclusion_does_not_lift_implementation`,
`OpenCTT.Refinement.Examples.empty_included_without_implementation`,
`OpenCTT.Refinement.Examples.unsupported_program_included_without_resolution`
and `OpenCTT.Refinement.Examples.inclusion_not_refinement`.
`OpenCTT.Refinement.Axioms` is the existing refinement-only census; its entries
are a subset of the central census in `OpenCTT.Tests.Axioms`.

### Resources

`OpenCTT.Resources.Server` packages a boundary protocol with public state,
private representation, compatibility and ownership data;
`OpenCTT.Resources.Server.toMachine` turns it into a machine, and
`OpenCTT.Resources.Boundary`, `OpenCTT.Resources.BoundaryState`,
`OpenCTT.Resources.boundaryStateOf`, `OpenCTT.Resources.BoundaryStep`,
`OpenCTT.Resources.PublicObservation`, `OpenCTT.Resources.observeBoundary` and
`OpenCTT.Resources.boundaryStep_public_observation` describe boundary
observations. `OpenCTT.Resources.Cell` defines the one-request rule
`OpenCTT.Resources.OneRequestRule` and boundary runs
`OpenCTT.Resources.BoundaryRun`, with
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

`OpenCTT.Examples.CellServer` defines `OpenCTT.Resources.CellServer.CellOp`,
the heap representation `OpenCTT.Resources.CellServer.Heap` with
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
`OpenCTT.Resources.Rejections` gives the generic failure theorems
`OpenCTT.Resources.not_oneRequestRule_of_framePreservedFailure`,
`OpenCTT.Resources.not_oneRequestRule_of_ownershipReturnFailure`,
`OpenCTT.Resources.not_oneRequestRule_of_safeProgressFailure`,
`OpenCTT.Resources.boundaryStep_absent_of_unowned`,
`OpenCTT.Resources.boundaryStep_absent_of_incompatible`,
`OpenCTT.Resources.boundaryStep_absent_of_stuck` and
`OpenCTT.Resources.not_realises_of_stuck_after_boundaryRun`.

`OpenCTT.Examples.CellRejections` instantiates the three rejected servers: the
corrupting server
(`OpenCTT.Resources.CellRejections.corruptingResult`,
`OpenCTT.Resources.CellRejections.corruptingTransfer`,
`OpenCTT.Resources.CellRejections.corruptingCellServer`,
`OpenCTT.Resources.CellRejections.corruptOwned`,
`OpenCTT.Resources.CellRejections.corruptingStart`,
`OpenCTT.Resources.CellRejections.corruptingCellServer_witness`,
`OpenCTT.Resources.CellRejections.corruptingCellServer_not_oneRequestRule`,
`OpenCTT.Resources.CellRejections.corruptingCellServer_no_boundaryStep`),
the retaining server
(`OpenCTT.Resources.CellRejections.retainingTransfer`,
`OpenCTT.Resources.CellRejections.retainingCellServer`,
`OpenCTT.Resources.CellRejections.retainingStart`,
`OpenCTT.Resources.CellRejections.retainingCellServer_witness`,
`OpenCTT.Resources.CellRejections.retainingCellServer_not_oneRequestRule`,
`OpenCTT.Resources.CellRejections.retainingCellServer_no_boundaryStep`), and
the diverging server
(`OpenCTT.Resources.CellRejections.divergingTransfer`,
`OpenCTT.Resources.CellRejections.divergingCellServer`,
`OpenCTT.Resources.CellRejections.divergingStart`,
`OpenCTT.Resources.CellRejections.divergingAfter`,
`OpenCTT.Resources.CellRejections.divergingCellServer_witness`,
`OpenCTT.Resources.CellRejections.divergingCellServer_not_oneRequestRule`,
`OpenCTT.Resources.CellRejections.divergingCellServer_no_boundaryStep`,
`OpenCTT.Resources.CellRejections.divergingCellServer_not_realises`).

`OpenCTT.Resources.Client` proves the frozen two-request client over an
arbitrary boundary server: `OpenCTT.Resources.TwoStepClient`,
`OpenCTT.Resources.clientRequests`, `OpenCTT.Resources.ClientAdvance`,
`OpenCTT.Resources.ClientSpec`, `OpenCTT.Resources.clientAdvance_exists`,
`OpenCTT.Resources.client_twoStep_run`,
`OpenCTT.Resources.client_ownership_return`,
`OpenCTT.Resources.client_frame_preserved`,
`OpenCTT.Resources.client_successor_closed`,
`OpenCTT.Resources.client_spec`,
`OpenCTT.Resources.client_boundaryRun_exists`,
`OpenCTT.Resources.client_lastReply_exists`,
`OpenCTT.Resources.client_responsive`, `OpenCTT.Resources.client_realises` and
`OpenCTT.Resources.client_replacement`. That public specification and proof are
frozen before the third representation and are reused without editing.
`OpenCTT.Examples.CellClient` instantiates it with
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

`OpenCTT.Resources.Third` provides `OpenCTT.Resources.QueueRep`,
`OpenCTT.Resources.QueueRep.empty`, `OpenCTT.Resources.QueueRep.toList`,
`OpenCTT.Resources.QueueRep.push`,
`OpenCTT.Resources.QueueRep.toList_empty`,
`OpenCTT.Resources.QueueRep.toList_push`,
`OpenCTT.Resources.QueueRep.toList_push_length` and
`OpenCTT.Resources.third_replacement`. `OpenCTT.Examples.CellThird` builds the
concrete third server with `OpenCTT.Resources.CellThird.CellThirdState`,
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
`OpenCTT.Resources.CellThird.cellThird_client_realises`. Replacement is by
common realisation through `OpenCTT.Same` and
`OpenCTT.Resources.third_replacement` /
`OpenCTT.Resources.CellThird.cellThird_replacement`, not a new pairwise
bisimulation theorem.

### Linking

`OpenCTT.Linking.Network` defines `OpenCTT.Linking.Resume`,
`OpenCTT.Linking.Run`, `OpenCTT.Linking.linkStep_deterministic`,
`OpenCTT.Linking.LinkMachine` and
`OpenCTT.Linking.link_not_responsive_of_noExternal`.
`OpenCTT.Linking.Progress` defines the progress condition
`OpenCTT.Linking.LinkProgress` and proves `OpenCTT.Linking.link_progress` and
`OpenCTT.Linking.link_realises`. `OpenCTT.Linking.Composition` defines the
restricted feed-forward client predicate `OpenCTT.Linking.FeedForwardClient`
and proves `OpenCTT.Linking.feedForward_linkProgress` and
`OpenCTT.Linking.feedForward_composition`. `OpenCTT.Examples.Linking` contains
the one-cell feed-forward example
(`OpenCTT.LinkingExample.oneCellClientRun`,
`OpenCTT.LinkingExample.oneCellClient`,
`OpenCTT.LinkingExample.oneCellClient_feedForward`,
`OpenCTT.LinkingExample.cellServer_component_responsive`,
`OpenCTT.LinkingExample.oneCellLink_step`,
`OpenCTT.LinkingExample.oneCellLink_realises`) and the feedback obstruction
(`OpenCTT.LinkingExample.loopClientRun`,
`OpenCTT.LinkingExample.loopClient`, `OpenCTT.LinkingExample.loopServiceRun`,
`OpenCTT.LinkingExample.loopService`,
`OpenCTT.LinkingExample.loopComponents_responsive`,
`OpenCTT.LinkingExample.loopClient_noExternal`,
`OpenCTT.LinkingExample.loopFeedback_continues`,
`OpenCTT.LinkingExample.loopLink_not_responsive`).

### Concurrency

`OpenCTT.Concurrency.Interference` defines `OpenCTT.Concurrency.ThreadSystem`,
`OpenCTT.Concurrency.otherSteps`, `OpenCTT.Concurrency.Stable`, the finite
closure `OpenCTT.Concurrency.Star`, and `OpenCTT.Concurrency.stable_star`,
`OpenCTT.Concurrency.star_trans`, `OpenCTT.Concurrency.stable_other_of_steps`.
`OpenCTT.Concurrency.Opening` defines `OpenCTT.Concurrency.OpenProtocol`,
`OpenCTT.Concurrency.OpenProtocol.Valid`, `OpenCTT.Concurrency.OpenedStep` and
`OpenCTT.Concurrency.openedStep_invariant`.
`OpenCTT.Concurrency.SharedQueue` defines `OpenCTT.Concurrency.Event`,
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
`OpenCTT.Concurrency.linearises_reply_at`. `OpenCTT.Concurrency.Cell`
connects the cell rule to shared queues:
`OpenCTT.Concurrency.serverSystem`,
`OpenCTT.Concurrency.oneRequest_thread_stable`,
`OpenCTT.Concurrency.oneRequest_interference_stable`,
`OpenCTT.Concurrency.oneRequest_interference_star_stable`,
`OpenCTT.Concurrency.boundaryRun_invariant`,
`OpenCTT.Concurrency.serverQueue`, `OpenCTT.Concurrency.serverQueue_valid`
and `OpenCTT.Concurrency.serverQueue_interference_stable`.

`OpenCTT.Concurrency.Assessment` documents the step-indexing assessment: no
step index is needed in the shared-queue model or the frozen client proofs; the
shared predicates are plain proposition-valued predicates on concrete states
and traces are finite inductives. Its checkable witnesses are
`OpenCTT.Concurrency.InvApprox`,
`OpenCTT.Concurrency.invApprox_eq_of_stable`,
`OpenCTT.Concurrency.mixedStar_invariant` and
`OpenCTT.Concurrency.clientRun_invariant`.
`OpenCTT.Examples.Concurrency` provides the counted bounded FIFO queue model
(`OpenCTT.ConcurrencyExample.Thread`,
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
`OpenCTT.ConcurrencyExample.queueSharedQueue_valid`), the cell instance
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
validate the documented assessment; the package does not claim a step-indexed
program logic or a general concurrency liveness theorem.

### Bridge and axiom audit

`bridge/` is a separate integration target `OpenCTTBridge` over
`imperative-ctt` pinned at
`1c8a8999af5b8914c389d64ee2dfa59ddf3f9e1a`. `OpenCTTBridge.ImperativeCTT`
recovers agreement between `OpenCTT.Same` and the imperative model's procedure
equality (`OpenCTTBridge.same_imperative_iff_procEq`) and common-realisation
uniqueness (`OpenCTTBridge.procEq_iff_exists_common_realises_via_model`,
`OpenCTTBridge.exists_unique_common_realises_of_procEq_via_model`), together
with the empty-domain results
(`OpenCTTBridge.realises_imperative_empty_iff`,
`OpenCTTBridge.same_empty_iff_wellFormed`,
`OpenCTTBridge.procEq_iff_wellFormed_of_empty_domain_via_model`,
`OpenCTTBridge.exists_common_realises_of_empty_domain_via_model`). The
empty-domain case is the vacuous edge case: empirical demonstrations require an
inhabited input domain.

`OpenCTT.Tests.Axioms` prints `#print axioms` for every exported top-level
declaration of the 37 theory and example modules: 553 entries, comprising 298
theorems and 255 definitions, structures, inductives and abbrevs, with no
private or compiler-generated names and no duplicates.
`OpenCTT.Refinement.Axioms` prints the refinement-only subset, and
`bridge/OpenCTTBridge/Tests/Axioms.lean` has the nine-entry bridge census. Every
audited declaration must stay within the allowed axioms `propext`,
`Classical.choice` and `Quot.sound`, with no `sorryAx`.

## Build and replay

Lean builds and checks run on a Cloud worker, not on the development host:

```bash
lake build                      # default OpenCTT target; builds all modules and prints the axiom census
cd bridge && lake build         # OpenCTTBridge target over the pinned imperative-ctt
```

The default `lake build` compiles the whole module tree because `OpenCTT.lean`
imports every module under `OpenCTT/`, including `OpenCTT.Tests.Axioms`. A
clean build (a worker checkout with no `.lake` build directory) prints the full
`#print axioms` census from `OpenCTT/Tests/Axioms.lean` and the refinement
census from `OpenCTT/Refinement/Axioms.lean`. The bridge build prints the audit
from `bridge/OpenCTTBridge/Tests/Axioms.lean`.

Exact pins:

- Lean `4.35.0` (`lean-toolchain` and `bridge/lean-toolchain`)
- `imperative-ctt` `1c8a8999af5b8914c389d64ee2dfa59ddf3f9e1a` (`bridge/lakefile.toml`)

`lake update` and `lake upgrade` are not used; change the pinned revision in
`bridge/lakefile.toml`. The bridge manifest is generated by Lake on first build
and is not tracked.
