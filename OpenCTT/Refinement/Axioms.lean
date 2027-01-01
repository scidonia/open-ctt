/-
Axiom census for the refinement modules: `#print axioms` for every exported
theorem of `Specification`, `InclusionLaws`, `Preorder`, and
`Examples.Refinement`.
-/

import OpenCTT.Refinement.Specification
import OpenCTT.Refinement.InclusionLaws
import OpenCTT.Refinement.Preorder
import OpenCTT.Examples.Refinement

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
#print axioms OpenCTT.Refinement.refines_refl
#print axioms OpenCTT.Refinement.refines_trans
#print axioms OpenCTT.Refinement.refines_antisymm
#print axioms OpenCTT.Refinement.resolves_of_refines
#print axioms OpenCTT.Refinement.realisesSpec_of_refines
#print axioms OpenCTT.Refinement.refines_iff_all_implementations
#print axioms OpenCTT.Refinement.refines_singleton_iff
#print axioms OpenCTT.Refinement.resolves_iff_singleton_refines
#print axioms OpenCTT.Refinement.Examples.no_model_program_two_behaviours
#print axioms OpenCTT.Refinement.Examples.choice_resolved_by_two_implementations
#print axioms OpenCTT.Refinement.Examples.inclusion_does_not_lift_implementation
#print axioms OpenCTT.Refinement.Examples.empty_included_without_implementation
#print axioms OpenCTT.Refinement.Examples.unsupported_program_included_without_resolution
#print axioms OpenCTT.Refinement.Examples.inclusion_not_refinement
