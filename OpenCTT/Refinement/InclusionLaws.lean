/-
Laws that follow from permitted-behaviour type inclusion and model support
inclusion.
-/

import OpenCTT.Core.Support
import OpenCTT.Refinement.Specification

namespace OpenCTT.Refinement

/-- Reflexivity of permitted-behaviour type inclusion. -/
theorem specIncluded_refl {V : Type} (S : Spec V) : SpecIncluded S S := by
  intro a ha
  exact ha

/-- Transitivity of permitted-behaviour type inclusion. -/
theorem specIncluded_trans {V : Type} {R S T : Spec V} (h₁ : SpecIncluded R S) (h₂ : SpecIncluded S T) : SpecIncluded R T := by
  intro a ha
  exact h₂ a (h₁ a ha)

/-- Type inclusion is inclusion of permitted-behaviour subtypes. -/
theorem specIncluded_iff_typeInclusion {V : Type} (S T : Spec V) : SpecIncluded S T ↔ ∀ x : SpecType S, ∃ y : SpecType T, y.1 = x.1 := by
  constructor
  · intro h x
    exact ⟨⟨x.1, h x.1 x.2⟩, rfl⟩
  · intro h a ha
    rcases h ⟨a, ha⟩ with ⟨y, hy⟩
    have hya : y.1 = a := hy
    rw [← hya]
    exact y.2

/-- Weakening a contract preserves deterministic resolution pointwise. -/
theorem resolves_of_specIncluded {V : Type} {L : Model V} {S T : Spec V} {p : L.Prog} (hST : SpecIncluded S T) (hp : Resolves L S p) : Resolves L T p := by
  rcases hp with ⟨a, hpa, hSa⟩
  exact ⟨a, hpa, hST a hSa⟩

/-- Weakening a contract preserves specification realisation. -/
theorem realisesSpec_of_specIncluded {V : Type} {L : Model V} {S T : Spec V} (hST : SpecIncluded S T) (h : RealisesSpec L S) : RealisesSpec L T := by
  rcases h with ⟨p, hp⟩
  exact ⟨p, resolves_of_specIncluded hST hp⟩

/-- Model support inclusion transports realisation of a fixed contract. -/
theorem realisesSpec_of_supportsSubset {V : Type} {L M : Model V} {S : Spec V} (hLM : SupportsSubset L M) (h : RealisesSpec L S) : RealisesSpec M S := by
  rcases h with ⟨p, a, hpa, hSa⟩
  rcases hLM (show Supports L a from ⟨p, hpa⟩) with ⟨q, hqa⟩
  exact ⟨q, a, hqa, hSa⟩

end OpenCTT.Refinement
