/-
Concrete models and specifications on `Bool`, counterexamples separating type
inclusion from the refinement preorder, and witnesses for the refinement
vocabulary and laws.
-/

import OpenCTT.Core.Realisation
import OpenCTT.Core.Support
import OpenCTT.Refinement.Specification
import OpenCTT.Refinement.InclusionLaws
import OpenCTT.Refinement.Preorder

namespace OpenCTT.Refinement.Examples

/-- The total model on `Bool` with one program per behaviour. -/
def fullBoolModel : Model Bool where
  Prog := Bool
  realises p a := p = a
  unique h₁ h₂ := h₁.symm.trans h₂

/-- The model on `Bool` whose only program realises `true`. -/
def trueOnlyBoolModel : Model Bool where
  Prog := Unit
  realises _ a := a = true
  unique h₁ h₂ := h₁.trans h₂.symm

/-- The model on `Bool` where only the program `true` is supported. -/
def partialBoolModel : Model Bool where
  Prog := Bool
  realises p a := p = true ∧ a = true
  unique h₁ h₂ := h₁.2.trans h₂.2.symm

/-- The singleton contract allowing only `true`. -/
def specTrue : Spec Bool := Spec.singleton true

/-- The singleton contract allowing only `false`. -/
def specFalse : Spec Bool := Spec.singleton false

/-- The nondeterministic contract allowing both `true` and `false`. -/
def specChoice : Spec Bool where
  allowed a := a = true ∨ a = false

/-- No model program realises both `true` and `false`. -/
theorem no_model_program_two_behaviours (L : Model Bool) (p : L.Prog) : ¬ (L.realises p true ∧ L.realises p false) := by
  rintro ⟨h₁, h₂⟩
  exact absurd (L.unique h₁ h₂) (by decide)

/-- Both branches of the nondeterministic contract are resolved by
deterministic implementations. -/
theorem choice_resolved_by_two_implementations : Resolves fullBoolModel specChoice true ∧ Resolves fullBoolModel specChoice false := by
  exact ⟨⟨true, rfl, Or.inl rfl⟩, ⟨false, rfl, Or.inr rfl⟩⟩

/-- Type inclusion does not lift realisation from a weaker contract to a
stronger one. -/
theorem inclusion_does_not_lift_implementation : SpecIncluded specFalse specChoice ∧ RealisesSpec trueOnlyBoolModel specChoice ∧ ¬ RealisesSpec trueOnlyBoolModel specFalse := by
  refine ⟨fun _ h => Or.inr h, ⟨(), true, rfl, Or.inl rfl⟩, ?_⟩
  rintro ⟨_, a, ha, hSa⟩
  change a = true at ha
  change a = false at hSa
  rw [ha] at hSa
  cases hSa

/-- The empty contract is included in every contract, admits no deterministic
implementation, and is not refined by any singleton. -/
theorem empty_included_without_implementation : SpecIncluded (Spec.empty Bool) specTrue ∧ (∀ (L : Model Bool) (p : L.Prog), ¬ Resolves L (Spec.empty Bool) p) ∧ (∀ a : Bool, ¬ (∀ b : Bool, (Spec.singleton a).allowed b → (Spec.empty Bool).allowed b)) ∧ Resolves fullBoolModel specTrue true := by
  refine ⟨fun _ h => False.elim h, ?_, ?_, ⟨true, rfl, rfl⟩⟩
  · intro L p hp
    rcases hp with ⟨a, _, hSa⟩
    exact hSa
  · intro a h
    exact h a rfl

/-- An unsupported program has its realised behaviours vacuously included in a
contract without resolving it. -/
theorem unsupported_program_included_without_resolution : (∀ a : Bool, partialBoolModel.realises false a → specChoice.allowed a) ∧ ¬ Resolves partialBoolModel specChoice false := by
  refine ⟨?_, ?_⟩
  · intro a ha
    exact Or.inl ha.2
  · rintro ⟨a, hpa, _⟩
    cases hpa.1

/-- Inclusion in the weakening direction is not refinement in the separate
preorder. -/
theorem inclusion_not_refinement : SpecIncluded specFalse specChoice ∧ ¬ Refines (⟨specChoice, ⟨true, Or.inl rfl⟩⟩ : NonemptySpec Bool) (⟨specFalse, ⟨false, rfl⟩⟩ : NonemptySpec Bool) := by
  refine ⟨fun _ h => Or.inr h, ?_⟩
  intro h
  have ht := h true (Or.inl rfl)
  cases ht

example : Spec Bool := Spec.singleton true

example : (Spec.singleton true).allowed true := rfl

example : ¬ (Spec.singleton true).allowed false := by intro h; cases h

example : ¬ (Spec.empty Bool).allowed true := by intro h; exact h

example : SpecType (Spec.singleton true) := ⟨true, rfl⟩

example : SpecIncluded specTrue specChoice := fun _ h => Or.inl h

example : ResolvesTo fullBoolModel specTrue true true := ⟨rfl, rfl⟩

example : Resolves fullBoolModel specTrue true := ⟨true, rfl, rfl⟩

example : RealisesSpec fullBoolModel specTrue := ⟨true, true, rfl, rfl⟩

example : (pointModel true).realises () true := rfl

example : Supports (pointModel true) true := ⟨(), rfl⟩

example : true = true := resolvesTo_unique (L := fullBoolModel) (S := specTrue) (p := true) (a := true) (b := true) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩

example : Resolves fullBoolModel specTrue true ↔ ProgramSupported fullBoolModel true ∧ ∀ a, fullBoolModel.realises true a → specTrue.allowed a := resolves_iff_supported_and_included

example : Resolves fullBoolModel specTrue true := ⟨true, rfl, rfl⟩

example : ProgramSupported fullBoolModel true ∧ ∀ a, fullBoolModel.realises true a → specTrue.allowed a := by exact ⟨⟨true, rfl⟩, fun a ha => ha.symm⟩

example : RealisesSpec fullBoolModel specTrue ↔ ∃ a : Bool, specTrue.allowed a ∧ Supports fullBoolModel a := realisesSpec_iff_exists_allowed_supports

example : ∃ a : Bool, specTrue.allowed a ∧ Supports fullBoolModel a := ⟨true, rfl, true, rfl⟩

example : Resolves fullBoolModel (Spec.singleton true) true ↔ fullBoolModel.realises true true := resolves_singleton_iff

example : SpecIncluded specTrue specTrue := specIncluded_refl specTrue

example : SpecIncluded specFalse specChoice := specIncluded_trans (specIncluded_refl specFalse) (fun _ h => Or.inr h)

example : SpecIncluded specTrue specChoice := fun _ h => Or.inl h

example : ∀ x : SpecType specTrue, ∃ y : SpecType specChoice, y.1 = x.1 := fun x => ⟨⟨x.1, Or.inl x.2⟩, rfl⟩

example : SpecIncluded specTrue specChoice ↔ ∀ x : SpecType specTrue, ∃ y : SpecType specChoice, y.1 = x.1 := specIncluded_iff_typeInclusion specTrue specChoice

example : Resolves fullBoolModel specChoice true := resolves_of_specIncluded (L := fullBoolModel) (S := specTrue) (T := specChoice) (p := true) (fun _ h => Or.inl h) ⟨true, rfl, rfl⟩

example : RealisesSpec fullBoolModel specChoice := realisesSpec_of_specIncluded (L := fullBoolModel) (S := specTrue) (T := specChoice) (fun _ h => Or.inl h) ⟨true, true, rfl, rfl⟩

example : SupportsSubset trueOnlyBoolModel fullBoolModel := fun {a} ha => by rcases ha with ⟨_, h⟩; exact ⟨true, h.symm⟩

example : RealisesSpec fullBoolModel specTrue := realisesSpec_of_supportsSubset (L := trueOnlyBoolModel) (M := fullBoolModel) (S := specTrue) (fun {a} ha => by rcases ha with ⟨_, h⟩; exact ⟨true, h.symm⟩) ⟨(), true, rfl, rfl⟩

example : NonemptySpec Bool := ⟨specTrue, ⟨true, rfl⟩⟩

example : Refines ⟨specTrue, ⟨true, rfl⟩⟩ ⟨specChoice, ⟨true, Or.inl rfl⟩⟩ := fun _ h => Or.inl h

example : Refines ⟨specTrue, ⟨true, rfl⟩⟩ ⟨specTrue, ⟨true, rfl⟩⟩ := refines_refl _

example : Refines (⟨specFalse, ⟨false, rfl⟩⟩ : NonemptySpec Bool) (⟨specChoice, ⟨true, Or.inl rfl⟩⟩ : NonemptySpec Bool) := refines_trans (R := ⟨specFalse, ⟨false, rfl⟩⟩) (S := ⟨specFalse, ⟨false, rfl⟩⟩) (T := ⟨specChoice, ⟨true, Or.inl rfl⟩⟩) (fun _ h => h) (fun _ h => Or.inr h)

example : specChoice.allowed true ↔ specChoice.allowed true := refines_antisymm (S := ⟨specChoice, ⟨true, Or.inl rfl⟩⟩) (T := ⟨specChoice, ⟨true, Or.inl rfl⟩⟩) (refines_refl _) (refines_refl _) true

example : Resolves fullBoolModel specChoice false := resolves_of_refines (L := fullBoolModel) (S := ⟨specChoice, ⟨true, Or.inl rfl⟩⟩) (T := ⟨specFalse, ⟨false, rfl⟩⟩) (p := false) (fun _ h => Or.inr h) ⟨false, rfl, rfl⟩

example : RealisesSpec fullBoolModel specChoice := realisesSpec_of_refines (L := fullBoolModel) (S := ⟨specChoice, ⟨true, Or.inl rfl⟩⟩) (T := ⟨specFalse, ⟨false, rfl⟩⟩) (fun _ h => Or.inr h) ⟨false, false, rfl, rfl⟩

example : Refines (⟨specFalse, ⟨false, rfl⟩⟩ : NonemptySpec Bool) (⟨specChoice, ⟨true, Or.inl rfl⟩⟩ : NonemptySpec Bool) := fun _ h => Or.inr h

example : Resolves fullBoolModel specChoice false := (refines_iff_all_implementations (⟨specChoice, ⟨true, Or.inl rfl⟩⟩ : NonemptySpec Bool) (⟨specFalse, ⟨false, rfl⟩⟩ : NonemptySpec Bool)).mp (fun _ h => Or.inr h) fullBoolModel false ⟨false, rfl, rfl⟩

example : Refines (⟨Spec.singleton true, ⟨true, rfl⟩⟩ : NonemptySpec Bool) (⟨specChoice, ⟨true, Or.inl rfl⟩⟩ : NonemptySpec Bool) ↔ (⟨specChoice, ⟨true, Or.inl rfl⟩⟩ : NonemptySpec Bool).1.allowed true := refines_singleton_iff (⟨specChoice, ⟨true, Or.inl rfl⟩⟩ : NonemptySpec Bool) true

example : Refines (⟨Spec.singleton true, ⟨true, rfl⟩⟩ : NonemptySpec Bool) (⟨specChoice, ⟨true, Or.inl rfl⟩⟩ : NonemptySpec Bool) := fun _ h => Or.inl h

example : (⟨specChoice, ⟨true, Or.inl rfl⟩⟩ : NonemptySpec Bool).1.allowed true := Or.inl rfl

example : Resolves fullBoolModel specChoice false ↔ ∃ a : Bool, fullBoolModel.realises false a ∧ Refines (⟨Spec.singleton a, ⟨a, rfl⟩⟩ : NonemptySpec Bool) (⟨specChoice, ⟨true, Or.inl rfl⟩⟩ : NonemptySpec Bool) := resolves_iff_singleton_refines (L := fullBoolModel) (⟨specChoice, ⟨true, Or.inl rfl⟩⟩ : NonemptySpec Bool) false

example : ∃ a : Bool, fullBoolModel.realises false a ∧ Refines (⟨Spec.singleton a, ⟨a, rfl⟩⟩ : NonemptySpec Bool) (⟨specChoice, ⟨true, Or.inl rfl⟩⟩ : NonemptySpec Bool) := ⟨false, rfl, fun _ h => Or.inr h⟩

example : fullBoolModel.realises true true := rfl

example : Supports fullBoolModel false := ⟨false, rfl⟩

example : trueOnlyBoolModel.realises () true := rfl

example : ¬ Supports trueOnlyBoolModel false := by rintro ⟨_, h⟩; cases h

example : partialBoolModel.realises true true := ⟨rfl, rfl⟩

example : ¬ ProgramSupported partialBoolModel false := by rintro ⟨a, ha⟩; cases ha.1

example : specTrue.allowed true := rfl

example : specFalse.allowed false := rfl

example : specChoice.allowed true ∧ specChoice.allowed false := ⟨Or.inl rfl, Or.inr rfl⟩

example : ¬ (fullBoolModel.realises true true ∧ fullBoolModel.realises true false) := no_model_program_two_behaviours fullBoolModel true

example : Resolves fullBoolModel specChoice true := ⟨true, rfl, Or.inl rfl⟩

example : Resolves fullBoolModel specChoice false := ⟨false, rfl, Or.inr rfl⟩

example : SpecIncluded specFalse specChoice := fun _ h => Or.inr h

example : RealisesSpec trueOnlyBoolModel specChoice := ⟨(), true, rfl, Or.inl rfl⟩

example : ¬ RealisesSpec trueOnlyBoolModel specFalse := by
  rintro ⟨_, a, ha, hSa⟩
  change a = true at ha
  change a = false at hSa
  rw [ha] at hSa
  cases hSa

example : SpecIncluded (Spec.empty Bool) specTrue := fun _ h => False.elim h

example : ∀ (L : Model Bool) (p : L.Prog), ¬ Resolves L (Spec.empty Bool) p := by intro L p hp; rcases hp with ⟨a, _, hSa⟩; exact hSa

example : ∀ a : Bool, ¬ (∀ b : Bool, (Spec.singleton a).allowed b → (Spec.empty Bool).allowed b) := by intro a h; exact h a rfl

example : Resolves fullBoolModel specTrue true := ⟨true, rfl, rfl⟩

example : ∀ a : Bool, partialBoolModel.realises false a → specChoice.allowed a := by intro a ha; exact Or.inl ha.2

example : ¬ Resolves partialBoolModel specChoice false := by rintro ⟨a, hpa, _⟩; cases hpa.1

example : ¬ Refines (⟨specChoice, ⟨true, Or.inl rfl⟩⟩ : NonemptySpec Bool) (⟨specFalse, ⟨false, rfl⟩⟩ : NonemptySpec Bool) := by
  intro h
  have ht := h true (Or.inl rfl)
  cases ht

example : Refines (⟨specTrue, ⟨true, rfl⟩⟩ : NonemptySpec Bool) (⟨specChoice, ⟨true, Or.inl rfl⟩⟩ : NonemptySpec Bool) := fun _ h => Or.inl h

end OpenCTT.Refinement.Examples
