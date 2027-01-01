/-
The separate directed refinement preorder on inhabited specifications and its
laws.
-/

import OpenCTT.Refinement.Specification

namespace OpenCTT.Refinement

/-- The inhabited specifications: contracts permitting at least one behaviour. -/
def NonemptySpec (V : Type) : Type := {S : Spec V // ∃ a : V, S.allowed a}

/-- `T` refines `S` when every behaviour `T` permits is permitted by `S`. -/
def Refines {V : Type} (T S : NonemptySpec V) : Prop := ∀ a : V, T.1.allowed a → S.1.allowed a

/-- Reflexivity of the refinement preorder. -/
theorem refines_refl {V : Type} (S : NonemptySpec V) : Refines S S := by
  intro a ha
  exact ha

/-- Transitivity of the refinement preorder. -/
theorem refines_trans {V : Type} {R S T : NonemptySpec V} (h₁ : Refines R S) (h₂ : Refines S T) : Refines R T := by
  intro a ha
  exact h₂ a (h₁ a ha)

/-- Mutual refinement gives pointwise equivalence of allowed behaviours. -/
theorem refines_antisymm {V : Type} {S T : NonemptySpec V} (h₁ : Refines S T) (h₂ : Refines T S) (a : V) : S.1.allowed a ↔ T.1.allowed a := by
  exact ⟨h₁ a, h₂ a⟩

/-- An implementation of a more precise contract resolves the coarser one. -/
theorem resolves_of_refines {V : Type} {L : Model V} {S T : NonemptySpec V} {p : L.Prog} (hTS : Refines T S) (hp : Resolves L T.1 p) : Resolves L S.1 p := by
  rcases hp with ⟨a, hpa, hTa⟩
  exact ⟨a, hpa, hTS a hTa⟩

/-- A model realising a precise contract realises any coarser contract. -/
theorem realisesSpec_of_refines {V : Type} {L : Model V} {S T : NonemptySpec V} (hTS : Refines T S) (h : RealisesSpec L T.1) : RealisesSpec L S.1 := by
  rcases h with ⟨p, hp⟩
  exact ⟨p, resolves_of_refines hTS hp⟩

/-- Refinement is exactly preservation of resolution across every model and
program. -/
theorem refines_iff_all_implementations {V : Type} (S T : NonemptySpec V) : Refines T S ↔ ∀ (L : Model V) (p : L.Prog), Resolves L T.1 p → Resolves L S.1 p := by
  constructor
  · intro h L p hp
    exact resolves_of_refines h hp
  · intro h a hTa
    have hres : Resolves (pointModel a) T.1 () := ⟨a, rfl, hTa⟩
    rcases h (pointModel a) () hres with ⟨b, hb, hSb⟩
    rw [hb] at hSb
    exact hSb

/-- A singleton contract refines `S` exactly when its behaviour is allowed by
`S`. -/
theorem refines_singleton_iff {V : Type} (S : NonemptySpec V) (a : V) : Refines (⟨Spec.singleton a, ⟨a, rfl⟩⟩ : NonemptySpec V) S ↔ S.1.allowed a := by
  constructor
  · intro h
    exact h a rfl
  · intro h b hb
    rw [hb]
    exact h

/-- Resolving `S` is exactly realising a behaviour whose singleton contract
refines `S`. -/
theorem resolves_iff_singleton_refines {V : Type} {L : Model V} (S : NonemptySpec V) (p : L.Prog) : Resolves L S.1 p ↔ ∃ a : V, L.realises p a ∧ Refines (⟨Spec.singleton a, ⟨a, rfl⟩⟩ : NonemptySpec V) S := by
  constructor
  · rintro ⟨a, hpa, hSa⟩
    exact ⟨a, hpa, (refines_singleton_iff S a).mpr hSa⟩
  · rintro ⟨a, hpa, hr⟩
    exact ⟨a, hpa, (refines_singleton_iff S a).mp hr⟩

end OpenCTT.Refinement
