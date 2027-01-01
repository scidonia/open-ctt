/-
Nondeterministic specifications as set-valued contracts on a carrier, deterministic
choice-resolving implementations, and the basic resolution lemmas.
-/

import OpenCTT.Core.Realisation

namespace OpenCTT.Refinement

/-- A nondeterministic specification: a contract on a carrier `V`, permitting
some set of behaviours. -/
structure Spec (V : Type) where
  allowed : V → Prop

/-- The singleton contract permitting exactly the behaviour `a`. -/
def Spec.singleton {V : Type} (a : V) : Spec V where allowed b := b = a

/-- The empty contract, permitting no behaviour. -/
def Spec.empty (V : Type) : Spec V where allowed _ := False

/-- The type of behaviours permitted by a specification. -/
def SpecType {V : Type} (S : Spec V) : Type := {a : V // S.allowed a}

/-- Type inclusion of permitted behaviours: `S` permits only what `T` permits. -/
def SpecIncluded {V : Type} (S T : Spec V) : Prop := ∀ a : V, S.allowed a → T.allowed a

/-- A program resolves a contract to a specific permitted behaviour. -/
def ResolvesTo {V : Type} (L : Model V) (S : Spec V) (p : L.Prog) (a : V) : Prop :=
  L.realises p a ∧ S.allowed a

/-- A program resolves a contract if it resolves it to some permitted behaviour. -/
def Resolves {V : Type} (L : Model V) (S : Spec V) (p : L.Prog) : Prop :=
  ∃ a : V, ResolvesTo L S p a

/-- A model realises a contract if it has a program resolving it. -/
def RealisesSpec {V : Type} (L : Model V) (S : Spec V) : Prop := ∃ p : L.Prog, Resolves L S p

/-- The total singleton model whose unique program realises exactly the
behaviour `a`. -/
def pointModel {V : Type} (a : V) : Model V where
  Prog := Unit
  realises _ b := b = a
  unique h₁ h₂ := h₁.trans h₂.symm

/-- A deterministic program resolves a contract to at most one behaviour. -/
theorem resolvesTo_unique {V : Type} {L : Model V} {S : Spec V} {p : L.Prog} {a b : V}
    (ha : ResolvesTo L S p a) (hb : ResolvesTo L S p b) : a = b := by
  exact L.unique ha.1 hb.1

/-- Resolution is support of the program together with inclusion of its realised
behaviours in the contract. -/
theorem resolves_iff_supported_and_included {V : Type} {L : Model V} {S : Spec V}
    {p : L.Prog} :
    Resolves L S p ↔ ProgramSupported L p ∧ ∀ a : V, L.realises p a → S.allowed a := by
  unfold Resolves ResolvesTo ProgramSupported
  constructor
  · rintro ⟨a, hpa, hSa⟩
    refine ⟨⟨a, hpa⟩, ?_⟩
    intro b hpb
    have hba : b = a := L.unique hpb hpa
    rw [hba]
    exact hSa
  · rintro ⟨⟨a, hpa⟩, hall⟩
    exact ⟨a, hpa, hall a hpa⟩

/-- A contract is realisable exactly when some allowed behaviour is supported. -/
theorem realisesSpec_iff_exists_allowed_supports {V : Type} {L : Model V} {S : Spec V} :
    RealisesSpec L S ↔ ∃ a : V, S.allowed a ∧ Supports L a := by
  unfold RealisesSpec Resolves ResolvesTo Supports
  constructor
  · rintro ⟨p, a, hpa, hSa⟩
    exact ⟨a, hSa, p, hpa⟩
  · rintro ⟨a, hSa, p, hpa⟩
    exact ⟨p, a, hpa, hSa⟩

/-- Resolving the singleton contract for `a` is exactly realising `a`. -/
theorem resolves_singleton_iff {V : Type} {L : Model V} {p : L.Prog} {a : V} :
    Resolves L (Spec.singleton a) p ↔ L.realises p a := by
  unfold Resolves ResolvesTo
  constructor
  · rintro ⟨b, hpb, hba⟩
    change b = a at hba
    rw [hba] at hpb
    exact hpb
  · intro hpa
    exact ⟨a, hpa, rfl⟩

end OpenCTT.Refinement
