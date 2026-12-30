import OpenCTT.Core.Realisation

namespace OpenCTT
namespace Example

/-- A model whose programs are the carrier's own behaviours. -/
def fullBool : Model Bool where
  Prog := Bool
  realises p a := p = a
  unique h₁ h₂ := h₁.symm.trans h₂

/-- A model whose only program realises `true`. -/
def trueOnly : Model Bool where
  Prog := Unit
  realises _ a := a = true
  unique h₁ h₂ := h₁.trans h₂.symm

/-- Constructing two models and composing two `Same` witnesses through
`same_trans`. -/
theorem transitivity_example : Same fullBool fullBool true true := by
  have h₁ : Same fullBool trueOnly true () := ⟨true, rfl, rfl⟩
  have h₂ : Same trueOnly fullBool () true := ⟨true, rfl, rfl⟩
  exact same_trans h₁ h₂

end Example
end OpenCTT
