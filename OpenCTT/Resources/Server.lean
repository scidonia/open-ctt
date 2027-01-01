import OpenCTT.Interactive.Machine

namespace OpenCTT
namespace Resources

open OpenCTT.Interactive

structure Server (I O P Q : Type) where
  State : Type
  Resource : Type
  transfer : State → I → Resource → O → Resource → State → Prop
  deterministic : ∀ {s i c o₁ c₁' s₁ o₂ c₂' s₂},
    transfer s i c o₁ c₁' s₁ → transfer s i c o₂ c₂' s₂ →
      o₁ = o₂ ∧ c₁' = c₂' ∧ s₁ = s₂
  Compatible : Resource → Resource → Prop
  FramePreserved : Resource → Resource → Resource → Prop
  Owned : Resource → Prop
  Handover : Resource → Resource → Prop
  publicState : State → P
  privateRep : State → Q

def Server.toMachine {I O P Q : Type} (S : Server I O P Q) : Machine I O where
  State := S.State × S.Resource
  step x i o y := S.transfer x.1 i x.2 o y.2 y.1
  deterministic := by
    intro x i o₁ y₁ o₂ y₂ h₁ h₂
    rcases x with ⟨s, c⟩
    rcases y₁ with ⟨s₁, c₁'⟩
    rcases y₂ with ⟨s₂, c₂'⟩
    obtain ⟨ho, hc, hs⟩ := S.deterministic h₁ h₂
    have hc' : c₁' = c₂' := hc
    have hs' : s₁ = s₂ := hs
    exact ⟨ho, by rw [hc', hs']⟩

def Boundary {I O P Q : Type} (S : Server I O P Q)
    (s : S.State) (p : P) (q : Q) (owned frame : S.Resource) : Prop :=
  p = S.publicState s ∧ q = S.privateRep s ∧
    S.Owned owned ∧ S.Compatible owned frame

structure BoundaryState {I O P Q : Type} (S : Server I O P Q) where
  state : S.State
  «public» : P
  privateRep : Q
  owned : S.Resource
  frame : S.Resource
  valid : Boundary S state «public» privateRep owned frame

def boundaryStateOf {I O P Q : Type} (S : Server I O P Q)
    (s : S.State) (owned frame : S.Resource)
    (hown : S.Owned owned) (hcomp : S.Compatible owned frame) :
    BoundaryState S :=
  { state := s
    «public» := S.publicState s
    privateRep := S.privateRep s
    owned := owned
    frame := frame
    valid := ⟨rfl, rfl, hown, hcomp⟩ }

def BoundaryStep {I O P Q : Type} (S : Server I O P Q)
    (b b' : BoundaryState S) (i : I) (o : O) : Prop :=
  S.transfer b.state i b.owned o b'.owned b'.state ∧ b'.frame = b.frame

structure PublicObservation (P R : Type) where
  «public» : P
  owned : R
  frame : R

def observeBoundary {I O P Q : Type} (S : Server I O P Q)
    (b : BoundaryState S) : PublicObservation P S.Resource :=
  { «public» := b.«public», owned := b.owned, frame := b.frame }

theorem boundaryStep_public_observation {I O P Q : Type} (S : Server I O P Q)
    {b b₁ b₂ : BoundaryState S} {i : I} {o₁ o₂ : O}
    (h₁ : BoundaryStep S b b₁ i o₁) (h₂ : BoundaryStep S b b₂ i o₂) :
    o₁ = o₂ ∧
      (observeBoundary S b₁).«public» = (observeBoundary S b₂).«public» ∧
      (observeBoundary S b₁).owned = (observeBoundary S b₂).owned ∧
      (observeBoundary S b₁).frame = (observeBoundary S b₂).frame := by
  rcases h₁ with ⟨ht₁, hf₁⟩
  rcases h₂ with ⟨ht₂, hf₂⟩
  obtain ⟨ho, hc, hs⟩ := S.deterministic ht₁ ht₂
  refine ⟨ho, ?_, ?_, ?_⟩
  · rcases b₁.valid with ⟨hp₁, _, _, _⟩
    rcases b₂.valid with ⟨hp₂, _, _, _⟩
    change b₁.«public» = b₂.«public»
    rw [hp₁, hp₂, hs]
  · change b₁.owned = b₂.owned
    exact hc
  · change b₁.frame = b₂.frame
    exact hf₁.trans hf₂.symm

end Resources
end OpenCTT
