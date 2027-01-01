/-
Instantiation of the generic `OpenCTT.Model` at machines and their history
behaviours, with agreement against the tagged PER and certified replacement.
-/

import OpenCTT.Interactive.Factorisation
import OpenCTT.Core.Realisation

namespace OpenCTT
namespace Interactive

open OpenCTT

variable {I O : Type}

/-- The generic realisation model whose programs are initialised machine
states and whose behaviours are deterministic response histories. -/
def machineModel (M : Machine I O) : OpenCTT.Model (Behaviour I O) where
  Prog := M.State
  realises := Realises M
  unique := by
    intro p σ τ hσ hτ
    exact realises_unique hσ hτ

/-- Coinductive equality is `OpenCTT.Same` in the machine model. -/
theorem bisim_iff_same (M₁ M₂ : Machine I O) (s : M₁.State) (t : M₂.State) :
    Bisim M₁ M₂ s t ↔ OpenCTT.Same (machineModel M₁) (machineModel M₂) s t :=
  bisim_iff_exists_behaviour M₁ M₂ s t

/-- A machine state has some realised behaviour exactly when it is responsive
at every reachable state. -/
theorem exists_realises_iff_responsive (M : Machine I O) (s : M.State) :
    (∃ σ : Behaviour I O, Realises M s σ) ↔ Responsive M s := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact (bisim_self_iff_responsive M s).mp
      ((bisim_iff_exists_behaviour M M s s).mpr ⟨σ, hσ, hσ⟩)
  · intro hr
    rcases (bisim_iff_exists_behaviour M M s s).mp
      ((bisim_self_iff_responsive M s).mpr hr) with ⟨σ, hσ, _⟩
    exact ⟨σ, hσ⟩

/-- Certified replacement through `OpenCTT.same_iff_realises`: fixing a
realised source behaviour reduces `Same` to the candidate realising it. -/
theorem same_iff_realises_of_certified (M₁ M₂ : Machine I O)
    {s : M₁.State} {t : M₂.State} {σ : Behaviour I O}
    (hσ : Realises M₁ s σ) :
    OpenCTT.Same (machineModel M₁) (machineModel M₂) s t ↔ Realises M₂ t σ :=
  OpenCTT.same_iff_realises (L := machineModel M₁) (M := machineModel M₂)
    (p := s) (q := t) (a := σ) hσ

/-- A language family of machine models over a fixed request/response
interface. -/
def machineFamily {Lang : Type} (M : Lang → Machine I O) :
    Lang → OpenCTT.Model (Behaviour I O) :=
  fun ℓ => machineModel (M ℓ)

/-- Heterogeneous `Same` in a machine family agrees with coinductive equality. -/
theorem taggedRel_machineFamily_iff {Lang : Type} (M : Lang → Machine I O)
    (x y : OpenCTT.Tagged (machineFamily M)) :
    OpenCTT.taggedRel (machineFamily M) x y ↔ Bisim (M x.1) (M y.1) x.2 y.2 :=
  (bisim_iff_same (M x.1) (M y.1) x.2 y.2).symm

/-- Membership of a tagged machine in the tagged PER is responsiveness of its
initial state. -/
theorem taggedPER_machineFamily_mem_iff {Lang : Type} (M : Lang → Machine I O)
    (x : OpenCTT.Tagged (machineFamily M)) :
    OpenCTT.PER.Mem (OpenCTT.taggedPER (machineFamily M)) x ↔
      Responsive (M x.1) x.2 := by
  rw [OpenCTT.taggedPER_mem_iff]
  exact exists_realises_iff_responsive (M x.1) x.2

end Interactive
end OpenCTT
