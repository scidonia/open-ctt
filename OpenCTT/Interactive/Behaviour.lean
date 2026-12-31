/-
History-based behaviours for partial machines. Realisation quantifies over every
finite history and next request, never over terminating runs conditionally.
-/

import OpenCTT.Interactive.Machine

namespace OpenCTT
namespace Interactive

/-- A deterministic response behaviour: the reply to request `i` after history
`h`. -/
abbrev Behaviour (I O : Type) := List I → I → O

/-- A state realises a behaviour when after every finite history and next
request the run succeeds with the behaviour's reply. -/
def Realises (M : Machine I O) (s : M.State) (σ : Behaviour I O) : Prop :=
  ∀ (h : List I) (i : I), LastReply M s h i (σ h i)

/-- Behaviour uniqueness from determinism of the machine. -/
theorem realises_unique {M : Machine I O} {s : M.State} {σ τ : Behaviour I O}
    (hσ : Realises M s σ) (hτ : Realises M s τ) : σ = τ := by
  funext h i
  exact lastReply_det (hσ h i) (hτ h i)

/-- Behaviour after consuming request `i`. -/
def residual (σ : Behaviour I O) (i : I) : Behaviour I O :=
  fun h j => σ (i :: h) j

/-- A transition makes the successor realise the residual behaviour. -/
theorem realises_residual_of_step {M : Machine I O} {s s' : M.State}
    {i : I} {o : O} {σ : Behaviour I O}
    (hσ : Realises M s σ) (hstep : M.step s i o s') :
    Realises M s' (residual σ i) := by
  intro h j
  have hfull : LastReply M s (i :: h) j (σ (i :: h) j) := hσ (i :: h) j
  rcases hfull with ⟨s_pre, s_after, hr, hst⟩
  cases hr with
  | cons hfirst htail =>
      obtain ⟨_, hs⟩ := M.deterministic hfirst hstep
      rw [hs] at htail
      exact ⟨s_pre, s_after, htail, hst⟩

/-- Realisation from the empty history gives an immediate transition. -/
theorem realises_head_step {M : Machine I O} {s : M.State} {σ : Behaviour I O}
    (hσ : Realises M s σ) (i : I) :
    ∃ s', M.step s i (σ [] i) s' :=
  (lastReply_nil_iff).mp (hσ [] i)

end Interactive
end OpenCTT
