/-
Factorisation of coinductive equality through a common history behaviour, and
preservation/reflection of old equalities under adjoining a fresh machine with a
fixed public input domain.
-/

import OpenCTT.Interactive.Bisimulation
import OpenCTT.Interactive.Behaviour

namespace OpenCTT
namespace Interactive

variable {I O : Type}

/-- Along a common history, bisimilar states have bisimilar successors. -/
theorem bisim_runTo_exists (M₁ M₂ : Machine I O) {s : M₁.State} {t : M₂.State}
    (hb : Bisim M₁ M₂ s t) :
    ∀ h : List I, ∃ s' t',
      RunTo M₁ s h s' ∧ RunTo M₂ t h t' ∧ Bisim M₁ M₂ s' t' := by
  intro h
  induction h generalizing s t with
  | nil => exact ⟨s, t, RunTo.nil s, RunTo.nil t, hb⟩
  | cons i rest ih =>
      rcases (bisim_unfold M₁ M₂ s t).mp hb i with
        ⟨o, s', t', hstep₁, hstep₂, hb'⟩
      rcases ih s' t' hb' with ⟨sf, tf, hr₁, hr₂, hbf⟩
      exact ⟨sf, tf, RunTo.cons hstep₁ hr₁, RunTo.cons hstep₂ hr₂, hbf⟩

/-- After any finite history and next request, bisimilar states have a common
last reply. -/
theorem bisim_lastReply_exists (M₁ M₂ : Machine I O) {s : M₁.State} {t : M₂.State}
    (hb : Bisim M₁ M₂ s t) (h : List I) (i : I) :
    ∃ o : O, LastReply M₁ s h i o ∧ LastReply M₂ t h i o := by
  rcases bisim_runTo_exists M₁ M₂ hb h with ⟨s', t', hr₁, hr₂, hb'⟩
  rcases (bisim_unfold M₁ M₂ s' t').mp hb' i with
    ⟨o, s'', t'', hstep₁, hstep₂, _⟩
  exact ⟨o, ⟨s', s'', hr₁, hstep₁⟩, ⟨t', t'', hr₂, hstep₂⟩⟩

/-- Common behaviour obtained from a bisimulation witness, using choice. -/
noncomputable def commonBehaviour (M₁ M₂ : Machine I O) {s : M₁.State} {t : M₂.State}
    (hb : Bisim M₁ M₂ s t) : Behaviour I O :=
  fun h i => Classical.choose (bisim_lastReply_exists M₁ M₂ hb h i)

theorem commonBehaviour_spec (M₁ M₂ : Machine I O) {s : M₁.State} {t : M₂.State}
    (hb : Bisim M₁ M₂ s t) (h : List I) (i : I) :
    LastReply M₁ s h i (commonBehaviour M₁ M₂ hb h i) ∧
      LastReply M₂ t h i (commonBehaviour M₁ M₂ hb h i) :=
  Classical.choose_spec (bisim_lastReply_exists M₁ M₂ hb h i)

/-- Forward factorisation: coinductive equality yields a common realised
behaviour. -/
theorem bisim_implies_realises (M₁ M₂ : Machine I O) {s : M₁.State} {t : M₂.State}
    (hb : Bisim M₁ M₂ s t) :
    Realises M₁ s (commonBehaviour M₁ M₂ hb) ∧
      Realises M₂ t (commonBehaviour M₁ M₂ hb) :=
  ⟨fun h i => (commonBehaviour_spec M₁ M₂ hb h i).1,
    fun h i => (commonBehaviour_spec M₁ M₂ hb h i).2⟩

/-- Sharing a realised behaviour is a post-fixed relation. -/
theorem common_realises_postfixed (M₁ M₂ : Machine I O) :
    ∀ s t,
      (∃ σ : Behaviour I O, Realises M₁ s σ ∧ Realises M₂ t σ) →
      ∀ i : I, ∃ o : O, ∃ s' : M₁.State, ∃ t' : M₂.State,
        M₁.step s i o s' ∧ M₂.step t i o t' ∧
          (∃ σ' : Behaviour I O, Realises M₁ s' σ' ∧ Realises M₂ t' σ') := by
  intro s t ⟨σ, hσ₁, hσ₂⟩ i
  rcases realises_head_step hσ₁ i with ⟨s', hstep₁⟩
  rcases realises_head_step hσ₂ i with ⟨t', hstep₂⟩
  refine ⟨σ [] i, s', t', hstep₁, hstep₂, residual σ i,
    realises_residual_of_step hσ₁ hstep₁, realises_residual_of_step hσ₂ hstep₂⟩

/-- Reverse factorisation: a common realised behaviour yields coinductive
equality. -/
theorem bisim_of_common_realises (M₁ M₂ : Machine I O) {s : M₁.State} {t : M₂.State}
    {σ : Behaviour I O} (hσ₁ : Realises M₁ s σ) (hσ₂ : Realises M₂ t σ) :
    Bisim M₁ M₂ s t :=
  bisim_coind (M₁ := M₁) (M₂ := M₂)
    (R := fun x y => ∃ τ : Behaviour I O, Realises M₁ x τ ∧ Realises M₂ y τ)
    (common_realises_postfixed M₁ M₂) (s := s) (t := t) ⟨σ, hσ₁, hσ₂⟩

/-- The first factorisation theorem: coinductive equality is existence of a
common realised behaviour. -/
theorem bisim_iff_exists_behaviour (M₁ M₂ : Machine I O) (s : M₁.State) (t : M₂.State) :
    Bisim M₁ M₂ s t ↔ ∃ σ : Behaviour I O, Realises M₁ s σ ∧ Realises M₂ t σ := by
  constructor
  · intro hb
    exact ⟨commonBehaviour M₁ M₂ hb, bisim_implies_realises M₁ M₂ hb⟩
  · rintro ⟨σ, hσ₁, hσ₂⟩
    exact bisim_of_common_realises M₁ M₂ hσ₁ hσ₂

/-- Certified replacement: fixing a source behaviour reduces replacement of the
source by a candidate to realising that same behaviour. -/
theorem bisim_iff_realises_of_certified (M₁ M₂ : Machine I O)
    {s : M₁.State} {t : M₂.State} {σ : Behaviour I O}
    (hσ : Realises M₁ s σ) :
    Bisim M₁ M₂ s t ↔ Realises M₂ t σ := by
  constructor
  · intro hb
    rcases (bisim_iff_exists_behaviour M₁ M₂ s t).mp hb with ⟨τ, hτ₁, hτ₂⟩
    have hτeq : τ = σ := realises_unique hτ₁ hσ
    rw [hτeq] at hτ₂
    exact hτ₂
  · intro hτ
    exact (bisim_iff_exists_behaviour M₁ M₂ s t).mpr ⟨σ, hσ, hτ⟩

/-- Adjoin a fresh machine to a family, keeping the public input and response
types fixed. -/
def extendMachines {Lang : Type} (M : Lang → Machine I O) (Fresh : Machine I O) :
    (Lang ⊕ Unit) → Machine I O
  | Sum.inl ℓ => M ℓ
  | Sum.inr _ => Fresh

/-- Old machine equalities are preserved and reflected by adding a fresh
machine. -/
theorem bisim_extend_old_iff {Lang : Type} (M : Lang → Machine I O)
    (Fresh : Machine I O) (ℓ₁ ℓ₂ : Lang)
    (s : (M ℓ₁).State) (t : (M ℓ₂).State) :
    Bisim (extendMachines M Fresh (Sum.inl ℓ₁))
      (extendMachines M Fresh (Sum.inl ℓ₂)) s t ↔ Bisim (M ℓ₁) (M ℓ₂) s t :=
  Iff.rfl

/-- Realisation for an old machine is unchanged by extension. -/
theorem realises_extend_old_iff {Lang : Type} (M : Lang → Machine I O)
    (Fresh : Machine I O) (ℓ : Lang) (s : (M ℓ).State) (σ : Behaviour I O) :
    Realises (extendMachines M Fresh (Sum.inl ℓ)) s σ ↔ Realises (M ℓ) s σ :=
  Iff.rfl

/-- The public request and response types of every extended language are the
same fixed types `I` and `O`. -/
theorem extendMachines_interface {Lang : Type} (M : Lang → Machine I O)
    (Fresh : Machine I O) :
    (∀ ℓ, (extendMachines M Fresh (Sum.inl ℓ)) = M ℓ) ∧
      extendMachines M Fresh (Sum.inr ()) = Fresh :=
  ⟨fun _ => rfl, rfl⟩

end Interactive
end OpenCTT
