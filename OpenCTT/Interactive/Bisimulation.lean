/-
Coinductive bisimulation of deterministic partial machines: unfolding,
heterogeneous symmetry and transitivity, and self-membership characterised by
responsiveness.
-/

import OpenCTT.Interactive.GreatestFixpoint
import OpenCTT.Interactive.Machine

namespace OpenCTT
namespace Interactive

variable {I O : Type}

/-- One coinductive step: every common request has a common response and
related successors. -/
def BisimTransformer (M₁ M₂ : Machine I O) :
    ((M₁.State × M₂.State) → Prop) → (M₁.State × M₂.State) → Prop :=
  fun R p => ∀ i : I, ∃ o : O, ∃ s' : M₁.State, ∃ t' : M₂.State,
    M₁.step p.1 i o s' ∧ M₂.step p.2 i o t' ∧ R (s', t')

/-- Coinductive equality of states of two machines. -/
def Bisim (M₁ M₂ : Machine I O) (s : M₁.State) (t : M₂.State) : Prop :=
  gfp (BisimTransformer M₁ M₂) (s, t)

/-- The bisimulation transformer is monotone. -/
theorem bisimTransformer_mono (M₁ M₂ : Machine I O) :
    PredMono (BisimTransformer M₁ M₂) := by
  intro R S hRS p hp i
  rcases hp i with ⟨o, s', t', h₁, h₂, hR⟩
  exact ⟨o, s', t', h₁, h₂, hRS (s', t') hR⟩

/-- Unfolding of `Bisim`. -/
theorem bisim_unfold (M₁ M₂ : Machine I O) (s : M₁.State) (t : M₂.State) :
    Bisim M₁ M₂ s t ↔
      ∀ i : I, ∃ o : O, ∃ s' : M₁.State, ∃ t' : M₂.State,
        M₁.step s i o s' ∧ M₂.step t i o t' ∧ Bisim M₁ M₂ s' t' := by
  constructor
  · intro h i
    exact gfp_postfixed (bisimTransformer_mono M₁ M₂) (s, t) h i
  · intro h
    exact gfp_prefixed (bisimTransformer_mono M₁ M₂) (s, t) h

/-- Coinduction for `Bisim`: any post-fixed simulation relation is contained in
`Bisim`. -/
theorem bisim_coind (M₁ M₂ : Machine I O)
    {R : M₁.State → M₂.State → Prop}
    (hR : ∀ s t, R s t →
      ∀ i : I, ∃ o : O, ∃ s' : M₁.State, ∃ t' : M₂.State,
        M₁.step s i o s' ∧ M₂.step t i o t' ∧ R s' t')
    {s : M₁.State} {t : M₂.State} (hst : R s t) : Bisim M₁ M₂ s t :=
  gfp_coind (F := BisimTransformer M₁ M₂) (R := fun p => R p.1 p.2)
    (fun p hp => hR p.1 p.2 hp) hst

/-- Symmetry of coinductive equality, including between different machines. -/
theorem bisim_symm (M₁ M₂ : Machine I O) {s : M₁.State} {t : M₂.State}
    (h : Bisim M₁ M₂ s t) : Bisim M₂ M₁ t s := by
  refine bisim_coind (M₁ := M₂) (M₂ := M₁)
    (R := fun u v => Bisim M₁ M₂ v u) ?_ h
  intro u v huv i
  rcases (bisim_unfold M₁ M₂ v u).mp huv i with ⟨o, v', u', hv, hu, hnext⟩
  exact ⟨o, u', v', hu, hv, hnext⟩

/-- Transitivity of coinductive equality through an intermediate machine. The
two executions of the middle machine are identified by determinism. -/
theorem bisim_trans {M₁ M₂ M₃ : Machine I O}
    {s : M₁.State} {t : M₂.State} {u : M₃.State}
    (h₁ : Bisim M₁ M₂ s t) (h₂ : Bisim M₂ M₃ t u) : Bisim M₁ M₃ s u := by
  refine bisim_coind (M₁ := M₁) (M₂ := M₃)
    (R := fun x z => ∃ y : M₂.State, Bisim M₁ M₂ x y ∧ Bisim M₂ M₃ y z) ?_
    (s := s) (t := u) ⟨t, h₁, h₂⟩
  intro x z hrel i
  rcases hrel with ⟨y, hxy, hyz⟩
  rcases (bisim_unfold M₁ M₂ x y).mp hxy i with
    ⟨o₁, x', y', hxstep, hystep₁, hxy'⟩
  rcases (bisim_unfold M₂ M₃ y z).mp hyz i with
    ⟨o₂, y'', z', hystep₂, hzstep, hyz'⟩
  obtain ⟨ho, hyeq⟩ := M₂.deterministic hystep₁ hystep₂
  rw [ho] at hxstep
  rw [hyeq] at hxy'
  exact ⟨o₂, x', z', hxstep, hzstep, y'', hxy', hyz'⟩

/-- A transition preserves self-bisimilarity in a deterministic machine. -/
theorem bisim_self_step {M : Machine I O} {a a' : M.State} {i : I} {o : O}
    (hstep : M.step a i o a') (hb : Bisim M M a a) : Bisim M M a' a' := by
  rcases (bisim_unfold M M a a).mp hb i with
    ⟨o₁, s₁, s₂, hs₁, hs₂, hb12⟩
  obtain ⟨_, heq₁⟩ := M.deterministic hstep hs₁
  obtain ⟨_, heq₂⟩ := M.deterministic hstep hs₂
  rw [← heq₁, ← heq₂] at hb12
  exact hb12

/-- Self-bisimilarity propagates along reachable states. -/
theorem bisim_self_of_reachable {M : Machine I O} :
    ∀ {s t : M.State}, Reachable M s t → Bisim M M s s → Bisim M M t t
  | _, _, Reachable.refl _, hb => hb
  | _, _, Reachable.step hstep hreach, hb =>
      bisim_self_of_reachable hreach (bisim_self_step hstep hb)

/-- A state is bisimilar to itself exactly when every reachable state answers
every request in finite time. -/
theorem bisim_self_iff_responsive (M : Machine I O) (s : M.State) :
    Bisim M M s s ↔ Responsive M s := by
  constructor
  · intro hb t hr
    have htt : Bisim M M t t := bisim_self_of_reachable hr hb
    intro i
    rcases (bisim_unfold M M t t).mp htt i with ⟨o, t', _, hstep, _, _⟩
    exact ⟨o, t', hstep⟩
  · intro hresp
    refine bisim_coind (M₁ := M) (M₂ := M)
      (R := fun x y => x = y ∧ Reachable M s x) ?_
      (s := s) (t := s) ⟨rfl, Reachable.refl s⟩
    intro x y hrel i
    rcases hrel with ⟨rfl, hx⟩
    rcases hresp x hx i with ⟨o, x', hstep⟩
    exact ⟨o, x', x', hstep, hstep, ⟨rfl, Reachable.extend hx hstep⟩⟩

/-- With an empty request type, every state is self-bisimilar vacuously. -/
theorem bisim_self_of_isEmpty (M : Machine I O) [IsEmpty I] (s : M.State) :
    Bisim M M s s := by
  refine bisim_coind (M₁ := M) (M₂ := M) (R := fun _ _ => True) ?_
    (s := s) (t := s) trivial
  intro x y _ i
  exact (IsEmpty.false i).elim

end Interactive
end OpenCTT
