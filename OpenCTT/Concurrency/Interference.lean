/-!
Thread-labelled shared-state transition systems, interference from one thread's
viewpoint, pointwise stability, and finite reflexive-transitive relation
closure.
-/

namespace OpenCTT
namespace Concurrency

structure ThreadSystem (Tid : Type) (S : Type) where
      step : Tid → S → S → Prop

def otherSteps {Tid S : Type} (X : ThreadSystem Tid S) (t : Tid) :
      S → S → Prop :=
    fun s s' => ∃ t' : Tid, t' ≠ t ∧ X.step t' s s'

def Stable {S : Type} (P : S → Prop) (R : S → S → Prop) : Prop :=
      ∀ ⦃s s' : S⦄, P s → R s s' → P s'

inductive Star {S : Type} (R : S → S → Prop) : S → S → Prop
      | refl (s : S) : Star R s s
      | step {s s' s'' : S} : R s s' → Star R s' s'' → Star R s s''

theorem stable_star {S : Type} {P : S → Prop} {R : S → S → Prop}
      (h : Stable P R) :
      ∀ ⦃s s' : S⦄, P s → Star R s s' → P s' := by
  intro s s' hp hstar
  refine Star.rec (motive := fun a b _ => P a → P b) ?_ ?_ hstar hp
  · intro x hx
    exact hx
  · intro a b c hrel _ ih ha
    exact ih (h ha hrel)

theorem star_trans {S : Type} {R : S → S → Prop} :
      ∀ ⦃s t u : S⦄, Star R s t → Star R t u → Star R s u := by
  intro s t u hst htu
  refine Star.rec (motive := fun a b _ => Star R b u → Star R a u)
    ?_ ?_ hst htu
  · intro x hx
    exact hx
  · intro a b c hrel _ ih hbc
    exact Star.step hrel (ih hbc)

theorem stable_other_of_steps {Tid S : Type} (X : ThreadSystem Tid S)
      {P : S → Prop} (h : ∀ t : Tid, Stable P (X.step t)) (t : Tid) :
      Stable P (otherSteps X t) := by
  intro s s' hp hother
  rcases hother with ⟨t', hne, hstep⟩
  exact h t' hp hstep

end Concurrency
end OpenCTT
