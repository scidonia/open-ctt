import OpenCTT.Interactive.Machine

namespace OpenCTT
namespace Linking

open OpenCTT.Interactive

inductive Resume {I O J K : Type}
    (A : Machine (I ⊕ J) (O ⊕ K)) (B : Machine K J) :
    (A.State × B.State) → J → O → (A.State × B.State) → Prop
  | done {a : A.State} {b : B.State} {j : J} {o : O} {a' : A.State} :
      A.step a (Sum.inr j) (Sum.inl o) a' →
        Resume A B (a, b) j o (a', b)
  | again {a : A.State} {b : B.State} {j : J} {k : K} {a₁ : A.State}
      {j' : J} {b₁ : B.State} {o : O} {a' : A.State} {b' : B.State} :
      A.step a (Sum.inr j) (Sum.inr k) a₁ →
      B.step b k j' b₁ →
      Resume A B (a₁, b₁) j' o (a', b') →
        Resume A B (a, b) j o (a', b')

inductive Run {I O J K : Type}
    (A : Machine (I ⊕ J) (O ⊕ K)) (B : Machine K J) :
    (A.State × B.State) → I → O → (A.State × B.State) → Prop
  | external {a : A.State} {b : B.State} {i : I} {o : O} {a' : A.State} :
      A.step a (Sum.inl i) (Sum.inl o) a' →
        Run A B (a, b) i o (a', b)
  | feedback {a : A.State} {b : B.State} {i : I} {k : K} {a₁ : A.State}
      {j : J} {b₁ : B.State} {o : O} {a' : A.State} {b' : B.State} :
      A.step a (Sum.inl i) (Sum.inr k) a₁ →
      B.step b k j b₁ →
      Resume A B (a₁, b₁) j o (a', b') →
        Run A B (a, b) i o (a', b')

private theorem resume_det {I O J K : Type}
    (A : Machine (I ⊕ J) (O ⊕ K)) (B : Machine K J) :
    ∀ {p : A.State × B.State} {j : J} {o₁ o₂ : O}
      {q₁ q₂ : A.State × B.State},
      Resume A B p j o₁ q₁ → Resume A B p j o₂ q₂ →
        o₁ = o₂ ∧ q₁ = q₂ := by
  intro p j o₁ q₁ o₂ q₂ h₁
  induction h₁ with
  | done hstep =>
      intro h₂
      cases h₂ with
      | done hstep₂ =>
          obtain ⟨ho, ha⟩ := A.deterministic hstep hstep₂
          cases ho
          exact ⟨rfl, Prod.ext ha rfl⟩
      | again hstep₂ _ _ =>
          obtain ⟨ho, _⟩ := A.deterministic hstep hstep₂
          cases ho
  | again hstepA hstepB _ ih =>
      intro h₂
      cases h₂ with
      | done hstep₂ =>
          obtain ⟨ho, _⟩ := A.deterministic hstepA hstep₂
          cases ho
      | again hstepA₂ hstepB₂ hrest =>
          obtain ⟨hoA, ha⟩ := A.deterministic hstepA hstepA₂
          cases hoA
          cases ha
          obtain ⟨hj, hb⟩ := B.deterministic hstepB hstepB₂
          cases hj
          cases hb
          exact ih hrest

private theorem run_det {I O J K : Type}
    (A : Machine (I ⊕ J) (O ⊕ K)) (B : Machine K J) :
    ∀ {p : A.State × B.State} {i : I} {o₁ o₂ : O}
      {q₁ q₂ : A.State × B.State},
      Run A B p i o₁ q₁ → Run A B p i o₂ q₂ → o₁ = o₂ ∧ q₁ = q₂ := by
  intro p i o₁ q₁ o₂ q₂ h₁
  induction h₁ with
  | external hstep =>
      intro h₂
      cases h₂ with
      | external hstep₂ =>
          obtain ⟨ho, ha⟩ := A.deterministic hstep hstep₂
          cases ho
          exact ⟨rfl, Prod.ext ha rfl⟩
      | feedback hstep₂ _ _ =>
          obtain ⟨ho, _⟩ := A.deterministic hstep hstep₂
          cases ho
  | feedback hstepA hstepB hres =>
      intro h₂
      cases h₂ with
      | external hstep₂ =>
          obtain ⟨ho, _⟩ := A.deterministic hstepA hstep₂
          cases ho
      | feedback hstepA₂ hstepB₂ hres₂ =>
          obtain ⟨hoA, ha⟩ := A.deterministic hstepA hstepA₂
          cases hoA
          cases ha
          obtain ⟨hj, hb⟩ := B.deterministic hstepB hstepB₂
          cases hj
          cases hb
          exact resume_det A B hres hres₂

private theorem resume_noExternal {I O J K : Type}
    (A : Machine (I ⊕ J) (O ⊕ K)) (B : Machine K J)
    (hno : ∀ (a : A.State) (x : I ⊕ J) (o : O) (a' : A.State),
      ¬ A.step a x (Sum.inl o) a') :
    ∀ {p : A.State × B.State} {j : J} {o : O} {q : A.State × B.State},
      Resume A B p j o q → False := by
  intro p j o q h
  induction h with
  | done hstep => exact hno _ (Sum.inr _) _ _ hstep
  | again _ _ _ ih => exact ih

private theorem run_noExternal {I O J K : Type}
    (A : Machine (I ⊕ J) (O ⊕ K)) (B : Machine K J)
    (hno : ∀ (a : A.State) (x : I ⊕ J) (o : O) (a' : A.State),
      ¬ A.step a x (Sum.inl o) a') :
    ∀ {p : A.State × B.State} {i : I} {o : O} {q : A.State × B.State},
      Run A B p i o q → False := by
  intro p i o q h
  induction h with
  | external hstep => exact hno _ (Sum.inl _) _ _ hstep
  | feedback _ _ hres => exact resume_noExternal A B hno hres

theorem linkStep_deterministic {I O J K : Type}
    (A : Machine (I ⊕ J) (O ⊕ K)) (B : Machine K J)
    {p : A.State × B.State} {i : I} {o₁ o₂ : O}
    {q₁ q₂ : A.State × B.State}
    (h₁ : Run A B p i o₁ q₁) (h₂ : Run A B p i o₂ q₂) :
    o₁ = o₂ ∧ q₁ = q₂ := by
  exact run_det A B h₁ h₂

def LinkMachine {I O J K : Type}
    (A : Machine (I ⊕ J) (O ⊕ K)) (B : Machine K J) : Machine I O where
  State := A.State × B.State
  step p i o q := Run A B p i o q
  deterministic := by
    intro p i o₁ q₁ o₂ q₂ h₁ h₂
    exact linkStep_deterministic A B h₁ h₂

theorem link_not_responsive_of_noExternal {I O J K : Type}
    (A : Machine (I ⊕ J) (O ⊕ K)) (B : Machine K J)
    (hno : ∀ (a : A.State) (x : I ⊕ J) (o : O) (a' : A.State),
      ¬ A.step a x (Sum.inl o) a')
    (a : A.State) (b : B.State) (i : I) :
    ¬ Responsive (LinkMachine A B) (a, b) := by
  intro hresp
  obtain ⟨o, q, hstep⟩ :=
    hresp (a, b) (Reachable.refl (M := LinkMachine A B) (a, b)) i
  exact run_noExternal A B hno hstep

end Linking
end OpenCTT
