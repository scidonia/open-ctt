import OpenCTT.Linking.Network
import OpenCTT.Interactive.Machine
import OpenCTT.Interactive.Behaviour
import OpenCTT.Interactive.Model

namespace OpenCTT
namespace Linking

open OpenCTT.Interactive

def LinkProgress {I O J K : Type}
    (A : Machine (I ⊕ J) (O ⊕ K)) (B : Machine K J)
    (a₀ : A.State) (b₀ : B.State) : Prop :=
  (∀ a : A.State, Reachable A a₀ a → ResponsiveAt A a) ∧
  (∀ b : B.State, Reachable B b₀ b → ResponsiveAt B b) ∧
  ∃ rank : A.State × B.State → Nat,
    ∀ {a : A.State} {b : B.State} {x : I ⊕ J} {k : K} {a₁ : A.State}
      {j : J} {b₁ : B.State},
      Reachable A a₀ a → Reachable B b₀ b →
      A.step a x (Sum.inr k) a₁ → B.step b k j b₁ →
        rank (a₁, b₁) < rank (a, b)

private theorem reachable_trans {I O : Type} {M : Machine I O} {s t u : M.State}
    (h₁ : Reachable M s t) (h₂ : Reachable M t u) : Reachable M s u := by
  revert h₂
  induction h₁ with
  | refl _ =>
      intro h₂
      exact h₂
  | step hstep _ ih =>
      intro h₂
      exact Reachable.step hstep (ih h₂)

private theorem resume_reachable {I O J K : Type}
    (A : Machine (I ⊕ J) (O ⊕ K)) (B : Machine K J) :
    ∀ {p : A.State × B.State} {j : J} {o : O} {q : A.State × B.State},
      Resume A B p j o q →
        Reachable A p.1 q.1 ∧ Reachable B p.2 q.2 := by
  intro p j o q hres
  induction hres with
  | done hstep =>
      exact ⟨Reachable.step hstep (Reachable.refl _), Reachable.refl _⟩
  | again hstepA hstepB _ ih =>
      exact ⟨Reachable.step hstepA ih.1, Reachable.step hstepB ih.2⟩

private theorem run_reachable {I O J K : Type}
    (A : Machine (I ⊕ J) (O ⊕ K)) (B : Machine K J) :
    ∀ {p : A.State × B.State} {i : I} {o : O} {q : A.State × B.State},
      Run A B p i o q →
        Reachable A p.1 q.1 ∧ Reachable B p.2 q.2 := by
  intro p i o q hrun
  induction hrun with
  | external hstep =>
      exact ⟨Reachable.step hstep (Reachable.refl _), Reachable.refl _⟩
  | feedback hstepA hstepB hres =>
      obtain ⟨ha, hb⟩ := resume_reachable A B hres
      exact ⟨Reachable.step hstepA ha, Reachable.step hstepB hb⟩

private theorem reachable_link_components {I O J K : Type}
    (A : Machine (I ⊕ J) (O ⊕ K)) (B : Machine K J) :
    ∀ {p q : A.State × B.State},
      Reachable (LinkMachine A B) p q →
        Reachable A p.1 q.1 ∧ Reachable B p.2 q.2 := by
  intro p q h
  refine Reachable.rec (M := LinkMachine A B)
    (motive := fun (p : A.State × B.State) (q : A.State × B.State) _ =>
      Reachable A p.1 q.1 ∧ Reachable B p.2 q.2) ?_ ?_ h
  · intro s
    exact ⟨Reachable.refl (M := A) s.1, Reachable.refl (M := B) s.2⟩
  · intro s i o s' t hstep hrest ih
    obtain ⟨ha, hb⟩ := run_reachable A B hstep
    exact ⟨reachable_trans ha ih.1, reachable_trans hb ih.2⟩

private theorem resume_exists_of_progress {I O J K : Type}
    {A : Machine (I ⊕ J) (O ⊕ K)} {B : Machine K J}
    {a₀ : A.State} {b₀ : B.State}
    (hprog : LinkProgress A B a₀ b₀) :
    ∀ {a : A.State} {b : B.State},
      Reachable A a₀ a → Reachable B b₀ b →
      ∀ j : J, ∃ o : O, ∃ q : A.State × B.State,
        Resume A B (a, b) j o q := by
  obtain ⟨hA, hB, r, hr⟩ := hprog
  have aux : ∀ n : Nat, ∀ {a : A.State} {b : B.State},
      Reachable A a₀ a → Reachable B b₀ b → r (a, b) = n →
      ∀ j : J, ∃ o : O, ∃ q : A.State × B.State,
        Resume A B (a, b) j o q := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        intro a b ha hb hrank j
        obtain ⟨o0, a₁, hAstep⟩ := hA a ha (Sum.inr j)
        cases o0 with
        | inl o =>
            exact ⟨o, (a₁, b), Resume.done hAstep⟩
        | inr k =>
            obtain ⟨j', b₁, hBstep⟩ := hB b hb k
            have hlt : r (a₁, b₁) < r (a, b) := hr ha hb hAstep hBstep
            have hlt' : r (a₁, b₁) < n := by
              rw [hrank] at hlt
              exact hlt
            have ha₁ : Reachable A a₀ a₁ := Reachable.extend ha hAstep
            have hb₁ : Reachable B b₀ b₁ := Reachable.extend hb hBstep
            obtain ⟨o, q, hres⟩ := ih (r (a₁, b₁)) hlt' ha₁ hb₁ rfl j'
            obtain ⟨a', b'⟩ := q
            exact ⟨o, (a', b'), Resume.again hAstep hBstep hres⟩
  intro a b ha hb j
  exact aux (r (a, b)) ha hb rfl j

theorem link_progress {I O J K : Type}
    {A : Machine (I ⊕ J) (O ⊕ K)} {B : Machine K J}
    {a₀ : A.State} {b₀ : B.State}
    (hprog : LinkProgress A B a₀ b₀) :
    Responsive (LinkMachine A B) (a₀, b₀) := by
  have hA := hprog.1
  have hB := hprog.2.1
  rintro ⟨a, b⟩ ht i
  obtain ⟨ha, hb⟩ := reachable_link_components A B ht
  obtain ⟨o0, a₁, hAstep⟩ := hA a ha (Sum.inl i)
  cases o0 with
  | inl o =>
      exact ⟨o, (a₁, b), Run.external hAstep⟩
  | inr k =>
      obtain ⟨j', b₁, hBstep⟩ := hB b hb k
      have ha₁ : Reachable A a₀ a₁ := Reachable.extend ha hAstep
      have hb₁ : Reachable B b₀ b₁ := Reachable.extend hb hBstep
      obtain ⟨o, q, hres⟩ := resume_exists_of_progress hprog ha₁ hb₁ j'
      exact ⟨o, q, Run.feedback hAstep hBstep hres⟩

theorem link_realises {I O J K : Type}
    {A : Machine (I ⊕ J) (O ⊕ K)} {B : Machine K J}
    {a₀ : A.State} {b₀ : B.State}
    (hprog : LinkProgress A B a₀ b₀) :
    ∃ σ : Behaviour I O, Realises (LinkMachine A B) (a₀, b₀) σ :=
  (exists_realises_iff_responsive (LinkMachine A B) (a₀, b₀)).mpr
    (link_progress hprog)

end Linking
end OpenCTT
