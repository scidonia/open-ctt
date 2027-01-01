import OpenCTT.Linking.Progress
import OpenCTT.Interactive.Machine
import OpenCTT.Interactive.Behaviour
import OpenCTT.Interactive.Model

namespace OpenCTT
namespace Linking

open OpenCTT.Interactive

def FeedForwardClient {I O J K : Type}
    (A : Machine (I ⊕ J) (O ⊕ K)) (a₀ : A.State) : Prop :=
  (∀ a : A.State, Reachable A a₀ a → ResponsiveAt A a) ∧
  ∃ rank : A.State → Nat,
    ∀ {a : A.State} {x : I ⊕ J} {k : K} {a' : A.State},
      Reachable A a₀ a → A.step a x (Sum.inr k) a' →
        rank a' < rank a

theorem feedForward_linkProgress {I O J K : Type}
    {A : Machine (I ⊕ J) (O ⊕ K)} {B : Machine K J}
    {a₀ : A.State} {b₀ : B.State}
    (hff : FeedForwardClient A a₀) (hB : Responsive B b₀) :
    LinkProgress A B a₀ b₀ := by
  obtain ⟨hAr, rankA, hdec⟩ := hff
  refine ⟨hAr, hB, fun p => rankA p.1, ?_⟩
  intro a b x k a₁ j b₁ ha hb hAstep hBstep
  exact hdec ha hAstep

theorem feedForward_composition {I O J K : Type}
    {A : Machine (I ⊕ J) (O ⊕ K)} {B : Machine K J}
    {a₀ : A.State} {b₀ : B.State}
    (hff : FeedForwardClient A a₀) (hB : Responsive B b₀) :
    Responsive (LinkMachine A B) (a₀, b₀) ∧
      ∃ σ : Behaviour I O, Realises (LinkMachine A B) (a₀, b₀) σ := by
  have hprog := feedForward_linkProgress hff hB
  exact ⟨link_progress hprog, link_realises hprog⟩

end Linking
end OpenCTT
