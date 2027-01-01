import OpenCTT.Concurrency.Interference

/-!
Invariant opening and restoration around an atomic critical section: an opened
operation takes an invariant shared state into a private cell admitted by a
private predicate, runs private body steps that need not satisfy the public
invariant, and restores a shared state satisfying the invariant.
-/

namespace OpenCTT
namespace Concurrency

structure OpenProtocol (Tid S P Op Resp : Type)
      (Inv : S → Prop) (PInv : P → Prop) where
      «open» : Tid → S → Op → P → Prop
      body : P → P → Prop
      restore : Tid → P → Resp → S → Prop

def OpenProtocol.Valid {Tid S P Op Resp : Type}
      {Inv : S → Prop} {PInv : P → Prop}
      (O : OpenProtocol Tid S P Op Resp Inv PInv) : Prop :=
      (∀ {t : Tid} {s : S} {i : Op} {p : P}, Inv s → O.open t s i p → PInv p) ∧
      (∀ {p p' : P}, PInv p → O.body p p' → PInv p') ∧
      (∀ {t : Tid} {p : P} {o : Resp} {s' : S},
        PInv p → O.restore t p o s' → Inv s')

def OpenedStep {Tid S P Op Resp : Type} {Inv : S → Prop}
      {PInv : P → Prop} (O : OpenProtocol Tid S P Op Resp Inv PInv)
      (t : Tid) (s : S) (i : Op) (o : Resp) (s' : S) : Prop :=
      ∃ p p' : P, O.open t s i p ∧ Star O.body p p' ∧ O.restore t p' o s'

theorem openedStep_invariant {Tid S P Op Resp : Type}
      {Inv : S → Prop} {PInv : P → Prop}
      (O : OpenProtocol Tid S P Op Resp Inv PInv) (hvalid : O.Valid)
      {t : Tid} {s s' : S} {i : Op} {o : Resp}
      (hinv : Inv s) (hstep : OpenedStep O t s i o s') : Inv s' := by
  unfold OpenedStep at hstep
  unfold OpenProtocol.Valid at hvalid
  rcases hstep with ⟨p, p', hopen, hbody, hrestore⟩
  rcases hvalid with ⟨hopenV, hbodyV, hrestoreV⟩
  have hp : PInv p := hopenV hinv hopen
  have hstable : Stable PInv O.body := by
    intro a b ha hrel
    exact hbodyV ha hrel
  have hp' : PInv p' := stable_star hstable hp hbody
  exact hrestoreV hp' hrestore

end Concurrency
end OpenCTT
