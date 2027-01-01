import OpenCTT.Resources.Server
import OpenCTT.Resources.Cell
import OpenCTT.Interactive.Behaviour

namespace OpenCTT
namespace Resources

open OpenCTT.Interactive

theorem not_oneRequestRule_of_framePreservedFailure
    {I O P Q : Type} (S : Server I O P Q)
    {Inv : S.State → Prop} {Pin : OpenCTT.PER S.Resource}
    {Qout : OpenCTT.PER (O × S.Resource)}
    {s : S.State} {i : I} {c : S.Resource} {o : O}
    {c' : S.Resource} {s' : S.State} {f : S.Resource}
    (ht : S.transfer s i c o c' s')
    (hcompat : S.Compatible c f)
    (hnot : ¬ S.FramePreserved c c' f) :
    ¬ OneRequestRule S Inv Pin Qout := by
  intro hrule
  exact hnot (hrule.frame_preserved ht f hcompat)

theorem not_oneRequestRule_of_ownershipReturnFailure
    {I O P Q : Type} (S : Server I O P Q)
    {Inv : S.State → Prop} {Pin : OpenCTT.PER S.Resource}
    {Qout : OpenCTT.PER (O × S.Resource)}
    {s : S.State} {i : I} {c : S.Resource} {o : O}
    {c' : S.Resource} {s' : S.State}
    (hinv : Inv s) (hadmit : OpenCTT.PER.Mem Pin c)
    (ht : S.transfer s i c o c' s')
    (hnot : ¬ (S.Owned c' ∧ S.Handover c c')) :
    ¬ OneRequestRule S Inv Pin Qout := by
  intro hrule
  exact hnot (hrule.ownership_return hinv hadmit ht)

theorem not_oneRequestRule_of_safeProgressFailure
    {I O P Q : Type} (S : Server I O P Q)
    {Inv : S.State → Prop} {Pin : OpenCTT.PER S.Resource}
    {Qout : OpenCTT.PER (O × S.Resource)}
    {s : S.State} {i : I} {c : S.Resource}
    (hinv : Inv s) (hadmit : OpenCTT.PER.Mem Pin c)
    (hstuck : ∀ (o : O) (c' : S.Resource) (s' : S.State),
      ¬ S.transfer s i c o c' s') :
    ¬ OneRequestRule S Inv Pin Qout := by
  intro hrule
  obtain ⟨o, c', s', ht, _⟩ := hrule.safe_progress s i c hinv hadmit
  exact hstuck o c' s' ht

theorem boundaryStep_absent_of_unowned
    {I O P Q : Type} (S : Server I O P Q)
    {b : BoundaryState S} {i : I} {o : O}
    {c' : S.Resource} {s' : S.State}
    (ht : S.transfer b.state i b.owned o c' s')
    (hnot : ¬ S.Owned c') :
    ∀ b' : BoundaryState S, ¬ BoundaryStep S b b' i o := by
  intro b' hstep
  rcases hstep with ⟨ht', _⟩
  obtain ⟨_, hc, _⟩ := S.deterministic ht ht'
  rcases b'.valid with ⟨_, _, hown, _⟩
  refine hnot ?_
  rw [hc]
  exact hown

theorem boundaryStep_absent_of_incompatible
    {I O P Q : Type} (S : Server I O P Q)
    {b : BoundaryState S} {i : I} {o : O}
    {c' : S.Resource} {s' : S.State}
    (ht : S.transfer b.state i b.owned o c' s')
    (hnot : ¬ S.Compatible c' b.frame) :
    ∀ b' : BoundaryState S, ¬ BoundaryStep S b b' i o := by
  intro b' hstep
  rcases hstep with ⟨ht', hframe⟩
  obtain ⟨_, hc, _⟩ := S.deterministic ht ht'
  rcases b'.valid with ⟨_, _, _, hcomp⟩
  rw [← hc, hframe] at hcomp
  exact hnot hcomp

theorem boundaryStep_absent_of_stuck
    {I O P Q : Type} (S : Server I O P Q)
    (b : BoundaryState S) (i : I)
    (hstuck : ∀ (o : O) (c' : S.Resource) (s' : S.State),
      ¬ S.transfer b.state i b.owned o c' s') :
    ∀ (o : O) (b' : BoundaryState S), ¬ BoundaryStep S b b' i o := by
  intro o b' hstep
  rcases hstep with ⟨ht, _⟩
  exact hstuck o b'.owned b'.state ht

theorem not_realises_of_stuck_after_boundaryRun
    {I O P Q : Type} (S : Server I O P Q)
    {b b_h : BoundaryState S} {h : List I} {i : I}
    (hrun : BoundaryRun S b h b_h)
    (hstuck : ∀ (o : O) (c' : S.Resource) (s' : S.State),
      ¬ S.transfer b_h.state i b_h.owned o c' s') :
    ∀ σ : Behaviour I O, ¬ Realises (S.toMachine) (b.state, b.owned) σ := by
  intro σ hσ
  obtain ⟨s_h, s', hr, hstep⟩ := hσ h i
  have hrunm : RunTo (S.toMachine) (b.state, b.owned) h
      (b_h.state, b_h.owned) := boundaryRun_runTo hrun
  have hs : s_h = (b_h.state, b_h.owned) := (runTo_det hrunm hr).symm
  subst hs
  exact hstuck (σ h i) s'.2 s'.1 hstep

end Resources
end OpenCTT
