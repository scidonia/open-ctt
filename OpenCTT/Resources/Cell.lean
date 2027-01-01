import OpenCTT.Resources.Server
import OpenCTT.Interactive.Machine
import OpenCTT.Interactive.Behaviour
import OpenCTT.Interactive.Model
import OpenCTT.Core.Realisation

namespace OpenCTT
namespace Resources

open OpenCTT.Interactive

structure OneRequestRule {I O P Q : Type} (S : Server I O P Q)
    (Inv : S.State → Prop)
    (Pin : OpenCTT.PER S.Resource)
    (Qout : OpenCTT.PER (O × S.Resource)) : Prop where
  safe_progress :
    ∀ (s : S.State) (i : I) (c : S.Resource),
      Inv s → OpenCTT.PER.Mem Pin c →
        ∃ (o : O) (c' : S.Resource) (s' : S.State),
          S.transfer s i c o c' s' ∧ OpenCTT.PER.Mem Qout (o, c')
  successor_closed :
    ∀ {s : S.State} {i : I} {c : S.Resource} {o : O}
      {c' : S.Resource} {s' : S.State},
      Inv s → OpenCTT.PER.Mem Pin c → S.transfer s i c o c' s' →
        Inv s' ∧ OpenCTT.PER.Mem Pin c'
  frame_compatible :
    ∀ {s : S.State} {i : I} {c : S.Resource} {o : O}
      {c' : S.Resource} {s' : S.State},
      S.transfer s i c o c' s' → ∀ f : S.Resource,
        S.Compatible c f → S.Compatible c' f
  frame_preserved :
    ∀ {s : S.State} {i : I} {c : S.Resource} {o : O}
      {c' : S.Resource} {s' : S.State},
      S.transfer s i c o c' s' → ∀ f : S.Resource,
        S.Compatible c f → S.FramePreserved c c' f
  ownership_return :
    ∀ {s : S.State} {i : I} {c : S.Resource} {o : O}
      {c' : S.Resource} {s' : S.State},
      Inv s → OpenCTT.PER.Mem Pin c → S.transfer s i c o c' s' →
        S.Owned c' ∧ S.Handover c c'

inductive BoundaryRun {I O P Q : Type} (S : Server I O P Q) :
    BoundaryState S → List I → BoundaryState S → Prop
  | nil (b : BoundaryState S) : BoundaryRun S b [] b
  | cons {b b' b'' : BoundaryState S} {i : I} {o : O} {rest : List I} :
      BoundaryStep S b b' i o → BoundaryRun S b' rest b'' →
        BoundaryRun S b (i :: rest) b''

theorem oneRequest_safe_progress {I O P Q : Type} {S : Server I O P Q}
    {Inv : S.State → Prop} {Pin : OpenCTT.PER S.Resource}
    {Qout : OpenCTT.PER (O × S.Resource)}
    (hrule : OneRequestRule S Inv Pin Qout)
    {s : S.State} {i : I} {c : S.Resource}
    (hinv : Inv s) (hadmit : OpenCTT.PER.Mem Pin c) :
    ∃ (o : O) (c' : S.Resource) (s' : S.State),
      S.transfer s i c o c' s' ∧ OpenCTT.PER.Mem Qout (o, c') ∧
        Inv s' ∧ OpenCTT.PER.Mem Pin c' := by
  obtain ⟨o, c', s', ht, hq⟩ := hrule.safe_progress s i c hinv hadmit
  exact ⟨o, c', s', ht, hq, hrule.successor_closed hinv hadmit ht⟩

theorem oneRequest_frame_preserved {I O P Q : Type} {S : Server I O P Q}
    {Inv : S.State → Prop} {Pin : OpenCTT.PER S.Resource}
    {Qout : OpenCTT.PER (O × S.Resource)}
    (hrule : OneRequestRule S Inv Pin Qout)
    {s : S.State} {i : I} {c : S.Resource} {o : O}
    {c' : S.Resource} {s' : S.State}
    (hstep : S.transfer s i c o c' s')
    {f : S.Resource} (hcompat : S.Compatible c f) :
    S.Compatible c' f ∧ S.FramePreserved c c' f := by
  exact ⟨hrule.frame_compatible hstep f hcompat,
    hrule.frame_preserved hstep f hcompat⟩

theorem oneRequest_ownership_return {I O P Q : Type} {S : Server I O P Q}
    {Inv : S.State → Prop} {Pin : OpenCTT.PER S.Resource}
    {Qout : OpenCTT.PER (O × S.Resource)}
    (hrule : OneRequestRule S Inv Pin Qout)
    {s : S.State} {i : I} {c : S.Resource} {o : O}
    {c' : S.Resource} {s' : S.State}
    (hinv : Inv s) (hadmit : OpenCTT.PER.Mem Pin c)
    (hstep : S.transfer s i c o c' s') :
    S.Owned c' ∧ S.Handover c c' := by
  exact hrule.ownership_return hinv hadmit hstep

theorem oneRequest_successor_closed {I O P Q : Type} {S : Server I O P Q}
    {Inv : S.State → Prop} {Pin : OpenCTT.PER S.Resource}
    {Qout : OpenCTT.PER (O × S.Resource)}
    (hrule : OneRequestRule S Inv Pin Qout)
    {s : S.State} {i : I} {c : S.Resource} {o : O}
    {c' : S.Resource} {s' : S.State}
    (hinv : Inv s) (hadmit : OpenCTT.PER.Mem Pin c)
    (hstep : S.transfer s i c o c' s') :
    Inv s' ∧ OpenCTT.PER.Mem Pin c' := by
  exact hrule.successor_closed hinv hadmit hstep

theorem oneRequest_boundary_step {I O P Q : Type} {S : Server I O P Q}
    {Inv : S.State → Prop} {Pin : OpenCTT.PER S.Resource}
    {Qout : OpenCTT.PER (O × S.Resource)}
    (hrule : OneRequestRule S Inv Pin Qout)
    (b : BoundaryState S) (i : I)
    (hinv : Inv b.state) (hadmit : OpenCTT.PER.Mem Pin b.owned) :
    ∃ (o : O) (b' : BoundaryState S),
      BoundaryStep S b b' i o ∧
      Inv b'.state ∧ OpenCTT.PER.Mem Pin b'.owned ∧
      OpenCTT.PER.Mem Qout (o, b'.owned) ∧
      b'.frame = b.frame ∧
      S.Compatible b'.owned b.frame ∧
      S.FramePreserved b.owned b'.owned b.frame ∧
      S.Owned b'.owned ∧ S.Handover b.owned b'.owned := by
  have hcb : S.Compatible b.owned b.frame := by
    rcases b.valid with ⟨_, _, _, h⟩
    exact h
  obtain ⟨o, c', s', ht, hq, hinv', hadmit'⟩ :=
    oneRequest_safe_progress (s := b.state) (i := i) (c := b.owned)
      hrule hinv hadmit
  have hown : S.Owned c' ∧ S.Handover b.owned c' :=
    hrule.ownership_return hinv hadmit ht
  have hcomp' : S.Compatible c' b.frame :=
    hrule.frame_compatible ht b.frame hcb
  have hpres' : S.FramePreserved b.owned c' b.frame :=
    hrule.frame_preserved ht b.frame hcb
  let b' : BoundaryState S :=
    boundaryStateOf S s' c' b.frame hown.1 hcomp'
  exact ⟨o, b', ⟨ht, rfl⟩, hinv', hadmit', hq, rfl, hcomp', hpres',
    hown.1, hown.2⟩

theorem boundaryRun_runTo {I O P Q : Type} {S : Server I O P Q}
    {b b' : BoundaryState S} {h : List I}
    (hrun : BoundaryRun S b h b') :
    RunTo (S.toMachine) (b.state, b.owned) h (b'.state, b'.owned) := by
  refine BoundaryRun.rec (S := S)
    (motive := fun b h b' _ =>
      RunTo (S.toMachine) (b.state, b.owned) h (b'.state, b'.owned)) ?_ ?_ hrun
  · intro x
    exact @RunTo.nil I O (S.toMachine) (x.state, x.owned)
  · intro b0 b1 b2 i o rest hstep htail ih
    rcases hstep with ⟨ht, _⟩
    exact @RunTo.cons I O (S.toMachine) (b0.state, b0.owned) i o
      (b1.state, b1.owned) rest (b2.state, b2.owned) ht ih

theorem admittedBoundaryRun_exists {I O P Q : Type} {S : Server I O P Q}
    {Inv : S.State → Prop} {Pin : OpenCTT.PER S.Resource}
    {Qout : OpenCTT.PER (O × S.Resource)}
    (hrule : OneRequestRule S Inv Pin Qout) :
    ∀ (b : BoundaryState S) (h : List I),
      Inv b.state → OpenCTT.PER.Mem Pin b.owned →
        ∃ b' : BoundaryState S,
          BoundaryRun S b h b' ∧ Inv b'.state ∧
            OpenCTT.PER.Mem Pin b'.owned ∧ b'.frame = b.frame := by
  intro b h
  revert b
  induction h with
  | nil =>
      intro b hinv hadmit
      exact ⟨b, BoundaryRun.nil b, hinv, hadmit, rfl⟩
  | cons i rest ih =>
      intro b hinv hadmit
      obtain ⟨o, b₁, hstep, hinv₁, hadmit₁, _, hframe₁, _, _, _, _⟩ :=
        oneRequest_boundary_step hrule b i hinv hadmit
      obtain ⟨b', hrun, hinv', hadmit', hframe'⟩ := ih b₁ hinv₁ hadmit₁
      exact ⟨b', BoundaryRun.cons hstep hrun, hinv', hadmit',
        hframe'.trans hframe₁⟩

theorem admittedRun_lastReply {I O P Q : Type} {S : Server I O P Q}
    {Inv : S.State → Prop} {Pin : OpenCTT.PER S.Resource}
    {Qout : OpenCTT.PER (O × S.Resource)}
    (hrule : OneRequestRule S Inv Pin Qout)
    (b : BoundaryState S) (h : List I) (i : I)
    (hinv : Inv b.state) (hadmit : OpenCTT.PER.Mem Pin b.owned) :
    ∃ o : O, LastReply (S.toMachine) (b.state, b.owned) h i o := by
  obtain ⟨b', hrun, hinv', hadmit', _⟩ :=
    admittedBoundaryRun_exists hrule b h hinv hadmit
  obtain ⟨o, b'', hstep, _, _, _, _, _, _, _, _⟩ :=
    oneRequest_boundary_step hrule b' i hinv' hadmit'
  refine ⟨o, (b'.state, b'.owned), (b''.state, b''.owned),
    boundaryRun_runTo hrun, ?_⟩
  rcases hstep with ⟨ht, _⟩
  exact ht

theorem oneRequest_responsive {I O P Q : Type} {S : Server I O P Q}
    {Inv : S.State → Prop} {Pin : OpenCTT.PER S.Resource}
    {Qout : OpenCTT.PER (O × S.Resource)}
    (hrule : OneRequestRule S Inv Pin Qout)
    (s0 : S.State) (c0 : S.Resource)
    (hinv : Inv s0) (hadmit : OpenCTT.PER.Mem Pin c0) :
    Responsive (S.toMachine) (s0, c0) := by
  have hclosed : ∀ a t : (S.toMachine).State,
      Reachable (S.toMachine) a t → Inv a.1 → OpenCTT.PER.Mem Pin a.2 →
        Inv t.1 ∧ OpenCTT.PER.Mem Pin t.2 := by
    intro a t hr
    induction hr with
    | refl x => intro hinv hadmit; exact ⟨hinv, hadmit⟩
    | step hstep _ ih =>
        intro hinv hadmit
        obtain ⟨h1, h2⟩ := hrule.successor_closed hinv hadmit hstep
        exact ih h1 h2
  intro t ht
  obtain ⟨hinv', hadmit'⟩ := hclosed (s0, c0) t ht hinv hadmit
  intro i
  obtain ⟨o, c', s', hstep, _, _, _⟩ :=
    oneRequest_safe_progress (s := t.1) (i := i) (c := t.2)
      hrule hinv' hadmit'
  exact ⟨o, (s', c'), hstep⟩

theorem oneRequest_realises {I O P Q : Type} {S : Server I O P Q}
    {Inv : S.State → Prop} {Pin : OpenCTT.PER S.Resource}
    {Qout : OpenCTT.PER (O × S.Resource)}
    (hrule : OneRequestRule S Inv Pin Qout)
    (s0 : S.State) (c0 : S.Resource)
    (hinv : Inv s0) (hadmit : OpenCTT.PER.Mem Pin c0) :
    ∃ σ : Behaviour I O, Realises (S.toMachine) (s0, c0) σ := by
  exact (exists_realises_iff_responsive (S.toMachine) (s0, c0)).mpr
    (oneRequest_responsive hrule s0 c0 hinv hadmit)

end Resources
end OpenCTT
