/-
Generic two-request client over an arbitrary boundary server. A client issues a
first request, reads the returned caller-owned resource, and branches on the
first reply and read value to choose a second request that reuses the returned
boundary state.

The public specification and its proof are frozen before the third
representation is introduced. A later representation reuses them through
`OpenCTT.Same` and common realisation without editing this module. The
following public names are declared stable and frozen:

- `TwoStepClient`, `clientRequests`, `ClientAdvance`, `ClientSpec`
- `clientAdvance_exists`, `client_twoStep_run`, `client_ownership_return`,
  `client_frame_preserved`, `client_successor_closed`
- `client_spec`, `client_boundaryRun_exists`, `client_lastReply_exists`,
  `client_responsive`, `client_realises`, `client_replacement`
-/

import OpenCTT.Resources.Server
import OpenCTT.Resources.Cell
import OpenCTT.Interactive.Machine
import OpenCTT.Interactive.Behaviour
import OpenCTT.Interactive.Model
import OpenCTT.Core.Realisation

namespace OpenCTT
namespace Resources

open OpenCTT.Interactive

structure TwoStepClient {I O P Q : Type} (S : Server I O P Q) (R : Type) where
  first : I
  read : S.Resource → R
  second : O → R → I

def clientRequests {I O P Q R : Type} {S : Server I O P Q}
    (C : TwoStepClient S R) (b₁ : BoundaryState S) (o₁ : O) : List I :=
  [C.first, C.second o₁ (C.read b₁.owned)]

def ClientAdvance {I O P Q : Type} (S : Server I O P Q)
    (Inv : S.State → Prop) (Pin : OpenCTT.PER S.Resource)
    (Qout : OpenCTT.PER (O × S.Resource))
    (b b' : BoundaryState S) (i : I) (o : O) : Prop :=
  BoundaryStep S b b' i o ∧
    Inv b'.state ∧
    OpenCTT.PER.Mem Pin b'.owned ∧
    OpenCTT.PER.Mem Qout (o, b'.owned) ∧
    b'.frame = b.frame ∧
    S.Compatible b'.owned b.frame ∧
    S.FramePreserved b.owned b'.owned b.frame ∧
    S.Owned b'.owned ∧
    S.Handover b.owned b'.owned

theorem clientAdvance_exists {I O P Q : Type} {S : Server I O P Q}
    {Inv : S.State → Prop} {Pin : OpenCTT.PER S.Resource}
    {Qout : OpenCTT.PER (O × S.Resource)}
    (hrule : OneRequestRule S Inv Pin Qout)
    (b : BoundaryState S) (i : I)
    (hinv : Inv b.state) (hadmit : OpenCTT.PER.Mem Pin b.owned) :
    ∃ (o : O) (b' : BoundaryState S),
      ClientAdvance S Inv Pin Qout b b' i o := by
  obtain ⟨o, b', hstep, hinv', hadmit', hq, hframe, hcomp, hpres, hown, hhand⟩ :=
    oneRequest_boundary_step hrule b i hinv hadmit
  refine ⟨o, b', ?_⟩
  unfold ClientAdvance
  exact ⟨hstep, hinv', hadmit', hq, hframe, hcomp, hpres, hown, hhand⟩

theorem client_twoStep_run {I O P Q R : Type} {S : Server I O P Q}
    {Inv : S.State → Prop} {Pin : OpenCTT.PER S.Resource}
    {Qout : OpenCTT.PER (O × S.Resource)}
    (hrule : OneRequestRule S Inv Pin Qout)
    (C : TwoStepClient S R)
    (b₀ : BoundaryState S)
    (hinv : Inv b₀.state) (hadmit : OpenCTT.PER.Mem Pin b₀.owned) :
    ∃ (o₁ o₂ : O) (b₁ b₂ : BoundaryState S),
      ClientAdvance S Inv Pin Qout b₀ b₁ C.first o₁ ∧
      ClientAdvance S Inv Pin Qout b₁ b₂
        (C.second o₁ (C.read b₁.owned)) o₂ ∧
      BoundaryRun S b₀ (clientRequests C b₁ o₁) b₂ ∧
      b₂.frame = b₀.frame := by
  obtain ⟨o₁, b₁, h₁⟩ := clientAdvance_exists hrule b₀ C.first hinv hadmit
  unfold ClientAdvance at h₁
  rcases h₁ with
    ⟨hstep₁, hinv₁, hadmit₁, hq₁, hframe₁, hcomp₁, hpres₁, hown₁, hhand₁⟩
  obtain ⟨o₂, b₂, h₂⟩ :=
    clientAdvance_exists hrule b₁ (C.second o₁ (C.read b₁.owned)) hinv₁ hadmit₁
  unfold ClientAdvance at h₂
  rcases h₂ with
    ⟨hstep₂, hinv₂, hadmit₂, hq₂, hframe₂, hcomp₂, hpres₂, hown₂, hhand₂⟩
  refine ⟨o₁, o₂, b₁, b₂, ?_, ?_, ?_, ?_⟩
  · unfold ClientAdvance
    exact ⟨hstep₁, hinv₁, hadmit₁, hq₁, hframe₁, hcomp₁, hpres₁, hown₁, hhand₁⟩
  · unfold ClientAdvance
    exact ⟨hstep₂, hinv₂, hadmit₂, hq₂, hframe₂, hcomp₂, hpres₂, hown₂, hhand₂⟩
  · unfold clientRequests
    exact BoundaryRun.cons hstep₁ (BoundaryRun.cons hstep₂ (BoundaryRun.nil b₂))
  · exact hframe₂.trans hframe₁

theorem client_ownership_return {I O P Q R : Type} {S : Server I O P Q}
    {Inv : S.State → Prop} {Pin : OpenCTT.PER S.Resource}
    {Qout : OpenCTT.PER (O × S.Resource)}
    (hrule : OneRequestRule S Inv Pin Qout)
    (C : TwoStepClient S R)
    (b₀ : BoundaryState S)
    (hinv : Inv b₀.state) (hadmit : OpenCTT.PER.Mem Pin b₀.owned) :
    ∃ (o₁ o₂ : O) (b₁ b₂ : BoundaryState S),
      S.Owned b₁.owned ∧ S.Handover b₀.owned b₁.owned ∧
      S.Owned b₂.owned ∧ S.Handover b₁.owned b₂.owned ∧
      BoundaryRun S b₀ (clientRequests C b₁ o₁) b₂ := by
  obtain ⟨o₁, b₁, h₁⟩ := clientAdvance_exists hrule b₀ C.first hinv hadmit
  unfold ClientAdvance at h₁
  rcases h₁ with
    ⟨hstep₁, hinv₁, hadmit₁, hq₁, hframe₁, hcomp₁, hpres₁, hown₁, hhand₁⟩
  obtain ⟨o₂, b₂, h₂⟩ :=
    clientAdvance_exists hrule b₁ (C.second o₁ (C.read b₁.owned)) hinv₁ hadmit₁
  unfold ClientAdvance at h₂
  rcases h₂ with
    ⟨hstep₂, hinv₂, hadmit₂, hq₂, hframe₂, hcomp₂, hpres₂, hown₂, hhand₂⟩
  refine ⟨o₁, o₂, b₁, b₂, hown₁, hhand₁, hown₂, hhand₂, ?_⟩
  unfold clientRequests
  exact BoundaryRun.cons hstep₁ (BoundaryRun.cons hstep₂ (BoundaryRun.nil b₂))

theorem client_frame_preserved {I O P Q R : Type} {S : Server I O P Q}
    {Inv : S.State → Prop} {Pin : OpenCTT.PER S.Resource}
    {Qout : OpenCTT.PER (O × S.Resource)}
    (hrule : OneRequestRule S Inv Pin Qout)
    (C : TwoStepClient S R)
    (b₀ : BoundaryState S)
    (hinv : Inv b₀.state) (hadmit : OpenCTT.PER.Mem Pin b₀.owned) :
    ∃ (o₁ o₂ : O) (b₁ b₂ : BoundaryState S),
      b₁.frame = b₀.frame ∧ b₂.frame = b₀.frame ∧
      S.Compatible b₁.owned b₀.frame ∧ S.Compatible b₂.owned b₀.frame ∧
      S.FramePreserved b₀.owned b₁.owned b₀.frame ∧
      S.FramePreserved b₁.owned b₂.owned b₀.frame ∧
      BoundaryRun S b₀ (clientRequests C b₁ o₁) b₂ := by
  obtain ⟨o₁, b₁, h₁⟩ := clientAdvance_exists hrule b₀ C.first hinv hadmit
  unfold ClientAdvance at h₁
  rcases h₁ with
    ⟨hstep₁, hinv₁, hadmit₁, hq₁, hframe₁, hcomp₁, hpres₁, hown₁, hhand₁⟩
  obtain ⟨o₂, b₂, h₂⟩ :=
    clientAdvance_exists hrule b₁ (C.second o₁ (C.read b₁.owned)) hinv₁ hadmit₁
  unfold ClientAdvance at h₂
  rcases h₂ with
    ⟨hstep₂, hinv₂, hadmit₂, hq₂, hframe₂, hcomp₂, hpres₂, hown₂, hhand₂⟩
  refine ⟨o₁, o₂, b₁, b₂, hframe₁, hframe₂.trans hframe₁, hcomp₁, ?_,
    hpres₁, ?_, ?_⟩
  · rw [← hframe₁]
    exact hcomp₂
  · rw [← hframe₁]
    exact hpres₂
  · unfold clientRequests
    exact BoundaryRun.cons hstep₁ (BoundaryRun.cons hstep₂ (BoundaryRun.nil b₂))

theorem client_successor_closed {I O P Q R : Type} {S : Server I O P Q}
    {Inv : S.State → Prop} {Pin : OpenCTT.PER S.Resource}
    {Qout : OpenCTT.PER (O × S.Resource)}
    (hrule : OneRequestRule S Inv Pin Qout)
    (C : TwoStepClient S R)
    (b₀ : BoundaryState S)
    (hinv : Inv b₀.state) (hadmit : OpenCTT.PER.Mem Pin b₀.owned) :
    ∃ (o₁ o₂ : O) (b₁ b₂ : BoundaryState S),
      Inv b₁.state ∧ OpenCTT.PER.Mem Pin b₁.owned ∧
      Inv b₂.state ∧ OpenCTT.PER.Mem Pin b₂.owned ∧
      BoundaryRun S b₀ (clientRequests C b₁ o₁) b₂ := by
  obtain ⟨o₁, b₁, h₁⟩ := clientAdvance_exists hrule b₀ C.first hinv hadmit
  unfold ClientAdvance at h₁
  rcases h₁ with
    ⟨hstep₁, hinv₁, hadmit₁, hq₁, hframe₁, hcomp₁, hpres₁, hown₁, hhand₁⟩
  obtain ⟨o₂, b₂, h₂⟩ :=
    clientAdvance_exists hrule b₁ (C.second o₁ (C.read b₁.owned)) hinv₁ hadmit₁
  unfold ClientAdvance at h₂
  rcases h₂ with
    ⟨hstep₂, hinv₂, hadmit₂, hq₂, hframe₂, hcomp₂, hpres₂, hown₂, hhand₂⟩
  refine ⟨o₁, o₂, b₁, b₂, hinv₁, hadmit₁, hinv₂, hadmit₂, ?_⟩
  unfold clientRequests
  exact BoundaryRun.cons hstep₁ (BoundaryRun.cons hstep₂ (BoundaryRun.nil b₂))

/-- Public specification of a two-request caller-owned resource client.

`ClientSpec` and `client_spec` are frozen before the third representation is
introduced, and a later representation reuses them through `OpenCTT.Same` and
common realisation without editing this module. -/
def ClientSpec {I O P Q R : Type} (S : Server I O P Q)
    (Inv : S.State → Prop) (Pin : OpenCTT.PER S.Resource)
    (Qout : OpenCTT.PER (O × S.Resource))
    (C : TwoStepClient S R) : Prop :=
  ∀ (b₀ : BoundaryState S),
    Inv b₀.state → OpenCTT.PER.Mem Pin b₀.owned →
      ∃ (o₁ o₂ : O) (b₁ b₂ : BoundaryState S),
        ClientAdvance S Inv Pin Qout b₀ b₁ C.first o₁ ∧
        ClientAdvance S Inv Pin Qout b₁ b₂
          (C.second o₁ (C.read b₁.owned)) o₂ ∧
        BoundaryRun S b₀ (clientRequests C b₁ o₁) b₂ ∧
        b₂.frame = b₀.frame

theorem client_spec {I O P Q R : Type} {S : Server I O P Q}
    {Inv : S.State → Prop} {Pin : OpenCTT.PER S.Resource}
    {Qout : OpenCTT.PER (O × S.Resource)}
    (hrule : OneRequestRule S Inv Pin Qout)
    (C : TwoStepClient S R) :
    ClientSpec S Inv Pin Qout C := by
  intro b₀ hinv hadmit
  exact client_twoStep_run hrule C b₀ hinv hadmit

theorem client_boundaryRun_exists {I O P Q : Type} {S : Server I O P Q}
    {Inv : S.State → Prop} {Pin : OpenCTT.PER S.Resource}
    {Qout : OpenCTT.PER (O × S.Resource)}
    (hrule : OneRequestRule S Inv Pin Qout)
    (b : BoundaryState S) (h : List I)
    (hinv : Inv b.state) (hadmit : OpenCTT.PER.Mem Pin b.owned) :
    ∃ b' : BoundaryState S,
      BoundaryRun S b h b' ∧ Inv b'.state ∧
        OpenCTT.PER.Mem Pin b'.owned ∧ b'.frame = b.frame := by
  exact admittedBoundaryRun_exists hrule b h hinv hadmit

theorem client_lastReply_exists {I O P Q : Type} {S : Server I O P Q}
    {Inv : S.State → Prop} {Pin : OpenCTT.PER S.Resource}
    {Qout : OpenCTT.PER (O × S.Resource)}
    (hrule : OneRequestRule S Inv Pin Qout)
    (b : BoundaryState S) (h : List I) (i : I)
    (hinv : Inv b.state) (hadmit : OpenCTT.PER.Mem Pin b.owned) :
    ∃ o : O, LastReply (S.toMachine) (b.state, b.owned) h i o := by
  exact admittedRun_lastReply hrule b h i hinv hadmit

theorem client_responsive {I O P Q : Type} {S : Server I O P Q}
    {Inv : S.State → Prop} {Pin : OpenCTT.PER S.Resource}
    {Qout : OpenCTT.PER (O × S.Resource)}
    (hrule : OneRequestRule S Inv Pin Qout)
    (b : BoundaryState S)
    (hinv : Inv b.state) (hadmit : OpenCTT.PER.Mem Pin b.owned) :
    Responsive (S.toMachine) (b.state, b.owned) := by
  exact oneRequest_responsive hrule b.state b.owned hinv hadmit

theorem client_realises {I O P Q : Type} {S : Server I O P Q}
    {Inv : S.State → Prop} {Pin : OpenCTT.PER S.Resource}
    {Qout : OpenCTT.PER (O × S.Resource)}
    (hrule : OneRequestRule S Inv Pin Qout)
    (b : BoundaryState S)
    (hinv : Inv b.state) (hadmit : OpenCTT.PER.Mem Pin b.owned) :
    ∃ σ : Behaviour I O, Realises (S.toMachine) (b.state, b.owned) σ := by
  exact oneRequest_realises hrule b.state b.owned hinv hadmit

theorem client_replacement {I O : Type} {M₁ M₂ : Machine I O}
    {s₁ : M₁.State} {s₂ : M₂.State} {σ : Behaviour I O}
    (h₁ : Realises M₁ s₁ σ) (h₂ : Realises M₂ s₂ σ) :
    OpenCTT.Same (machineModel M₁) (machineModel M₂) s₁ s₂ := by
  exact (same_iff_realises_of_certified M₁ M₂ h₁).mpr h₂

end Resources
end OpenCTT
