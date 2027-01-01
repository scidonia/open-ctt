/-
Interactive server examples and negative controls: representation
independence for admitted request and response PERs, a failing server, a
spinning server, a ring-head-exposing server and a representative-splitting
server.
-/

import OpenCTT.Interactive.Machine
import OpenCTT.Interactive.Behaviour
import OpenCTT.Interactive.Model
import OpenCTT.Interactive.Representation
import OpenCTT.Examples.Queue
import OpenCTT.Core.Realisation

namespace OpenCTT
namespace InteractiveExample

open OpenCTT.Interactive
open OpenCTT.Queue

/-- Equality PER on `Bool`. -/
def boolEqPER : OpenCTT.PER Bool where
  rel x y := x = y
  symm := Eq.symm
  trans := Eq.trans

/-- Number of successful requests after which the failing server stops. -/
def failLimit : Nat := 1000

/-- A server that answers the first `failLimit` requests and then has no
transition. -/
@[reducible] def failingServer : Machine Unit Unit where
  State := Nat
  step n _ o n' := o = () ∧ n < failLimit ∧ n' = n + 1
  deterministic := by
    intro s i o₁ s₁ o₂ s₂ h₁ h₂
    obtain ⟨ho₁, _, hs₁⟩ := h₁
    obtain ⟨ho₂, _, hs₂⟩ := h₂
    exact ⟨ho₁.trans ho₂.symm, hs₁.trans hs₂.symm⟩

/-- Requests of the spin server: a successful `ask` and a request that never
transitions. -/
inductive SpinReq where
  | ask
  | spin
  deriving DecidableEq

/-- A server whose `spin` request has no transition in any state. -/
@[reducible] def spinServer : Machine SpinReq Unit where
  State := Nat
  step n i o n' := i = SpinReq.ask ∧ o = () ∧ n' = n + 1
  deterministic := by
    intro s i o₁ s₁ o₂ s₂ h₁ h₂
    obtain ⟨_, ho₁, hs₁⟩ := h₁
    obtain ⟨_, ho₂, hs₂⟩ := h₂
    exact ⟨ho₁.trans ho₂.symm, hs₁.trans hs₂.symm⟩

/-- A server that returns the request tag, distinguishing PER-related request
representatives. -/
def splitServer : Machine QueueReq Bool where
  State := Unit
  step _ i o _ := o = (match i with
    | QueueReq.push _ tag => tag
    | QueueReq.pop tag => tag)
  deterministic := by
    intro s i o₁ s₁ o₂ s₂ h₁ h₂
    exact ⟨h₁.trans h₂.symm, Subsingleton.elim s₁ s₂⟩

/-- Responses of the ring-exposure control: a queue response paired with the
exposed circular ring head. -/
abbrev RingResp := QueueResp × Bool

/-- Response PER of the ring-exposure control: queue responses related by the
queue response PER and exposed heads equal. -/
def ringRespPER : OpenCTT.PER RingResp where
  rel x y := queueRespPER.rel x.1 y.1 ∧ x.2 = y.2
  symm := by
    intro x y h
    exact ⟨queueRespPER.symm h.1, h.2.symm⟩
  trans := by
    intro x y z h₁ h₂
    exact ⟨queueRespPER.trans h₁.1 h₂.1, h₁.2.trans h₂.2⟩

/-- The reference queue with its response augmented by the constant exposed
head `false`. -/
def runReferenceExposed (s : List Nat) (i : QueueReq) : RingResp × List Nat :=
  let r := runReference s i
  ((r.1, false), r.2)

/-- The reference machine with the exposed ring head in its responses. -/
def referenceExposedMachine : Machine QueueReq RingResp :=
  machineOfRun runReferenceExposed

/-- The circular queue with its response augmented by the post-transition ring
head. -/
def runCircularExposed (c : CircularState) (i : QueueReq) :
    RingResp × CircularState :=
  let r := runCircular c i
  ((r.1, r.2.head), r.2)

/-- The circular machine with the post-transition ring head exposed. -/
def circularExposedMachine : Machine QueueReq RingResp :=
  machineOfRun runCircularExposed

private theorem lastReply_machineOfRun_val {I O S : Type} (run : S → I → O × S)
    (s : S) (h : List I) (i : I) :
    LastReply (machineOfRun run) s h i ((run (runSteps run s h) i).1) := by
  refine ⟨runSteps run s h, (run (runSteps run s h) i).2, ?_, ?_⟩
  · induction h generalizing s with
    | nil => exact @RunTo.nil I O (machineOfRun run) s
    | cons j rest ih =>
        exact RunTo.cons
          (show ((run s j).1, (run s j).2) = run s j from rfl)
          (ih (run s j).2)
  · show ((run (runSteps run s h) i).1, (run (runSteps run s h) i).2) =
      run (runSteps run s h) i
    rfl

private theorem queueBehaviour_empty_push (tag : Bool) :
    queueBehaviour [] (QueueReq.push 0 tag) = QueueResp.pushed tag := by
  simp [queueBehaviour, runReference, runSteps, queueBound]

private theorem reference_lastReply_push (tag : Bool) :
    LastReply referenceMachine [] [] (QueueReq.push 0 tag) (QueueResp.pushed tag) := by
  have h := reference_realises_queueBehaviour [] (QueueReq.push 0 tag)
  rwa [queueBehaviour_empty_push tag] at h

private theorem referenceExposed_example :
    (runReferenceExposed (runSteps runReferenceExposed []
        [QueueReq.push 1 false, QueueReq.push 2 false]) (QueueReq.pop false)).1 =
      (QueueResp.popped 1 false, false) := by
  decide

private theorem circularExposed_example :
    (runCircularExposed (runSteps runCircularExposed circularEmpty
        [QueueReq.push 1 false, QueueReq.push 2 false]) (QueueReq.pop false)).1 =
      (QueueResp.popped 1 false, true) := by
  decide

/-- Representation independence for the admitted queue request and response
PERs, with two distinct representatives on each side. -/
theorem interactive_representation_independence :
    (QueueReq.push 0 false ≠ QueueReq.push 0 true ∧
      queueReqPER.rel (QueueReq.push 0 false) (QueueReq.push 0 true)) ∧
    (QueueResp.pushed false ≠ QueueResp.pushed true ∧
      queueRespPER.rel (QueueResp.pushed false) (QueueResp.pushed true)) ∧
    (∃ σ : Behaviour (PERQuot queueReqPER) (PERQuot queueRespPER),
      RealisesPER referenceMachine queueReqPER queueRespPER [] σ) ∧
    LastReply referenceMachine [] [] (QueueReq.push 0 false)
      (QueueResp.pushed false) ∧
    LastReply referenceMachine [] [] (QueueReq.push 0 true)
      (QueueResp.pushed true) := by
  refine ⟨?_, ?_, ?_, reference_lastReply_push false,
    reference_lastReply_push true⟩
  · exact ⟨by decide, by simp [queueReqPER]⟩
  · exact ⟨by decide, by simp [queueRespPER]⟩
  · exact (perBisim_self_iff_exists_realisesPER referenceMachine
      queueReqPER queueRespPER []).mp reference_perBisim_self

/-- Equivalent request representatives bind distinct response representatives
to the same realised quotient-behaviour value at empty history. -/
theorem interactive_representative_independence
    {σ : Behaviour (PERQuot queueReqPER) (PERQuot queueRespPER)}
    (hσ : RealisesPER referenceMachine queueReqPER queueRespPER [] σ)
    (hpF : OpenCTT.PER.Mem queueReqPER (QueueReq.push 0 false))
    (hpT : OpenCTT.PER.Mem queueReqPER (QueueReq.push 0 true))
    (hoF : OpenCTT.PER.Mem queueRespPER (QueueResp.pushed false))
    (hoT : OpenCTT.PER.Mem queueRespPER (QueueResp.pushed true)) :
    QueueReq.push 0 false ≠ QueueReq.push 0 true ∧
      queueReqPER.rel (QueueReq.push 0 false) (QueueReq.push 0 true) ∧
      QueueResp.pushed false ≠ QueueResp.pushed true ∧
      queueRespPER.rel (QueueResp.pushed false) (QueueResp.pushed true) ∧
      perClass queueRespPER (QueueResp.pushed false) hoF =
        σ (quotientList queueReqPER [])
          (perClass queueReqPER (QueueReq.push 0 false) hpF) ∧
      perClass queueRespPER (QueueResp.pushed true) hoT =
        σ (quotientList queueReqPER [])
          (perClass queueReqPER (QueueReq.push 0 true) hpT) ∧
      LastReply referenceMachine [] [] (QueueReq.push 0 false)
        (QueueResp.pushed false) ∧
      LastReply referenceMachine [] [] (QueueReq.push 0 true)
        (QueueResp.pushed true) := by
  refine ⟨by decide, by simp [queueReqPER], by decide,
    by simp [queueRespPER], ?_, ?_, reference_lastReply_push false,
    reference_lastReply_push true⟩
  · rcases hσ [] ⟨QueueReq.push 0 false, hpF⟩ with ⟨o, ho, hr, hclass⟩
    have hoeq : o = QueueResp.pushed false :=
      lastReply_det hr (reference_lastReply_push false)
    subst hoeq
    exact (perClass_eq_iff.mpr ho).symm.trans hclass
  · rcases hσ [] ⟨QueueReq.push 0 true, hpT⟩ with ⟨o, ho, hr, hclass⟩
    have hoeq : o = QueueResp.pushed true :=
      lastReply_det hr (reference_lastReply_push true)
    subst hoeq
    exact (perClass_eq_iff.mpr ho).symm.trans hclass

/-- Exactly `failLimit` successful requests are reachable from the failing
server's initial state. -/
theorem failingServer_reaches_limit :
    Reachable failingServer (0 : Nat) failLimit := by
  have h : ∀ n : Nat, n ≤ failLimit → Reachable failingServer (0 : Nat) n := by
    intro n hn
    induction n with
    | zero => exact @Reachable.refl Unit Unit failingServer (0 : Nat)
    | succ k ih =>
        have hk : k < failLimit := by omega
        exact Reachable.extend (ih (by omega))
          (show failingServer.step k () () (k + 1) from ⟨rfl, hk, rfl⟩)
  exact h failLimit (Nat.le_refl _)

/-- After reaching the limit the failing server is not responsive. -/
theorem failingServer_not_responsive :
    ¬ Responsive failingServer (0 : Nat) := by
  intro hresp
  rcases hresp failLimit failingServer_reaches_limit () with ⟨o, s', hstep⟩
  rcases hstep with ⟨_, hlt, _⟩
  exact Nat.lt_irrefl failLimit hlt

/-- The failing server realises no behaviour at its initial state. -/
theorem failingServer_no_realises :
    ¬ ∃ σ : Behaviour Unit Unit, Realises failingServer (0 : Nat) σ := by
  rintro ⟨σ, hσ⟩
  exact failingServer_not_responsive
    ((exists_realises_iff_responsive failingServer (0 : Nat)).mp ⟨σ, hσ⟩)

/-- A reachable state of the spin server has a request with no transition. -/
theorem spinServer_spins_on_reachable_request :
    Reachable spinServer (0 : Nat) (1 : Nat) ∧
      ¬ ∃ o s', spinServer.step (1 : Nat) SpinReq.spin o s' := by
  constructor
  · exact Reachable.step
      (show spinServer.step (0 : Nat) SpinReq.ask () (1 : Nat) from ⟨rfl, rfl, rfl⟩)
      (@Reachable.refl SpinReq Unit spinServer (1 : Nat))
  · rintro ⟨o, s', hstep⟩
    rcases hstep with ⟨hi, _, _⟩
    cases hi

/-- The spin server is not responsive. -/
theorem spinServer_not_responsive :
    ¬ Responsive spinServer (0 : Nat) := by
  intro hresp
  rcases spinServer_spins_on_reachable_request with ⟨hreach, hno⟩
  rcases hresp (1 : Nat) hreach SpinReq.spin with ⟨o, s', hstep⟩
  exact hno ⟨o, s', hstep⟩

/-- The spin server realises no behaviour at its initial state. -/
theorem spinServer_no_realises :
    ¬ ∃ σ : Behaviour SpinReq Unit, Realises spinServer (0 : Nat) σ := by
  rintro ⟨σ, hσ⟩
  exact spinServer_not_responsive
    ((exists_realises_iff_responsive spinServer (0 : Nat)).mp ⟨σ, hσ⟩)

/-- Exposing the ring head makes the same admitted history and request yield
responses unrelated by the exposed response PER. -/
theorem ringExposure_violates_response_PER :
    ∀ o₁ o₂ : RingResp,
      LastReply referenceExposedMachine [] [QueueReq.push 1 false, QueueReq.push 2 false]
        (QueueReq.pop false) o₁ →
      LastReply circularExposedMachine circularEmpty [QueueReq.push 1 false, QueueReq.push 2 false]
        (QueueReq.pop false) o₂ →
      ¬ ringRespPER.rel o₁ o₂ := by
  intro o₁ o₂ h₁ h₂
  have hr₁ : LastReply referenceExposedMachine []
      [QueueReq.push 1 false, QueueReq.push 2 false] (QueueReq.pop false)
      (QueueResp.popped 1 false, false) := by
    have h := lastReply_machineOfRun_val runReferenceExposed []
      [QueueReq.push 1 false, QueueReq.push 2 false] (QueueReq.pop false)
    rw [referenceExposed_example] at h
    exact h
  have hr₂ : LastReply circularExposedMachine circularEmpty
      [QueueReq.push 1 false, QueueReq.push 2 false] (QueueReq.pop false)
      (QueueResp.popped 1 false, true) := by
    have h := lastReply_machineOfRun_val runCircularExposed circularEmpty
      [QueueReq.push 1 false, QueueReq.push 2 false] (QueueReq.pop false)
    rw [circularExposed_example] at h
    exact h
  have he₁ : o₁ = (QueueResp.popped 1 false, false) := lastReply_det h₁ hr₁
  have he₂ : o₂ = (QueueResp.popped 1 false, true) := lastReply_det h₂ hr₂
  rw [he₁, he₂]
  intro hrel
  have hhead : false = true := hrel.2
  exact Bool.noConfusion hhead

/-- Ring-head exposure prevents the two exposed machines from sharing a
quotient-valued behaviour under the exposed response PER. -/
theorem ringExposure_no_common_realisesPER :
    ¬ ∃ σ : Behaviour (PERQuot queueReqPER) (PERQuot ringRespPER),
      RealisesPER referenceExposedMachine queueReqPER ringRespPER [] σ ∧
      RealisesPER circularExposedMachine queueReqPER ringRespPER circularEmpty σ := by
  rintro ⟨σ, hR, hC⟩
  let hA : List (PERAdmitted queueReqPER) :=
    [⟨QueueReq.push 1 false, by simp [OpenCTT.PER.Mem, queueReqPER]⟩,
     ⟨QueueReq.push 2 false, by simp [OpenCTT.PER.Mem, queueReqPER]⟩]
  let iA : PERAdmitted queueReqPER :=
    ⟨QueueReq.pop false, by simp [OpenCTT.PER.Mem, queueReqPER]⟩
  rcases hR hA iA with ⟨o₁, ho₁, hr₁, hc₁⟩
  rcases hC hA iA with ⟨o₂, ho₂, hr₂, hc₂⟩
  have hr₁' : LastReply referenceExposedMachine []
      [QueueReq.push 1 false, QueueReq.push 2 false] (QueueReq.pop false) o₁ := by
    simpa [hA, iA] using hr₁
  have hr₂' : LastReply circularExposedMachine circularEmpty
      [QueueReq.push 1 false, QueueReq.push 2 false] (QueueReq.pop false) o₂ := by
    simpa [hA, iA] using hr₂
  have hnot := ringExposure_violates_response_PER o₁ o₂ hr₁' hr₂'
  have hclass : perClass ringRespPER o₁ ho₁ = perClass ringRespPER o₂ ho₂ :=
    hc₁.trans hc₂.symm
  exact hnot (perClass_eq_iff.mp hclass)

/-- A server that splits equal request representatives answers unrelated
responses. -/
theorem representativeSplitting_distinguishes :
    queueReqPER.rel (QueueReq.push 0 false) (QueueReq.push 0 true) ∧
      LastReply splitServer () [] (QueueReq.push 0 false) false ∧
      LastReply splitServer () [] (QueueReq.push 0 true) true ∧
      ¬ boolEqPER.rel false true := by
  refine ⟨by simp [queueReqPER], ?_, ?_, by simp [boolEqPER]⟩
  · exact ⟨(), (), @RunTo.nil QueueReq Bool splitServer (), rfl⟩
  · exact ⟨(), (), @RunTo.nil QueueReq Bool splitServer (), rfl⟩

/-- A representative-splitting server realises no quotient-valued behaviour
under the request and equality response PERs. -/
theorem representativeSplitting_no_realisesPER :
    ¬ ∃ σ : Behaviour (PERQuot queueReqPER) (PERQuot boolEqPER),
      RealisesPER splitServer queueReqPER boolEqPER () σ := by
  rintro ⟨σ, hσ⟩
  let iF : PERAdmitted queueReqPER :=
    ⟨QueueReq.push 0 false, by simp [OpenCTT.PER.Mem, queueReqPER]⟩
  let iT : PERAdmitted queueReqPER :=
    ⟨QueueReq.push 0 true, by simp [OpenCTT.PER.Mem, queueReqPER]⟩
  rcases hσ [] iF with ⟨oF, hoF, hrF, _⟩
  rcases hσ [] iT with ⟨oT, hoT, hrT, _⟩
  have hrel : boolEqPER.rel oF oT :=
    realisesPER_input_independent hσ []
      (by simp [iF, iT, queueReqPER]) hoF hoT hrF hrT
  have hrF' : LastReply splitServer () [] (QueueReq.push 0 false) oF := by
    simpa [iF] using hrF
  have hrT' : LastReply splitServer () [] (QueueReq.push 0 true) oT := by
    simpa [iT] using hrT
  have hoFeq : oF = false :=
    lastReply_det hrF' ⟨(), (), @RunTo.nil QueueReq Bool splitServer (), rfl⟩
  have hoTeq : oT = true :=
    lastReply_det hrT' ⟨(), (), @RunTo.nil QueueReq Bool splitServer (), rfl⟩
  rw [hoFeq, hoTeq] at hrel
  simp [boolEqPER] at hrel

end InteractiveExample
end OpenCTT
