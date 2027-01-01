import OpenCTT.Concurrency.Interference
import OpenCTT.Concurrency.Opening
import OpenCTT.Concurrency.SharedQueue
import OpenCTT.Concurrency.Cell
import OpenCTT.Concurrency.Assessment
import OpenCTT.Interactive.Machine
import OpenCTT.Interactive.Behaviour
import OpenCTT.Examples.Queue
import OpenCTT.Resources.Server
import OpenCTT.Resources.Cell
import OpenCTT.Resources.Client
import OpenCTT.Examples.CellServer
import OpenCTT.Examples.CellClient
import OpenCTT.Core.Realisation

/-!
Concrete concurrency examples: a counted bounded FIFO queue with a two-stage
private body, opening and restoration, two-thread interference and linearisation
orders, executable step-index collapse checks, and the landed one-request cell
shared-queue instance.
-/

namespace OpenCTT
namespace ConcurrencyExample

open OpenCTT.Interactive
open OpenCTT.Queue
open OpenCTT.Concurrency
open OpenCTT.Resources
open OpenCTT.Resources.CellServer
open OpenCTT.Resources.CellClient

abbrev Thread := Bool

abbrev CountedState := Nat × List QueueResp × List Nat

def countedInv (s : CountedState) : Prop :=
      s.1 = s.2.1.length ∧ s.2.2.length ≤ queueBound

def countedRun (s : CountedState) (i : QueueReq) :
      QueueResp × CountedState :=
      let r := runReference s.2.2 i
      (r.1, (s.1 + 1, s.2.1 ++ [r.1], r.2))

def countedMachine : Machine QueueReq QueueResp :=
      machineOfRun countedRun

abbrev QueueCell := CountedState × QueueReq × Nat × QueueResp

def queuePInv (p : QueueCell) : Prop :=
      match p.2.2.1 with
      | 0 => countedInv p.1
      | 1 => p.1.1 = p.1.2.1.length + 1 ∧ p.1.2.2.length ≤ queueBound
      | 2 => countedInv p.1
      | _ => False

def queueOpen (_ : Thread) (s : CountedState) (i : QueueReq)
      (p : QueueCell) : Prop :=
      p = (s, i, 0, QueueResp.empty false)

inductive queueBody : QueueCell → QueueCell → Prop
      | count (s : CountedState) (i : QueueReq) (o : QueueResp) :
          queueBody (s, i, 0, o) ((s.1 + 1, s.2.1, s.2.2), i, 1, o)
      | commit (s : CountedState) (i : QueueReq) (o : QueueResp) :
          queueBody (s, i, 1, o)
            (let r := runReference s.2.2 i
             ((s.1, s.2.1 ++ [r.1], r.2), i, 2, r.1))

def queueRestore (_ : Thread) (p : QueueCell) (o : QueueResp)
      (s' : CountedState) : Prop :=
      p.2.2.1 = 2 ∧ s' = p.1 ∧ o = p.2.2.2

def queueSharedQueue : SharedQueue Thread QueueReq QueueResp where
      seq := countedMachine
      init := ((0, [], []) : CountedState)
      Inv := countedInv
      Private := QueueCell
      PInv := queuePInv
      protocol :=
        { «open» := queueOpen
          body := queueBody
          restore := queueRestore }

private theorem runReference_length_le (s : List Nat) (i : QueueReq)
    (h : s.length ≤ queueBound) :
    (runReference s i).2.length ≤ queueBound := by
  cases i with
  | push n tag =>
      unfold runReference
      by_cases hlt : s.length < queueBound
      · simp [hlt, List.length_append]
        omega
      · simp [hlt]
        exact h
  | pop tag =>
      cases s with
      | nil => simp [runReference, queueBound]
      | cons x xs =>
          simp only [List.length_cons] at h
          simp [runReference]
          omega

private theorem queueBody_noStep_from_stage2 {p q : QueueCell}
    (h : queueBody p q) (h2 : p.2.2.1 = 2) : False := by
  cases h with
  | count s i o => simp at h2
  | commit s i o => simp at h2

private theorem queueBody_star_from_stage2 {p p' : QueueCell}
    (h : Star queueBody p p') (h2 : p.2.2.1 = 2) : p' = p := by
  cases h with
  | refl => rfl
  | step hrel _ =>
      exact absurd h2 (fun _ => queueBody_noStep_from_stage2 hrel h2)

private theorem queueBody_step_cases {p q : QueueCell} (h : queueBody p q) :
    (∃ s i o, p = (s, i, 0, o) ∧
      q = ((s.1 + 1, s.2.1, s.2.2), i, 1, o)) ∨
    (∃ s i o, p = (s, i, 1, o) ∧
      q = (let r := runReference s.2.2 i
           ((s.1, s.2.1 ++ [r.1], r.2), i, 2, r.1))) := by
  cases h with
  | count s i o => exact Or.inl ⟨s, i, o, rfl, rfl⟩
  | commit s i o => exact Or.inr ⟨s, i, o, rfl, rfl⟩

private theorem queueBody_star_stage1 {s : CountedState} {i : QueueReq}
    {o : QueueResp} {p' : QueueCell}
    (h : Star queueBody ((s.1 + 1, s.2.1, s.2.2), i, 1, o) p') :
    p' = ((s.1 + 1, s.2.1, s.2.2), i, 1, o) ∨
    p' = (let r := runReference s.2.2 i
          ((s.1 + 1, s.2.1 ++ [r.1], r.2), i, 2, r.1)) := by
  let p0 : QueueCell := ((s.1 + 1, s.2.1, s.2.2), i, 1, o)
  change Star queueBody p0 p' at h
  change p' = p0 ∨
    p' = (let r := runReference s.2.2 i
          ((s.1 + 1, s.2.1 ++ [r.1], r.2), i, 2, r.1))
  refine Star.rec (motive := fun a b _ =>
    a = p0 → (b = p0 ∨
      b = (let r := runReference s.2.2 i
           ((s.1 + 1, s.2.1 ++ [r.1], r.2), i, 2, r.1)))) ?_ ?_ h rfl
  · intro x hx
    exact Or.inl hx
  · intro a b c hrel htail _ih hstart
    rw [hstart] at hrel
    rcases queueBody_step_cases hrel with
      ⟨s0, i0, o0, hp, hq⟩ | ⟨s0, i0, o0, hp, hq⟩
    · have hstage : (1 : Nat) = 0 :=
        congrArg (fun c : QueueCell => c.2.2.1) hp
      omega
    · have hstate : s0 = (s.1 + 1, s.2.1, s.2.2) :=
        (congrArg Prod.fst hp).symm
      have hrest : (i, 1, o) = (i0, 1, o0) := congrArg Prod.snd hp
      have hi : i = i0 := congrArg Prod.fst hrest
      have h2b : b.2.2.1 = 2 := by
        rw [hq]
      have hbc : c = b := queueBody_star_from_stage2 htail h2b
      right
      rw [hbc, hq]
      simp [hstate, ← hi]

private theorem queueBody_star_cases {s : CountedState} {i : QueueReq}
    {o : QueueResp} {p' : QueueCell}
    (h : Star queueBody (s, i, 0, o) p') :
    p' = (s, i, 0, o) ∨
    p' = ((s.1 + 1, s.2.1, s.2.2), i, 1, o) ∨
    p' = (let r := runReference s.2.2 i
          ((s.1 + 1, s.2.1 ++ [r.1], r.2), i, 2, r.1)) := by
  cases h with
  | refl => exact Or.inl rfl
  | step hrel htail =>
      rcases queueBody_step_cases hrel with
        ⟨s0, i0, o0, hp, hq⟩ | ⟨s0, i0, o0, hp, hq⟩
      · have hstate : s = s0 := congrArg Prod.fst hp
        have hrest : (i, 0, o) = (i0, 0, o0) := congrArg Prod.snd hp
        have hi : i = i0 := congrArg Prod.fst hrest
        have ho : o = o0 :=
          congrArg (fun t : QueueReq × Nat × QueueResp => t.2.2) hrest
        rw [hq] at htail
        rcases queueBody_star_stage1 htail with h1 | h2
        · subst hstate
          subst hi
          subst ho
          exact Or.inr (Or.inl h1)
        · subst hstate
          subst hi
          subst ho
          exact Or.inr (Or.inr h2)
      · have hstage : (0 : Nat) = 1 :=
          congrArg (fun c : QueueCell => c.2.2.1) hp
        omega

private theorem runRef_push7_nil :
    runReference [] (QueueReq.push 7 false) = (QueueResp.pushed false, [7]) := by
  decide

private theorem countedRun_push7_nil :
    countedRun ((0, [], []) : CountedState) (QueueReq.push 7 false) =
      (QueueResp.pushed false,
        ((1, [QueueResp.pushed false], [7]) : CountedState)) := by
  decide

private theorem countedRun_push1_nil :
    countedRun ((0, [], []) : CountedState) (QueueReq.push 1 false) =
      (QueueResp.pushed false,
        ((1, [QueueResp.pushed false], [1]) : CountedState)) := by
  decide

private theorem countedRun_push2_nil :
    countedRun ((0, [], []) : CountedState) (QueueReq.push 2 false) =
      (QueueResp.pushed false,
        ((1, [QueueResp.pushed false], [2]) : CountedState)) := by
  decide

private theorem countedRun_push2_one :
    countedRun ((1, [QueueResp.pushed false], [1]) : CountedState)
      (QueueReq.push 2 false) =
      (QueueResp.pushed false,
        ((2, [QueueResp.pushed false, QueueResp.pushed false], [1, 2]) :
          CountedState)) := by
  decide

private theorem countedRun_push1_two :
    countedRun ((1, [QueueResp.pushed false], [2]) : CountedState)
      (QueueReq.push 1 false) =
      (QueueResp.pushed false,
        ((2, [QueueResp.pushed false, QueueResp.pushed false], [2, 1]) :
          CountedState)) := by
  decide

private theorem countedRun_pop_two :
    countedRun ((2, [QueueResp.pushed false, QueueResp.pushed false], [1, 2]) :
        CountedState) (QueueReq.pop false) =
      (QueueResp.popped 1 false,
        ((3, [QueueResp.pushed false, QueueResp.pushed false,
          QueueResp.popped 1 false], [2]) : CountedState)) := by
  decide

theorem queueSharedQueue_valid : queueSharedQueue.Valid := by
  unfold SharedQueue.Valid
  refine ⟨?_, ?_, ?_⟩
  · simp [queueSharedQueue, countedInv, queueBound]
  · unfold OpenProtocol.Valid
    refine ⟨?_, ?_, ?_⟩
    · intro t s i p hinv hopen
      change p = (s, i, 0, QueueResp.empty false) at hopen
      subst hopen
      change countedInv s
      exact hinv
    · intro p p' hp hbody
      cases hbody with
      | count s i o =>
          change queuePInv (s, i, 0, o) at hp
          have h0 : countedInv s := by
            simpa [queuePInv] using hp
          change (s.1 + 1 = s.2.1.length + 1 ∧ s.2.2.length ≤ queueBound)
          have h1 : s.1 = s.2.1.length := h0.1
          exact ⟨by omega, h0.2⟩
      | commit s i o =>
          change queuePInv (s, i, 1, o) at hp
          have h1 : s.1 = s.2.1.length + 1 ∧ s.2.2.length ≤ queueBound := by
            simpa [queuePInv] using hp
          change (s.1 = (s.2.1 ++ [(runReference s.2.2 i).1]).length ∧
            (runReference s.2.2 i).2.length ≤ queueBound)
          exact ⟨by simpa [List.length_append] using h1.1,
            runReference_length_le s.2.2 i h1.2⟩
    · intro t p o s' hp hrestore
      rcases hrestore with ⟨hstage, hs', _⟩
      change queuePInv p at hp
      have hinv : countedInv p.1 := by
        unfold queuePInv at hp
        rw [hstage] at hp
        simpa using hp
      rw [hs']
      exact hinv
  · intro t s s' i p p' o hopen hbody hrestore
    change p = (s, i, 0, QueueResp.empty false) at hopen
    subst hopen
    rcases hrestore with ⟨hstage, hs', ho⟩
    rcases queueBody_star_cases hbody with h0 | h1 | h2
    · rw [h0] at hstage
      change (0 : Nat) = 2 at hstage
      omega
    · rw [h1] at hstage
      change (1 : Nat) = 2 at hstage
      omega
    · rw [h2] at hs' ho
      change (o, s') = countedRun s i
      rw [hs', ho]
      dsimp only
      rfl

def cellSharedQueue : SharedQueue Bool CellOp Int :=
      serverQueue (cellServer 0) cellInv (cellResourcePER 0)
        (cellStart.state, cellStart.owned)

def queuePush1Event : Event Thread QueueReq QueueResp :=
      ⟨true, QueueReq.push 1 false, QueueResp.pushed false⟩

def queuePush2Event : Event Thread QueueReq QueueResp :=
      ⟨false, QueueReq.push 2 false, QueueResp.pushed false⟩

def queuePopEvent : Event Thread QueueReq QueueResp :=
      ⟨true, QueueReq.pop false, QueueResp.popped 1 false⟩

theorem queueSectionStep {s : CountedState} {i : QueueReq}
      (t : Thread) (hinv : countedInv s) :
      queueSharedQueue.SectionStep t s i (countedRun s i).1 (countedRun s i).2 := by
  have _hcounted : countedInv s := hinv
  unfold SharedQueue.SectionStep OpenedStep
  change ∃ p p', queueOpen t s i p ∧ Star queueBody p p' ∧
    queueRestore t p' (countedRun s i).1 (countedRun s i).2
  let r := runReference s.2.2 i
  let p' : QueueCell := ((s.1 + 1, s.2.1 ++ [r.1], r.2), i, 2, r.1)
  refine ⟨(s, i, 0, QueueResp.empty false), p', rfl, ?_, ?_⟩
  · refine Star.step (queueBody.count s i (QueueResp.empty false)) ?_
    refine Star.step ?_ (Star.refl p')
    simpa [p', r] using
      queueBody.commit ((s.1 + 1, s.2.1, s.2.2) : CountedState) i
        (QueueResp.empty false)
  · unfold queueRestore countedRun
    refine ⟨rfl, ?_, ?_⟩
    · rfl
    · rfl

theorem queue_opening_example :
      queueOpen true ((0, [], []) : CountedState) (QueueReq.push 7 false)
        (((0, [], []) : CountedState), QueueReq.push 7 false, 0,
          QueueResp.empty false) ∧
      queueBody (((0, [], []) : CountedState), QueueReq.push 7 false, 0,
          QueueResp.empty false)
        (((1, [], []) : CountedState), QueueReq.push 7 false, 1,
          QueueResp.empty false) ∧
      queuePInv (((1, [], []) : CountedState), QueueReq.push 7 false, 1,
        QueueResp.empty false) ∧
      ¬ countedInv ((1, [], []) : CountedState) ∧
      queueBody (((1, [], []) : CountedState), QueueReq.push 7 false, 1,
          QueueResp.empty false)
        (((1, [QueueResp.pushed false], [7]) : CountedState),
          QueueReq.push 7 false, 2, QueueResp.pushed false) ∧
      queuePInv (((1, [QueueResp.pushed false], [7]) : CountedState),
        QueueReq.push 7 false, 2, QueueResp.pushed false) ∧
      countedInv ((1, [QueueResp.pushed false], [7]) : CountedState) ∧
      queueRestore true
        (((1, [QueueResp.pushed false], [7]) : CountedState),
          QueueReq.push 7 false, 2, QueueResp.pushed false)
        (QueueResp.pushed false) ((1, [QueueResp.pushed false], [7]) :
          CountedState) ∧
      queueSharedQueue.SectionStep true ((0, [], []) : CountedState)
        (QueueReq.push 7 false) (QueueResp.pushed false)
        ((1, [QueueResp.pushed false], [7]) : CountedState) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact queueBody.count ((0, [], []) : CountedState)
      (QueueReq.push 7 false) (QueueResp.empty false)
  · simp [queuePInv, queueBound]
  · simp [countedInv]
  · have h := queueBody.commit ((1, [], []) : CountedState)
      (QueueReq.push 7 false) (QueueResp.empty false)
    rw [runRef_push7_nil] at h
    exact h
  · simp [queuePInv, countedInv, queueBound]
  · simp [countedInv, queueBound]
  · unfold queueRestore
    exact ⟨rfl, rfl, rfl⟩
  · have hsec := queueSectionStep (s := ((0, [], []) : CountedState))
      (i := QueueReq.push 7 false) true (by simp [countedInv, queueBound])
    simpa [countedRun_push7_nil] using hsec

theorem queue_interference_example :
      queueSharedQueue.SectionStep true ((0, [], []) : CountedState)
        (QueueReq.push 1 false) (QueueResp.pushed false)
        ((1, [QueueResp.pushed false], [1]) : CountedState) ∧
      queueSharedQueue.SectionStep false
        ((1, [QueueResp.pushed false], [1]) : CountedState)
        (QueueReq.push 2 false) (QueueResp.pushed false)
        ((2, [QueueResp.pushed false, QueueResp.pushed false], [1, 2]) :
          CountedState) ∧
      otherSteps (queueSystem queueSharedQueue) false
        ((0, [], []) : CountedState)
        ((1, [QueueResp.pushed false], [1]) : CountedState) ∧
      ConcRun queueSharedQueue ((0, [], []) : CountedState)
        [queuePush1Event, queuePush2Event]
        ((2, [QueueResp.pushed false, QueueResp.pushed false], [1, 2]) :
          CountedState) ∧
      countedInv ((0, [], []) : CountedState) ∧
      countedInv ((1, [QueueResp.pushed false], [1]) : CountedState) ∧
      countedInv ((2, [QueueResp.pushed false, QueueResp.pushed false],
        [1, 2]) : CountedState) := by
  have h1 : queueSharedQueue.SectionStep true ((0, [], []) : CountedState)
      (QueueReq.push 1 false) (QueueResp.pushed false)
      ((1, [QueueResp.pushed false], [1]) : CountedState) := by
    simpa [countedRun_push1_nil] using
      queueSectionStep (s := ((0, [], []) : CountedState))
        (i := QueueReq.push 1 false) true (by simp [countedInv, queueBound])
  have h2 : queueSharedQueue.SectionStep false
      ((1, [QueueResp.pushed false], [1]) : CountedState)
      (QueueReq.push 2 false) (QueueResp.pushed false)
      ((2, [QueueResp.pushed false, QueueResp.pushed false], [1, 2]) :
        CountedState) := by
    simpa [countedRun_push2_one] using
      queueSectionStep (s := ((1, [QueueResp.pushed false], [1]) : CountedState))
        (i := QueueReq.push 2 false) false (by simp [countedInv, queueBound])
  refine ⟨h1, h2, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨true, by decide, ?_⟩
    exact ⟨QueueReq.push 1 false, QueueResp.pushed false, h1⟩
  · exact ConcRun.cons h1 (ConcRun.cons h2
      (ConcRun.nil (C := queueSharedQueue)
        ((2, [QueueResp.pushed false, QueueResp.pushed false],
          [1, 2]) : CountedState)))
  · simp [countedInv, queueBound]
  · simp [countedInv, queueBound]
  · simp [countedInv, queueBound]

theorem queue_prefix_invariant_example :
      countedInv ((0, [], []) : CountedState) ∧
      countedInv ((1, [QueueResp.pushed false], [1]) : CountedState) ∧
      countedInv ((2, [QueueResp.pushed false, QueueResp.pushed false],
        [1, 2]) : CountedState) ∧
      countedInv ((3, [QueueResp.pushed false, QueueResp.pushed false,
        QueueResp.popped 1 false], [2]) : CountedState) := by
  refine ⟨by simp [countedInv, queueBound], by simp [countedInv, queueBound],
    by simp [countedInv, queueBound], by simp [countedInv, queueBound]⟩

theorem queue_linearisation_orders_example :
      Linearises countedMachine ((0, [], []) : CountedState)
        [queuePush1Event, queuePush2Event]
        [queuePush1Event, queuePush2Event] ∧
      Linearises countedMachine ((0, [], []) : CountedState)
        [queuePush1Event, queuePush2Event]
        [queuePush2Event, queuePush1Event] ∧
      ExecTo countedMachine ((0, [], []) : CountedState)
        [queuePush1Event, queuePush2Event]
        ((2, [QueueResp.pushed false, QueueResp.pushed false], [1, 2]) :
          CountedState) ∧
      ExecTo countedMachine ((0, [], []) : CountedState)
        [queuePush2Event, queuePush1Event]
        ((2, [QueueResp.pushed false, QueueResp.pushed false], [2, 1]) :
          CountedState) ∧
      queueBehaviour [QueueReq.push 2 false] (QueueReq.push 1 false) =
        QueueResp.pushed false := by
  have hstep1 : countedMachine.step ((0, [], []) : CountedState)
      (QueueReq.push 1 false) (QueueResp.pushed false)
      ((1, [QueueResp.pushed false], [1]) : CountedState) := by
    unfold countedMachine machineOfRun
    exact countedRun_push1_nil.symm
  have hstep2 : countedMachine.step
      ((1, [QueueResp.pushed false], [1]) : CountedState)
      (QueueReq.push 2 false) (QueueResp.pushed false)
      ((2, [QueueResp.pushed false, QueueResp.pushed false], [1, 2]) :
        CountedState) := by
    unfold countedMachine machineOfRun
    exact countedRun_push2_one.symm
  have hstep2' : countedMachine.step ((0, [], []) : CountedState)
      (QueueReq.push 2 false) (QueueResp.pushed false)
      ((1, [QueueResp.pushed false], [2]) : CountedState) := by
    unfold countedMachine machineOfRun
    exact countedRun_push2_nil.symm
  have hstep1' : countedMachine.step
      ((1, [QueueResp.pushed false], [2]) : CountedState)
      (QueueReq.push 1 false) (QueueResp.pushed false)
      ((2, [QueueResp.pushed false, QueueResp.pushed false], [2, 1]) :
        CountedState) := by
    unfold countedMachine machineOfRun
    exact countedRun_push1_two.symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine { order_by_thread := fun _ => rfl, executes := ?_ }
    exact ⟨_, ExecTo.cons hstep1 (ExecTo.cons hstep2 (ExecTo.nil _))⟩
  · refine { order_by_thread := ?_, executes := ?_ }
    · intro t
      cases t <;> rfl
    · exact ⟨_, ExecTo.cons hstep2' (ExecTo.cons hstep1' (ExecTo.nil _))⟩
  · exact ExecTo.cons hstep1 (ExecTo.cons hstep2 (ExecTo.nil _))
  · exact ExecTo.cons hstep2' (ExecTo.cons hstep1' (ExecTo.nil _))
  · decide

theorem queue_pop_linearisation_example :
      Linearises countedMachine ((0, [], []) : CountedState)
        [queuePush1Event, queuePush2Event, queuePopEvent]
        [queuePush1Event, queuePush2Event, queuePopEvent] ∧
      ExecTo countedMachine ((0, [], []) : CountedState)
        [queuePush1Event, queuePush2Event, queuePopEvent]
        ((3, [QueueResp.pushed false, QueueResp.pushed false,
          QueueResp.popped 1 false], [2]) : CountedState) ∧
      queueBehaviour [QueueReq.push 1 false, QueueReq.push 2 false]
        (QueueReq.pop false) = QueueResp.popped 1 false := by
  have hstep1 : countedMachine.step ((0, [], []) : CountedState)
      (QueueReq.push 1 false) (QueueResp.pushed false)
      ((1, [QueueResp.pushed false], [1]) : CountedState) := by
    unfold countedMachine machineOfRun
    exact countedRun_push1_nil.symm
  have hstep2 : countedMachine.step
      ((1, [QueueResp.pushed false], [1]) : CountedState)
      (QueueReq.push 2 false) (QueueResp.pushed false)
      ((2, [QueueResp.pushed false, QueueResp.pushed false], [1, 2]) :
        CountedState) := by
    unfold countedMachine machineOfRun
    exact countedRun_push2_one.symm
  have hstep3 : countedMachine.step
      ((2, [QueueResp.pushed false, QueueResp.pushed false], [1, 2]) :
        CountedState)
      (QueueReq.pop false) (QueueResp.popped 1 false)
      ((3, [QueueResp.pushed false, QueueResp.pushed false,
        QueueResp.popped 1 false], [2]) : CountedState) := by
    unfold countedMachine machineOfRun
    exact countedRun_pop_two.symm
  refine ⟨?_, ?_, ?_⟩
  · refine { order_by_thread := fun _ => rfl, executes := ?_ }
    exact ⟨_, ExecTo.cons hstep1
      (ExecTo.cons hstep2 (ExecTo.cons hstep3 (ExecTo.nil _)))⟩
  · exact ExecTo.cons hstep1
      (ExecTo.cons hstep2 (ExecTo.cons hstep3 (ExecTo.nil _)))
  · decide

theorem invApprox_unindexed_example :
      Stable (fun b : Bool => b = true)
          (fun a b : Bool => a = true ∧ b = true) ∧
      (∀ (n : Nat) (b : Bool),
        InvApprox (fun x : Bool => x = true)
          (fun a b : Bool => a = true ∧ b = true) n b ↔ b = true) ∧
      InvApprox (fun b : Bool => b = true)
        (fun a b : Bool => a = true ∧ b = true) 2 true ∧
      ¬ InvApprox (fun b : Bool => b = true)
        (fun a b : Bool => a = true ∧ b = true) 2 false := by
  have hstable : Stable (fun b : Bool => b = true)
      (fun a b : Bool => a = true ∧ b = true) := by
    intro a b ha hr
    exact hr.2
  refine ⟨hstable, ?_, ?_, ?_⟩
  · intro n b
    exact invApprox_eq_of_stable hstable n b
  · exact (invApprox_eq_of_stable hstable 2 true).mpr rfl
  · intro h
    have h' : (false : Bool) = true :=
      (invApprox_eq_of_stable hstable 2 false).mp h
    exact absurd h' (by decide)

theorem clientRun_invariant_example :
      cellInv cellAfterSecond.state ∧
      cellInv cellStart.state ∧
      cellInv ((2 : Nat), ([7, 14] : List Int)) ∧
      cellClientFollowUp 7 7 = CellOp.add 7 := by
  refine ⟨?_, cellStart_witness.1, ?_, ?_⟩
  · exact boundaryRun_invariant (cellOneRequestRule 0)
      cellClient_twoStep.1 cellStart_witness.1 cellStart_witness.2.1
  · simp [cellInv]
  · decide

theorem cell_sharedQueue_opened_example :
      cellSharedQueue.SectionStep true (cellStart.state, cellStart.owned)
          (CellOp.add 2) 7 (cellAfterAdd2.state, cellAfterAdd2.owned) ∧
      cellSharedQueue.Inv (cellAfterAdd2.state, cellAfterAdd2.owned) ∧
      Stable cellSharedQueue.Inv
        (otherSteps (queueSystem cellSharedQueue) false) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold SharedQueue.SectionStep OpenedStep cellSharedQueue serverQueue
    refine ⟨(cellStart.state, cellStart.owned, CellOp.add 2),
      (cellStart.state, cellStart.owned, CellOp.add 2), rfl, Star.refl _, ?_⟩
    exact cellBoundary_example.1.1
  · change cellInv cellAfterAdd2.state ∧
      OpenCTT.PER.Mem (cellResourcePER 0) cellAfterAdd2.owned
    refine ⟨?_, ⟨⟨7, rfl⟩, ⟨7, rfl⟩⟩⟩
    simp [cellInv, cellAfterAdd2, boundaryStateOf]
  · exact serverQueue_interference_stable (cellOneRequestRule 0)
      (cellStart.state, cellStart.owned)
      ⟨cellStart_witness.1, cellStart_witness.2.1⟩ false

end ConcurrencyExample
end OpenCTT
