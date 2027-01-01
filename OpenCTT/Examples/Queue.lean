/-
Bounded FIFO queues: a reference list machine, a two-slot circular buffer and
a two-stack queue. Requests and responses carry an ignored Boolean tag, so the
request and response PERs each admit two distinct representatives.
-/

import OpenCTT.Interactive.Machine
import OpenCTT.Interactive.Behaviour
import OpenCTT.Interactive.Bisimulation
import OpenCTT.Interactive.Factorisation
import OpenCTT.Interactive.Model
import OpenCTT.Interactive.Representation
import OpenCTT.Core.Realisation

namespace OpenCTT
namespace Queue

open OpenCTT.Interactive

/-- Queue requests: push a number or pop the oldest element, each with an
ignored Boolean tag. -/
inductive QueueReq where
  | push (n : Nat) (tag : Bool)
  | pop (tag : Bool)
  deriving DecidableEq

/-- Queue responses: push acknowledged, popped value, or empty and full status,
each with the request's tag. -/
inductive QueueResp where
  | pushed (tag : Bool)
  | popped (n : Nat) (tag : Bool)
  | empty (tag : Bool)
  | full (tag : Bool)
  deriving DecidableEq

/-- Request PER: pushes are related by pushed value, pops are all related, and
pushes are unrelated to pops. -/
def queueReqPER : OpenCTT.PER QueueReq where
  rel x y := match x, y with
    | .push n _, .push m _ => n = m
    | .pop _, .pop _ => True
    | _, _ => False
  symm := by intro x y h; cases x <;> cases y <;> simp_all
  trans := by intro x y z h₁ h₂; cases x <;> cases y <;> cases z <;> simp_all

/-- Response PER: pushed, empty and full replies are related within each kind;
popped replies are related by popped value. -/
def queueRespPER : OpenCTT.PER QueueResp where
  rel x y := match x, y with
    | .pushed _, .pushed _ => True
    | .popped n _, .popped m _ => n = m
    | .empty _, .empty _ => True
    | .full _, .full _ => True
    | _, _ => False
  symm := by intro x y h; cases x <;> cases y <;> simp_all
  trans := by intro x y z h₁ h₂; cases x <;> cases y <;> cases z <;> simp_all

/-- Queue capacity bound. -/
def queueBound : Nat := 2

/-- Reference bounded FIFO queue as a functional list transition. -/
def runReference : List Nat → QueueReq → QueueResp × List Nat
  | s, .push n tag =>
      if s.length < queueBound then (QueueResp.pushed tag, s ++ [n])
      else (QueueResp.full tag, s)
  | s, .pop tag =>
      match s with
      | [] => (QueueResp.empty tag, [])
      | x :: xs => (QueueResp.popped x tag, xs)

/-- The reference queue as a machine. -/
def referenceMachine : Machine QueueReq QueueResp := machineOfRun runReference

/-- Two-slot circular buffer state: slots indexed by a Boolean head pointer,
with the current size. -/
structure CircularState where
  slots : Bool → Option Nat
  head : Bool
  size : Nat

/-- The empty circular buffer. -/
def circularEmpty : CircularState :=
  { slots := fun _ => none, head := false, size := 0 }

/-- The slot where the next pushed element is stored. -/
def circularTail (c : CircularState) : Bool :=
  if c.size = 0 then c.head else if c.size = 1 then !c.head else c.head

/-- The contents of the circular buffer in FIFO order. -/
def circularList (c : CircularState) : List Nat :=
  match c.size with
  | 0 => []
  | 1 => [(c.slots c.head).getD 0]
  | _ => [(c.slots c.head).getD 0, (c.slots (!c.head)).getD 0]

/-- Circular buffer invariant: size is within the bound, and occupied slots are
filled. -/
def circularInv (c : CircularState) : Prop :=
  c.size ≤ queueBound ∧
    (c.size ≥ 1 → ∃ x, c.slots c.head = some x) ∧
    (c.size = queueBound → ∃ x, c.slots (!c.head) = some x)

/-- Circular buffer transition on one request. -/
def runCircular (c : CircularState) (i : QueueReq) : QueueResp × CircularState :=
  match i with
  | .push n tag =>
      if c.size < queueBound then
        let pos := circularTail c
        let c' : CircularState :=
          { c with slots := fun b => if b = pos then some n else c.slots b,
                   size := c.size + 1 }
        (QueueResp.pushed tag, c')
      else (QueueResp.full tag, c)
  | .pop tag =>
      if c.size = 0 then (QueueResp.empty tag, c)
      else
        let v := (c.slots c.head).getD 0
        let c' : CircularState :=
          { slots := fun b => if b = c.head then none else c.slots b,
            head := !c.head, size := c.size - 1 }
        (QueueResp.popped v tag, c')

/-- The circular buffer as a machine. -/
def circularMachine : Machine QueueReq QueueResp := machineOfRun runCircular

/-- The circular buffer state after pushing 1, pushing 2, popping, and pushing
3: the head advances and the freed slot receives the new tail. -/
def circularWrapState : CircularState :=
  runSteps runCircular circularEmpty
    [QueueReq.push 1 false, QueueReq.push 2 false, QueueReq.pop false,
     QueueReq.push 3 false]

/-- Two-stack queue state: front stack and back stack. -/
abbrev TwoStackState := List Nat × List Nat

/-- The empty two-stack state. -/
def twoStackEmpty : TwoStackState := ([], [])

/-- The contents of the two-stack queue in FIFO order. -/
def twoStackList (st : TwoStackState) : List Nat := st.1 ++ st.2.reverse

/-- Two-stack queue transition on one request, transferring the back stack on
an empty-front pop. -/
def runTwoStack (st : TwoStackState) (i : QueueReq) : QueueResp × TwoStackState :=
  match i with
  | .push n tag =>
      if (twoStackList st).length < queueBound then
        (QueueResp.pushed tag, (st.1, n :: st.2))
      else (QueueResp.full tag, st)
  | .pop tag =>
      if st.1 = [] then
        match st.2.reverse with
        | [] => (QueueResp.empty tag, twoStackEmpty)
        | x :: xs => (QueueResp.popped x tag, (xs, []))
      else
        match st.1 with
        | [] => (QueueResp.empty tag, st)
        | x :: xs => (QueueResp.popped x tag, (xs, st.2))

/-- The two-stack queue as a machine. -/
def twoStackMachine : Machine QueueReq QueueResp := machineOfRun runTwoStack

/-- The two-stack state after pushing 1 and pushing 2. -/
def twoStackTransferState : TwoStackState :=
  runSteps runTwoStack twoStackEmpty
    [QueueReq.push 1 false, QueueReq.push 2 false]

/-- The behaviour determined by the reference queue: reply at a history is the
reference reply from the state reached by that history. -/
def queueBehaviour : Behaviour QueueReq QueueResp :=
  fun h i => (runReference (runSteps runReference [] h) i).1

private theorem runSteps_is_runTo {I O S : Type} (run : S → I → O × S) :
    ∀ (s : S) (h : List I), RunTo (machineOfRun run) s h (runSteps run s h)
  | s, [] => @RunTo.nil I O (machineOfRun run) s
  | s, i :: rest =>
      @RunTo.cons I O (machineOfRun run) s i (run s i).1 (run s i).2 rest
        (runSteps run (run s i).2 rest)
        (show ((run s i).1, (run s i).2) = run s i from rfl)
        (runSteps_is_runTo run (run s i).2 rest)

private theorem lastReply_machineOfRun {I O S : Type} (run : S → I → O × S)
    (s : S) (h : List I) (i : I) :
    LastReply (machineOfRun run) s h i ((run (runSteps run s h) i).1) := by
  refine ⟨runSteps run s h, (run (runSteps run s h) i).2, ?_, ?_⟩
  · exact runSteps_is_runTo run s h
  · show ((run (runSteps run s h) i).1, (run (runSteps run s h) i).2) =
      run (runSteps run s h) i
    rfl

private theorem runReference_push_pos (s : List Nat) (n : Nat) (tag : Bool)
    (h : s.length < queueBound) :
    runReference s (QueueReq.push n tag) = (QueueResp.pushed tag, s ++ [n]) := by
  simp [runReference, h]

private theorem runReference_push_neg (s : List Nat) (n : Nat) (tag : Bool)
    (h : ¬ s.length < queueBound) :
    runReference s (QueueReq.push n tag) = (QueueResp.full tag, s) := by
  simp [runReference, h]

private theorem length_append_singleton_le (s : List Nat) (n : Nat)
    (h : s.length < 2) : (List.append s [n]).length ≤ 2 := by
  simp [List.length_append]
  omega

private def CircularGood (s : List Nat) (c : CircularState) : Prop :=
  circularInv c ∧ circularList c = s

private theorem circularGood_empty : CircularGood [] circularEmpty := by
  simp [CircularGood, circularInv, circularList, circularEmpty, queueBound]

private theorem circularList_length (c : CircularState) (hc : circularInv c) :
    (circularList c).length = c.size := by
  rcases c with ⟨slots, head, size⟩
  have hle : size ≤ 2 := by
    simpa [queueBound] using hc.1
  rcases size with _ | _ | _ | n
  · rfl
  · rfl
  · rfl
  · omega

private theorem runCircular_step_spec {s : List Nat} {c : CircularState}
    (hgood : CircularGood s c) (i : QueueReq) :
    (runCircular c i).1 = (runReference s i).1 ∧
      CircularGood (runReference s i).2 (runCircular c i).2 := by
  rcases hgood with ⟨hinv, hlist⟩
  rcases c with ⟨slots, head, size⟩
  rcases hinv with ⟨hsize, hheadInv, hsecondInv⟩
  simp only [queueBound] at hsize hheadInv hsecondInv
  have hc : circularInv ⟨slots, head, size⟩ := ⟨hsize, hheadInv, hsecondInv⟩
  have hlen : s.length = size := by
    rw [← hlist]
    exact circularList_length ⟨slots, head, size⟩ hc
  cases i with
  | push n tag =>
      by_cases hlt : size < 2
      · rcases size with _ | _ | _ | k
        · have hs : s = [] := by
            rw [← hlist]
            simp [circularList]
          have hcirc : runCircular ⟨slots, head, 0⟩ (QueueReq.push n tag) =
              (QueueResp.pushed tag,
                { slots := fun b => if b = head then some n else slots b,
                  head := head, size := 1 }) := by
            simp [runCircular, circularTail, queueBound]
          have href : runReference [] (QueueReq.push n tag) =
              (QueueResp.pushed tag, [n]) := by
            simp [runReference, queueBound]
          rw [hs, hcirc, href]
          have hinv' : circularInv
              { slots := fun b => if b = head then some n else slots b,
                head := head, size := 1 } := by
            constructor
            · show (1 : Nat) ≤ 2
              omega
            · constructor
              · intro _
                exact ⟨n, by simp⟩
              · intro h
                have h' : (1 : Nat) = 2 := h
                omega
          have hlist' : circularList
              { slots := fun b => if b = head then some n else slots b,
                head := head, size := 1 } = [n] := by
            simp [circularList]
          exact ⟨rfl, hinv', hlist'⟩
        · have hs : s = [(slots head).getD 0] := by
            rw [← hlist]
            simp [circularList]
          obtain ⟨x, hx⟩ := hheadInv (by omega : 1 ≥ 1)
          have hne : head ≠ !head := by cases head <;> simp
          have hcirc : runCircular ⟨slots, head, 1⟩ (QueueReq.push n tag) =
              (QueueResp.pushed tag,
                { slots := fun b => if b = !head then some n else slots b,
                  head := head, size := 2 }) := by
            simp [runCircular, circularTail, queueBound]
          have href : runReference [(slots head).getD 0] (QueueReq.push n tag) =
              (QueueResp.pushed tag, [(slots head).getD 0, n]) := by
            simp [runReference, queueBound]
          rw [hs, hcirc, href]
          have hinv' : circularInv
              { slots := fun b => if b = !head then some n else slots b,
                head := head, size := 2 } := by
            constructor
            · show (2 : Nat) ≤ 2
              omega
            · constructor
              · intro _
                refine ⟨x, ?_⟩
                simp [hne, hx]
              · intro _
                exact ⟨n, by simp⟩
          have hlist' : circularList
              { slots := fun b => if b = !head then some n else slots b,
                head := head, size := 2 } = [(slots head).getD 0, n] := by
            simp [circularList, hne]
          exact ⟨rfl, hinv', hlist'⟩
        · omega
        · omega
      · have hge : 2 ≤ size := Nat.le_of_not_lt hlt
        have hsize2 : size = 2 := by omega
        subst hsize2
        have hcirc : runCircular ⟨slots, head, 2⟩ (QueueReq.push n tag) =
            (QueueResp.full tag, ⟨slots, head, 2⟩) := by
          simp [runCircular, queueBound]
        have href : runReference s (QueueReq.push n tag) =
            (QueueResp.full tag, s) := by
          simp [runReference, queueBound, hlen]
        rw [hcirc, href]
        exact ⟨rfl, hc, hlist⟩
  | pop tag =>
      rcases size with _ | _ | _ | k
      · have hs : s = [] := by
          rw [← hlist]
          simp [circularList]
        have hcirc : runCircular ⟨slots, head, 0⟩ (QueueReq.pop tag) =
            (QueueResp.empty tag, ⟨slots, head, 0⟩) := by
          simp [runCircular]
        have href : runReference [] (QueueReq.pop tag) =
            (QueueResp.empty tag, []) := by
          simp [runReference]
        rw [hs, hcirc, href]
        rw [hs] at hlist
        exact ⟨rfl, hc, hlist⟩
      · have hs : s = [(slots head).getD 0] := by
          rw [← hlist]
          simp [circularList]
        have hcirc : runCircular ⟨slots, head, 1⟩ (QueueReq.pop tag) =
            (QueueResp.popped ((slots head).getD 0) tag,
              { slots := fun b => if b = head then none else slots b,
                head := !head, size := 0 }) := by
          simp [runCircular]
        have href : runReference [(slots head).getD 0] (QueueReq.pop tag) =
            (QueueResp.popped ((slots head).getD 0) tag, []) := by
          simp [runReference]
        rw [hs, hcirc, href]
        have hinv' : circularInv
            { slots := fun b => if b = head then none else slots b,
              head := !head, size := 0 } := by
          constructor
          · show (0 : Nat) ≤ 2
            omega
          · constructor
            · intro h
              have h' : (1 : Nat) ≤ 0 := h
              omega
            · intro h
              have h' : (0 : Nat) = 2 := h
              omega
        have hlist' : circularList
            { slots := fun b => if b = head then none else slots b,
              head := !head, size := 0 } = [] := by
          simp [circularList]
        exact ⟨rfl, hinv', hlist'⟩
      · have hs : s =
            [(slots head).getD 0, (slots (!head)).getD 0] := by
          rw [← hlist]
          simp [circularList]
        have hne : (!head) ≠ head := by cases head <;> simp
        obtain ⟨x, hx⟩ := hsecondInv rfl
        have hcirc : runCircular ⟨slots, head, 2⟩ (QueueReq.pop tag) =
            (QueueResp.popped ((slots head).getD 0) tag,
              { slots := fun b => if b = head then none else slots b,
                head := !head, size := 1 }) := by
          simp [runCircular]
        have href : runReference
            [(slots head).getD 0, (slots (!head)).getD 0] (QueueReq.pop tag) =
            (QueueResp.popped ((slots head).getD 0) tag,
              [(slots (!head)).getD 0]) := by
          simp [runReference]
        rw [hs, hcirc, href]
        have hinv' : circularInv
            { slots := fun b => if b = head then none else slots b,
              head := !head, size := 1 } := by
          constructor
          · show (1 : Nat) ≤ 2
            omega
          · constructor
            · intro _
              refine ⟨x, ?_⟩
              simp [hne, hx]
            · intro h
              have h' : (1 : Nat) = 2 := h
              omega
        have hlist' : circularList
            { slots := fun b => if b = head then none else slots b,
              head := !head, size := 1 } = [(slots (!head)).getD 0] := by
          simp [circularList, hne]
        exact ⟨rfl, hinv', hlist'⟩
      · omega

private theorem circularGood_runSteps (h : List QueueReq) :
    ∀ (s : List Nat) (c : CircularState), CircularGood s c →
      CircularGood (runSteps runReference s h) (runSteps runCircular c h) := by
  induction h with
  | nil => intro s c hgood; exact hgood
  | cons i rest ih =>
      intro s c hgood
      have hstep := runCircular_step_spec hgood i
      exact ih (runReference s i).2 (runCircular c i).2 hstep.2

private def TwoStackGood (s : List Nat) (st : TwoStackState) : Prop :=
  twoStackList st = s

private theorem runTwoStack_step_spec {s : List Nat} {st : TwoStackState}
    (hgood : TwoStackGood s st) (i : QueueReq) :
    (runTwoStack st i).1 = (runReference s i).1 ∧
      TwoStackGood (runReference s i).2 (runTwoStack st i).2 := by
  have hlist : twoStackList st = s := hgood
  rcases st with ⟨front, back⟩
  simp only [twoStackList] at hlist
  cases i with
  | push n tag =>
      by_cases hlt : front.length + back.length < queueBound
      · have hslt : s.length < queueBound := by
          rw [← hlist]
          simpa [List.length_append] using hlt
        have htwo : runTwoStack (front, back) (QueueReq.push n tag) =
            (QueueResp.pushed tag, (front, n :: back)) := by
          simp [runTwoStack, twoStackList, List.length_append, hlt]
        have href : runReference s (QueueReq.push n tag) =
            (QueueResp.pushed tag, s ++ [n]) := by
          simp [runReference, hslt]
        rw [htwo, href]
        constructor
        · rfl
        · simp only [TwoStackGood, twoStackList, List.reverse_cons]
          rw [← List.append_assoc, hlist]
      · have hsge : ¬ s.length < queueBound := by
          rw [← hlist]
          simpa [List.length_append] using hlt
        have htwo : runTwoStack (front, back) (QueueReq.push n tag) =
            (QueueResp.full tag, (front, back)) := by
          simp [runTwoStack, twoStackList, List.length_append, hlt]
        have href : runReference s (QueueReq.push n tag) =
            (QueueResp.full tag, s) := by
          simp [runReference, hsge]
        rw [htwo, href]
        exact ⟨rfl, hlist⟩
  | pop tag =>
      cases front with
      | nil =>
          have hlist' : back.reverse = s := by
            simpa using hlist
          have hs : s = back.reverse := hlist'.symm
          have htwo : runTwoStack ([], back) (QueueReq.pop tag) =
              match back.reverse with
              | [] => (QueueResp.empty tag, twoStackEmpty)
              | x :: xs => (QueueResp.popped x tag, (xs, [])) := by
            simp [runTwoStack]
          rw [hs, htwo]
          generalize hrev : back.reverse = rev
          cases rev with
          | nil =>
              have href : runReference [] (QueueReq.pop tag) =
                  (QueueResp.empty tag, []) := by
                simp [runReference]
              rw [href]
              constructor
              · rfl
              · simp [TwoStackGood, twoStackList, twoStackEmpty]
          | cons x xs =>
              have href : runReference (x :: xs) (QueueReq.pop tag) =
                  (QueueResp.popped x tag, xs) := by
                simp [runReference]
              rw [href]
              constructor
              · rfl
              · simp [TwoStackGood, twoStackList]
      | cons f rest =>
          have hs : s = f :: (rest ++ back.reverse) := by
            rw [← hlist]
            rfl
          have htwo : runTwoStack (f :: rest, back) (QueueReq.pop tag) =
              (QueueResp.popped f tag, (rest, back)) := by
            simp [runTwoStack]
          have href : runReference (f :: (rest ++ back.reverse))
              (QueueReq.pop tag) = (QueueResp.popped f tag, rest ++ back.reverse) := by
            simp [runReference]
          rw [hs, htwo, href]
          constructor
          · rfl
          · simp [TwoStackGood, twoStackList]

private theorem twoStackGood_runSteps (h : List QueueReq) :
    ∀ (s : List Nat) (st : TwoStackState), TwoStackGood s st →
      TwoStackGood (runSteps runReference s h) (runSteps runTwoStack st h) := by
  induction h with
  | nil => intro s st hgood; exact hgood
  | cons i rest ih =>
      intro s st hgood
      have hstep := runTwoStack_step_spec hgood i
      exact ih (runReference s i).2 (runTwoStack st i).2 hstep.2

/-- The request PER has two distinct admitted representatives. -/
theorem queueReqPER_two_representatives :
    ∃ x y : QueueReq,
      x ≠ y ∧ OpenCTT.PER.Mem queueReqPER x ∧
        OpenCTT.PER.Mem queueReqPER y ∧ queueReqPER.rel x y := by
  refine ⟨QueueReq.push 0 false, QueueReq.push 0 true, ?_, ?_, ?_, ?_⟩
  · decide
  · simp [OpenCTT.PER.Mem, queueReqPER]
  · simp [OpenCTT.PER.Mem, queueReqPER]
  · simp [queueReqPER]

/-- The response PER has two distinct admitted representatives. -/
theorem queueRespPER_two_representatives :
    ∃ x y : QueueResp,
      x ≠ y ∧ OpenCTT.PER.Mem queueRespPER x ∧
        OpenCTT.PER.Mem queueRespPER y ∧ queueRespPER.rel x y := by
  refine ⟨QueueResp.pushed false, QueueResp.pushed true, ?_, ?_, ?_, ?_⟩
  · decide
  · simp [OpenCTT.PER.Mem, queueRespPER]
  · simp [OpenCTT.PER.Mem, queueRespPER]
  · simp [queueRespPER]

/-- The reference machine answers in FIFO order. -/
theorem reference_fifo_example :
    runReference [] (QueueReq.push 1 false) = (QueueResp.pushed false, [1]) ∧
      runReference [1, 2] (QueueReq.pop false) = (QueueResp.popped 1 false, [2]) := by
  decide

/-- The reference machine reports full at the bound and empty on underflow. -/
theorem reference_bound_example :
    runReference [1, 2] (QueueReq.push 3 false) = (QueueResp.full false, [1, 2]) ∧
      runReference [] (QueueReq.pop false) = (QueueResp.empty false, []) := by
  decide

/-- The circular buffer wraps its tail slot and preserves FIFO order. -/
theorem circular_wraparound_example :
    circularWrapState.head = true ∧ circularWrapState.size = 2 ∧
      circularList circularWrapState = [2, 3] := by
  decide

/-- The two-stack queue transfers the back stack on an empty-front pop. -/
theorem twoStack_transfer_example :
    (runTwoStack twoStackTransferState (QueueReq.pop false)).1 =
        QueueResp.popped 1 false ∧
      (runTwoStack twoStackTransferState (QueueReq.pop false)).2 = ([2], []) := by
  decide

/-- The reference machine realises the reference queue behaviour. -/
theorem reference_realises_queueBehaviour :
    Realises referenceMachine [] queueBehaviour := by
  intro h i
  have hr := lastReply_machineOfRun runReference [] h i
  simpa [referenceMachine, queueBehaviour] using hr

/-- The circular buffer realises the reference queue behaviour. -/
theorem circular_realises_queueBehaviour :
    Realises circularMachine circularEmpty queueBehaviour := by
  intro h i
  have hgood : CircularGood (runSteps runReference [] h)
      (runSteps runCircular circularEmpty h) :=
    circularGood_runSteps h [] circularEmpty circularGood_empty
  have hstep := runCircular_step_spec hgood i
  have hresp : (runCircular (runSteps runCircular circularEmpty h) i).1 =
      queueBehaviour h i := by
    simpa [queueBehaviour] using hstep.1
  have hr : RunTo circularMachine circularEmpty h
      (runSteps runCircular circularEmpty h) :=
    runSteps_is_runTo runCircular circularEmpty h
  refine ⟨runSteps runCircular circularEmpty h,
    (runCircular (runSteps runCircular circularEmpty h) i).2, hr, ?_⟩
  show ((queueBehaviour h i),
      (runCircular (runSteps runCircular circularEmpty h) i).2) =
    runCircular (runSteps runCircular circularEmpty h) i
  rw [← hresp]

/-- The two-stack queue realises the reference queue behaviour. -/
theorem twoStack_realises_queueBehaviour :
    Realises twoStackMachine twoStackEmpty queueBehaviour := by
  intro h i
  have hgood : TwoStackGood (runSteps runReference [] h)
      (runSteps runTwoStack twoStackEmpty h) :=
    twoStackGood_runSteps h [] twoStackEmpty rfl
  have hstep := runTwoStack_step_spec hgood i
  have hresp : (runTwoStack (runSteps runTwoStack twoStackEmpty h) i).1 =
      queueBehaviour h i := by
    simpa [queueBehaviour] using hstep.1
  have hr : RunTo twoStackMachine twoStackEmpty h
      (runSteps runTwoStack twoStackEmpty h) :=
    runSteps_is_runTo runTwoStack twoStackEmpty h
  refine ⟨runSteps runTwoStack twoStackEmpty h,
    (runTwoStack (runSteps runTwoStack twoStackEmpty h) i).2, hr, ?_⟩
  show ((queueBehaviour h i),
      (runTwoStack (runSteps runTwoStack twoStackEmpty h) i).2) =
    runTwoStack (runSteps runTwoStack twoStackEmpty h) i
  rw [← hresp]

/-- Reference and circular machines are bisimilar from their initial states. -/
theorem reference_circular_bisim :
    Bisim referenceMachine circularMachine [] circularEmpty := by
  refine bisim_coind referenceMachine circularMachine
    (R := fun s c => CircularGood s c) ?_ ?_
  · intro s c hgood i
    have hstep := runCircular_step_spec hgood i
    refine ⟨(runReference s i).1, (runReference s i).2,
      (runCircular c i).2, ?_, ?_, hstep.2⟩
    · show ((runReference s i).1, (runReference s i).2) = runReference s i
      rfl
    · show ((runReference s i).1, (runCircular c i).2) = runCircular c i
      rw [← hstep.1]
  · exact circularGood_empty

/-- Reference and two-stack machines are bisimilar from their initial states. -/
theorem reference_twoStack_bisim :
    Bisim referenceMachine twoStackMachine [] twoStackEmpty := by
  refine bisim_coind referenceMachine twoStackMachine
    (R := fun s st => TwoStackGood s st) ?_ ?_
  · intro s st hgood i
    have hstep := runTwoStack_step_spec hgood i
    refine ⟨(runReference s i).1, (runReference s i).2,
      (runTwoStack st i).2, ?_, ?_, hstep.2⟩
    · show ((runReference s i).1, (runReference s i).2) = runReference s i
      rfl
    · show ((runReference s i).1, (runTwoStack st i).2) = runTwoStack st i
      rw [← hstep.1]
  · rfl

/-- Circular and two-stack machines are bisimilar from their initial states. -/
theorem circular_twoStack_bisim :
    Bisim circularMachine twoStackMachine circularEmpty twoStackEmpty :=
  bisim_of_common_realises (M₁ := circularMachine) (M₂ := twoStackMachine)
    (s := circularEmpty) (t := twoStackEmpty) (σ := queueBehaviour)
    circular_realises_queueBehaviour twoStack_realises_queueBehaviour

/-- The reference machine is PER self-bisimilar under the queue request and
response PERs. -/
theorem reference_perBisim_self :
    PERBisim referenceMachine referenceMachine queueReqPER queueRespPER [] [] := by
  refine perBisim_coind referenceMachine referenceMachine queueReqPER queueRespPER
    (R := fun s t => s = t ∧ s.length ≤ 2) ?_ ?_
  · intro s t hst i₁ i₂ hrel
    rcases hst with ⟨rfl, hlen⟩
    cases i₁ with
    | push n₁ tag₁ =>
        cases i₂ with
        | push n₂ tag₂ =>
            have hn : n₁ = n₂ := by simpa [queueReqPER] using hrel
            by_cases hlt : s.length < 2
            · have hrun₁ : runReference s (QueueReq.push n₁ tag₁) =
                  (QueueResp.pushed tag₁, List.append s [n₁]) :=
                runReference_push_pos s n₁ tag₁
                  (by simpa [queueBound] using hlt)
              have hrun₂ : runReference s (QueueReq.push n₂ tag₂) =
                  (QueueResp.pushed tag₂, List.append s [n₂]) :=
                runReference_push_pos s n₂ tag₂
                  (by simpa [queueBound] using hlt)
              refine ⟨QueueResp.pushed tag₁, QueueResp.pushed tag₂, ?_,
                List.append s [n₁], List.append s [n₂], ?_, ?_, ?_⟩
              · simp [queueRespPER]
              · exact hrun₁.symm
              · exact hrun₂.symm
              · constructor
                · rw [hn]
                · exact length_append_singleton_le s n₁ hlt
            · have hrun₁ : runReference s (QueueReq.push n₁ tag₁) =
                  (QueueResp.full tag₁, (s : List Nat)) :=
                runReference_push_neg s n₁ tag₁
                  (by simpa [queueBound] using hlt)
              have hrun₂ : runReference s (QueueReq.push n₂ tag₂) =
                  (QueueResp.full tag₂, (s : List Nat)) :=
                runReference_push_neg s n₂ tag₂
                  (by simpa [queueBound] using hlt)
              refine ⟨QueueResp.full tag₁, QueueResp.full tag₂, ?_,
                (s : List Nat), (s : List Nat), ?_, ?_, ?_⟩
              · simp [queueRespPER]
              · exact hrun₁.symm
              · exact hrun₂.symm
              · exact ⟨rfl, hlen⟩
        | pop tag₂ =>
            simp [queueReqPER] at hrel
    | pop tag₁ =>
        cases i₂ with
        | push n₂ tag₂ =>
            simp [queueReqPER] at hrel
        | pop tag₂ =>
            cases s with
            | nil =>
                have hrun₁ : runReference [] (QueueReq.pop tag₁) =
                    (QueueResp.empty tag₁, []) := by simp [runReference]
                have hrun₂ : runReference [] (QueueReq.pop tag₂) =
                    (QueueResp.empty tag₂, []) := by simp [runReference]
                refine ⟨QueueResp.empty tag₁, QueueResp.empty tag₂, ?_,
                  [], [], ?_, ?_, ?_⟩
                · simp [queueRespPER]
                · exact hrun₁.symm
                · exact hrun₂.symm
                · exact ⟨rfl, by decide⟩
            | cons x xs =>
                have hrun₁ : runReference (x :: xs) (QueueReq.pop tag₁) =
                    (QueueResp.popped x tag₁, xs) := by simp [runReference]
                have hrun₂ : runReference (x :: xs) (QueueReq.pop tag₂) =
                    (QueueResp.popped x tag₂, xs) := by simp [runReference]
                refine ⟨QueueResp.popped x tag₁, QueueResp.popped x tag₂, ?_,
                  xs, xs, ?_, ?_, ?_⟩
                · simp [queueRespPER]
                · exact hrun₁.symm
                · exact hrun₂.symm
                · constructor
                  · rfl
                  · simp only [List.length_cons] at hlen
                    omega
  · exact ⟨rfl, by decide⟩

/-- Reference and circular machines are PER-bisimilar under the queue request
and response PERs. -/
theorem reference_circular_perBisim :
    PERBisim referenceMachine circularMachine queueReqPER queueRespPER [] circularEmpty := by
  refine perBisim_coind referenceMachine circularMachine queueReqPER queueRespPER
    (R := fun s c => CircularGood s c) ?_ ?_
  · intro s c hgood i₁ i₂ hrel
    cases i₁ with
    | push n₁ tag₁ =>
        cases i₂ with
        | push n₂ tag₂ =>
            have hn : n₁ = n₂ := by simpa [queueReqPER] using hrel
            have hcirc := runCircular_step_spec hgood (QueueReq.push n₂ tag₂)
            have hresp₂ : queueRespPER.rel
                (runReference s (QueueReq.push n₁ tag₁)).1
                (runReference s (QueueReq.push n₂ tag₂)).1 := by
              by_cases hlt : s.length < 2
              · have hrun₁ := runReference_push_pos s n₁ tag₁
                    (by simpa [queueBound] using hlt)
                have hrun₂ := runReference_push_pos s n₂ tag₂
                    (by simpa [queueBound] using hlt)
                simp [hrun₁, hrun₂, queueRespPER]
              · have hrun₁ := runReference_push_neg s n₁ tag₁
                    (by simpa [queueBound] using hlt)
                have hrun₂ := runReference_push_neg s n₂ tag₂
                    (by simpa [queueBound] using hlt)
                simp [hrun₁, hrun₂, queueRespPER]
            have hsnext : (runReference s (QueueReq.push n₁ tag₁)).2 =
                (runReference s (QueueReq.push n₂ tag₂)).2 := by
              by_cases hlt : s.length < 2
              · have hrun₁ := runReference_push_pos s n₁ tag₁
                    (by simpa [queueBound] using hlt)
                have hrun₂ := runReference_push_pos s n₂ tag₂
                    (by simpa [queueBound] using hlt)
                rw [hrun₁, hrun₂] <;> simp [hn]
              · have hrun₁ := runReference_push_neg s n₁ tag₁
                    (by simpa [queueBound] using hlt)
                have hrun₂ := runReference_push_neg s n₂ tag₂
                    (by simpa [queueBound] using hlt)
                rw [hrun₁, hrun₂] <;> rfl
            refine ⟨(runReference s (QueueReq.push n₁ tag₁)).1,
              (runCircular c (QueueReq.push n₂ tag₂)).1, ?_,
              (runReference s (QueueReq.push n₁ tag₁)).2,
              (runCircular c (QueueReq.push n₂ tag₂)).2, ?_, ?_, ?_⟩
            · simpa [hcirc.1] using hresp₂
            · show ((runReference s (QueueReq.push n₁ tag₁)).1,
                (runReference s (QueueReq.push n₁ tag₁)).2) =
                runReference s (QueueReq.push n₁ tag₁)
              rfl
            · show ((runCircular c (QueueReq.push n₂ tag₂)).1,
                (runCircular c (QueueReq.push n₂ tag₂)).2) =
                runCircular c (QueueReq.push n₂ tag₂)
              rfl
            · rw [hsnext]
              exact hcirc.2
        | pop tag₂ =>
            simp [queueReqPER] at hrel
    | pop tag₁ =>
        cases i₂ with
        | push n₂ tag₂ =>
            simp [queueReqPER] at hrel
        | pop tag₂ =>
            have hcirc := runCircular_step_spec hgood (QueueReq.pop tag₂)
            have hresp₂ : queueRespPER.rel
                (runReference s (QueueReq.pop tag₁)).1
                (runReference s (QueueReq.pop tag₂)).1 := by
              cases s with
              | nil => simp [runReference, queueRespPER]
              | cons x xs => simp [runReference, queueRespPER]
            have hsnext : (runReference s (QueueReq.pop tag₁)).2 =
                (runReference s (QueueReq.pop tag₂)).2 := by
              cases s <;> simp [runReference]
            refine ⟨(runReference s (QueueReq.pop tag₁)).1,
              (runCircular c (QueueReq.pop tag₂)).1, ?_,
              (runReference s (QueueReq.pop tag₁)).2,
              (runCircular c (QueueReq.pop tag₂)).2, ?_, ?_, ?_⟩
            · simpa [hcirc.1] using hresp₂
            · show ((runReference s (QueueReq.pop tag₁)).1,
                (runReference s (QueueReq.pop tag₁)).2) =
                runReference s (QueueReq.pop tag₁)
              rfl
            · show ((runCircular c (QueueReq.pop tag₂)).1,
                (runCircular c (QueueReq.pop tag₂)).2) =
                runCircular c (QueueReq.pop tag₂)
              rfl
            · rw [hsnext]
              exact hcirc.2
  · exact circularGood_empty

/-- Reference and two-stack machines are PER-bisimilar under the queue request
and response PERs. -/
theorem reference_twoStack_perBisim :
    PERBisim referenceMachine twoStackMachine queueReqPER queueRespPER [] twoStackEmpty := by
  refine perBisim_coind referenceMachine twoStackMachine queueReqPER queueRespPER
    (R := fun s st => TwoStackGood s st) ?_ ?_
  · intro s st hgood i₁ i₂ hrel
    cases i₁ with
    | push n₁ tag₁ =>
        cases i₂ with
        | push n₂ tag₂ =>
            have hn : n₁ = n₂ := by simpa [queueReqPER] using hrel
            have hstep := runTwoStack_step_spec hgood (QueueReq.push n₂ tag₂)
            have hresp₂ : queueRespPER.rel
                (runReference s (QueueReq.push n₁ tag₁)).1
                (runReference s (QueueReq.push n₂ tag₂)).1 := by
              by_cases hlt : s.length < 2
              · have hrun₁ := runReference_push_pos s n₁ tag₁
                    (by simpa [queueBound] using hlt)
                have hrun₂ := runReference_push_pos s n₂ tag₂
                    (by simpa [queueBound] using hlt)
                simp [hrun₁, hrun₂, queueRespPER]
              · have hrun₁ := runReference_push_neg s n₁ tag₁
                    (by simpa [queueBound] using hlt)
                have hrun₂ := runReference_push_neg s n₂ tag₂
                    (by simpa [queueBound] using hlt)
                simp [hrun₁, hrun₂, queueRespPER]
            have hsnext : (runReference s (QueueReq.push n₁ tag₁)).2 =
                (runReference s (QueueReq.push n₂ tag₂)).2 := by
              by_cases hlt : s.length < 2
              · have hrun₁ := runReference_push_pos s n₁ tag₁
                    (by simpa [queueBound] using hlt)
                have hrun₂ := runReference_push_pos s n₂ tag₂
                    (by simpa [queueBound] using hlt)
                rw [hrun₁, hrun₂] <;> simp [hn]
              · have hrun₁ := runReference_push_neg s n₁ tag₁
                    (by simpa [queueBound] using hlt)
                have hrun₂ := runReference_push_neg s n₂ tag₂
                    (by simpa [queueBound] using hlt)
                rw [hrun₁, hrun₂] <;> rfl
            refine ⟨(runReference s (QueueReq.push n₁ tag₁)).1,
              (runTwoStack st (QueueReq.push n₂ tag₂)).1, ?_,
              (runReference s (QueueReq.push n₁ tag₁)).2,
              (runTwoStack st (QueueReq.push n₂ tag₂)).2, ?_, ?_, ?_⟩
            · simpa [hstep.1] using hresp₂
            · show ((runReference s (QueueReq.push n₁ tag₁)).1,
                (runReference s (QueueReq.push n₁ tag₁)).2) =
                runReference s (QueueReq.push n₁ tag₁)
              rfl
            · show ((runTwoStack st (QueueReq.push n₂ tag₂)).1,
                (runTwoStack st (QueueReq.push n₂ tag₂)).2) =
                runTwoStack st (QueueReq.push n₂ tag₂)
              rfl
            · rw [hsnext]
              exact hstep.2
        | pop tag₂ =>
            simp [queueReqPER] at hrel
    | pop tag₁ =>
        cases i₂ with
        | push n₂ tag₂ =>
            simp [queueReqPER] at hrel
        | pop tag₂ =>
            have hstep := runTwoStack_step_spec hgood (QueueReq.pop tag₂)
            have hresp₂ : queueRespPER.rel
                (runReference s (QueueReq.pop tag₁)).1
                (runReference s (QueueReq.pop tag₂)).1 := by
              cases s with
              | nil => simp [runReference, queueRespPER]
              | cons x xs => simp [runReference, queueRespPER]
            have hsnext : (runReference s (QueueReq.pop tag₁)).2 =
                (runReference s (QueueReq.pop tag₂)).2 := by
              cases s <;> simp [runReference]
            refine ⟨(runReference s (QueueReq.pop tag₁)).1,
              (runTwoStack st (QueueReq.pop tag₂)).1, ?_,
              (runReference s (QueueReq.pop tag₁)).2,
              (runTwoStack st (QueueReq.pop tag₂)).2, ?_, ?_, ?_⟩
            · simpa [hstep.1] using hresp₂
            · show ((runReference s (QueueReq.pop tag₁)).1,
                (runReference s (QueueReq.pop tag₁)).2) =
                runReference s (QueueReq.pop tag₁)
              rfl
            · show ((runTwoStack st (QueueReq.pop tag₂)).1,
                (runTwoStack st (QueueReq.pop tag₂)).2) =
                runTwoStack st (QueueReq.pop tag₂)
              rfl
            · rw [hsnext]
              exact hstep.2
  · rfl

/-- Circular and two-stack machines are PER-bisimilar under the queue request
and response PERs. -/
theorem circular_twoStack_perBisim :
    PERBisim circularMachine twoStackMachine queueReqPER queueRespPER
      circularEmpty twoStackEmpty := by
  refine perBisim_trans (M₁ := circularMachine) (M₂ := referenceMachine)
    (M₃ := twoStackMachine) queueReqPER queueRespPER ?_
    reference_twoStack_perBisim
  exact perBisim_symm referenceMachine circularMachine queueReqPER queueRespPER
    reference_circular_perBisim

/-- Replacement of the reference by the circular buffer through their common
realised behaviour. -/
theorem same_reference_circular :
    OpenCTT.Same (machineModel referenceMachine) (machineModel circularMachine)
      [] circularEmpty :=
  ⟨queueBehaviour, reference_realises_queueBehaviour,
    circular_realises_queueBehaviour⟩

/-- Two queue machines realising one common behaviour are `Same` in the machine
model without a pairwise simulation. -/
theorem replacement_via_common_behaviour
    {M₁ M₂ : Machine QueueReq QueueResp} {s₁ : M₁.State} {s₂ : M₂.State}
    {σ : Behaviour QueueReq QueueResp}
    (h₁ : Realises M₁ s₁ σ) (h₂ : Realises M₂ s₂ σ) :
    OpenCTT.Same (machineModel M₁) (machineModel M₂) s₁ s₂ :=
  ⟨σ, h₁, h₂⟩

/-- After the reference and the circular buffer, the two-stack third
representation replaces both earlier implementations through the common
realised behaviour. -/
theorem third_representation_replacement :
    OpenCTT.Same (machineModel referenceMachine) (machineModel twoStackMachine)
        [] twoStackEmpty ∧
      OpenCTT.Same (machineModel circularMachine) (machineModel twoStackMachine)
        circularEmpty twoStackEmpty := by
  constructor
  · exact replacement_via_common_behaviour
      (M₁ := referenceMachine) (M₂ := twoStackMachine)
      (s₁ := []) (s₂ := twoStackEmpty) (σ := queueBehaviour)
      reference_realises_queueBehaviour twoStack_realises_queueBehaviour
  · exact replacement_via_common_behaviour
      (M₁ := circularMachine) (M₂ := twoStackMachine)
      (s₁ := circularEmpty) (s₂ := twoStackEmpty) (σ := queueBehaviour)
      circular_realises_queueBehaviour twoStack_realises_queueBehaviour

end Queue
end OpenCTT
