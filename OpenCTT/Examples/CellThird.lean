import OpenCTT.Examples.CellServer
import OpenCTT.Examples.CellClient
import OpenCTT.Resources.Third
import OpenCTT.Resources.Client
import OpenCTT.Resources.Server
import OpenCTT.Resources.Cell
import OpenCTT.Interactive.Machine
import OpenCTT.Interactive.Behaviour
import OpenCTT.Interactive.Model
import OpenCTT.Core.Realisation

namespace OpenCTT
namespace Resources
namespace CellThird

open OpenCTT
open OpenCTT.Interactive
open OpenCTT.Resources
open OpenCTT.Resources.CellServer
open OpenCTT.Resources.CellClient

abbrev CellThirdState := Nat × QueueRep Int

def cellThirdPublic (s : CellThirdState) : Nat :=
  s.1

def cellThirdPrivate (s : CellThirdState) : QueueRep Int :=
  s.2

def cellThirdTransfer (a : Nat) (s : CellThirdState) (i : CellOp) (c : Heap) (o : Int)
    (c' : Heap) (s' : CellThirdState) : Prop :=
  ∃ z : Int, c = singleton a z ∧
    o = (cellReply z i).1 ∧
    c' = singleton a (cellReply z i).2 ∧
    s' = (s.1 + 1, QueueRep.push s.2 (cellReply z i).2)

theorem cellThirdTransfer_deterministic (a : Nat) :
    ∀ {s : CellThirdState} {i : CellOp} {c : Heap} {o₁ : Int}
      {c₁' : Heap} {s₁ : CellThirdState} {o₂ : Int}
      {c₂' : Heap} {s₂ : CellThirdState},
      cellThirdTransfer a s i c o₁ c₁' s₁ →
        cellThirdTransfer a s i c o₂ c₂' s₂ →
          o₁ = o₂ ∧ c₁' = c₂' ∧ s₁ = s₂ := by
  intro s i c o₁ c₁' s₁ o₂ c₂' s₂ h₁ h₂
  rcases h₁ with ⟨z₁, hc₁, ho₁, hc₁', hs₁⟩
  rcases h₂ with ⟨z₂, hc₂, ho₂, hc₂', hs₂⟩
  have hz : z₁ = z₂ := by
    have h : singleton a z₁ = singleton a z₂ := hc₁.symm.trans hc₂
    have ha : some z₁ = some z₂ := by
      have h' := congrArg (fun f : Heap => f a) h
      unfold CellServer.singleton at h'
      simpa using h'
    exact congrArg (fun o : Option Int => o.getD 0) ha
  subst hz
  exact ⟨ho₁.trans ho₂.symm, hc₁'.trans hc₂'.symm, hs₁.trans hs₂.symm⟩

def cellThirdServer (a : Nat) : Server CellOp Int Nat (QueueRep Int) :=
  { State := CellThirdState
    Resource := Heap
    transfer := cellThirdTransfer a
    deterministic := cellThirdTransfer_deterministic a
    Compatible := heapCompatible
    FramePreserved := framePreserved
    Owned := cellOwned a
    Handover := cellHandover a
    publicState := cellThirdPublic
    privateRep := cellThirdPrivate }

def cellThirdInv (s : CellThirdState) : Prop :=
  (QueueRep.toList s.2).length = s.1

def cellThirdStart : BoundaryState (cellThirdServer 0) :=
  boundaryStateOf (cellThirdServer 0) ((0 : Nat), QueueRep.empty Int)
    (singleton 0 5) (singleton 1 7)
    ⟨5, rfl⟩ (cellSingletonCompatible 5)

def cellThirdAfterAdd2 : BoundaryState (cellThirdServer 0) :=
  boundaryStateOf (cellThirdServer 0)
    ((1 : Nat), QueueRep.push (QueueRep.empty Int) (7 : Int))
    (singleton 0 7) (singleton 1 7)
    ⟨7, rfl⟩ (cellSingletonCompatible 7)

def cellThirdAfterSecond : BoundaryState (cellThirdServer 0) :=
  boundaryStateOf (cellThirdServer 0)
    ((2 : Nat),
      QueueRep.push (QueueRep.push (QueueRep.empty Int) (7 : Int)) (14 : Int))
    (singleton 0 14) (singleton 1 7)
    ⟨14, rfl⟩ (cellSingletonCompatible 14)

def cellThirdClient : TwoStepClient (cellThirdServer 0) Int where
  first := cellClient.first
  read := cellClientRead
  second := cellClient.second

def cellExecValue (z : Int) : List CellOp → Int
  | [] => z
  | i :: rest => cellExecValue (cellReply z i).2 rest

def cellBehaviourFrom (z : Int) : Behaviour CellOp Int :=
  fun h i => (cellReply (cellExecValue z h) i).1

theorem cellThirdStart_witness :
    cellThirdInv cellThirdStart.state ∧
      OpenCTT.PER.Mem (cellResourcePER 0) cellThirdStart.owned ∧
      cellThirdStart.«public» = 0 ∧
      cellThirdStart.privateRep = QueueRep.empty Int ∧
      Boundary (cellThirdServer 0) cellThirdStart.state cellThirdStart.«public»
        cellThirdStart.privateRep cellThirdStart.owned cellThirdStart.frame := by
  refine ⟨?_, ⟨⟨5, rfl⟩, ⟨5, rfl⟩⟩, rfl, rfl, cellThirdStart.valid⟩
  simp [cellThirdInv, cellThirdStart, boundaryStateOf, QueueRep.toList_empty]

theorem cellThirdBoundary_example :
    BoundaryStep (cellThirdServer 0) cellThirdStart cellThirdAfterAdd2
        (CellOp.add (2 : Int)) 7 ∧
      cellThirdAfterAdd2.frame = cellThirdStart.frame ∧
      cellThirdAfterAdd2.owned = singleton 0 7 ∧
      cellThirdAfterAdd2.«public» = 1 ∧
      QueueRep.toList cellThirdAfterAdd2.privateRep = [7] := by
  refine ⟨⟨?_, rfl⟩, rfl, rfl, rfl, ?_⟩
  · exact ⟨5, rfl, rfl, rfl, rfl⟩
  · unfold cellThirdAfterAdd2 boundaryStateOf cellThirdServer cellThirdPrivate
    rw [QueueRep.toList_push (QueueRep.empty Int) 7, QueueRep.toList_empty]
    rfl

theorem cellThird_client_twoStep :
    BoundaryRun (cellThirdServer 0) cellThirdStart
        [CellOp.add 2, CellOp.add 7] cellThirdAfterSecond ∧
      QueueRep.toList cellThirdAfterSecond.privateRep = [7, 14] ∧
      cellThirdAfterSecond.«public» = 2 ∧
      cellThirdAfterSecond.frame = cellThirdStart.frame := by
  have hstep₁ : BoundaryStep (cellThirdServer 0) cellThirdStart cellThirdAfterAdd2
      (CellOp.add 2) 7 :=
    cellThirdBoundary_example.1
  have hstep₂ : BoundaryStep (cellThirdServer 0) cellThirdAfterAdd2
      cellThirdAfterSecond (CellOp.add 7) 14 := by
    refine ⟨⟨7, rfl, rfl, rfl, rfl⟩, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact BoundaryRun.cons hstep₁
      (BoundaryRun.cons hstep₂ (BoundaryRun.nil cellThirdAfterSecond))
  · unfold cellThirdAfterSecond boundaryStateOf cellThirdServer cellThirdPrivate
    rw [QueueRep.toList_push (QueueRep.push (QueueRep.empty Int) 7) 14,
      QueueRep.toList_push (QueueRep.empty Int) 7, QueueRep.toList_empty]
    rfl
  · rfl
  · rfl

theorem cellThirdOneRequestRule (a : Nat) :
    OneRequestRule (cellThirdServer a) cellThirdInv (cellResourcePER a) (cellOutPER a) := by
  refine
    { safe_progress := ?_
      successor_closed := ?_
      frame_compatible := ?_
      frame_preserved := ?_
      ownership_return := ?_ }
  · intro s i c hinv hadmit
    obtain ⟨⟨z, hc⟩, _⟩ := hadmit
    subst hc
    let r := cellReply z i
    refine ⟨r.1, singleton a r.2, (s.1 + 1, QueueRep.push s.2 r.2), ?_, ?_⟩
    · exact ⟨z, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, ⟨r.2, rfl⟩, ⟨r.2, rfl⟩⟩
  · intro s i c o c' s' hinv hadmit ht
    rcases ht with ⟨z, hc, ho, hc', hs'⟩
    subst hc
    subst hc'
    subst hs'
    constructor
    · simp only [cellThirdInv] at hinv ⊢
      rw [QueueRep.toList_push_length, hinv]
    · exact ⟨⟨(cellReply z i).2, rfl⟩, ⟨(cellReply z i).2, rfl⟩⟩
  · intro s i c o c' s' ht f hcompat
    rcases ht with ⟨z, hc, ho, hc', hs'⟩
    subst hc
    subst hc'
    intro x
    by_cases hx : x = a
    · rw [hx]
      right
      rcases hcompat a with h | h
      · have hz : singleton a z a = some z := by
          unfold CellServer.singleton
          simp
        rw [hz] at h
        cases h
      · exact h
    · left
      unfold CellServer.singleton
      simp [hx]
  · intro s i c o c' s' ht f hcompat
    rcases ht with ⟨z, hc, ho, hc', hs'⟩
    subst hc
    subst hc'
    intro x hfx
    have hxa : x ≠ a := by
      intro hx
      rw [hx] at hfx
      rcases hcompat a with h | h
      · have hz : singleton a z a = some z := by
          unfold CellServer.singleton
          simp
        rw [hz] at h
        cases h
      · exact hfx h
    unfold CellServer.heapJoin CellServer.singleton
    simp [hxa]
  · intro s i c o c' s' hinv hadmit ht
    rcases ht with ⟨z, hc, ho, hc', hs'⟩
    subst hc
    subst hc'
    exact ⟨⟨(cellReply z i).2, rfl⟩, z, (cellReply z i).2, rfl, rfl⟩

theorem cellServer_lastReply_from (h : List CellOp) :
    ∀ (z : Int) (s : CellState) (i : CellOp),
      LastReply ((cellServer 0).toMachine) (s, singleton 0 z) h i
        (cellBehaviourFrom z h i) := by
  induction h with
  | nil =>
      intro z s i
      exact ⟨(s, singleton 0 z),
        ((s.1 + 1, s.2 ++ [(cellReply z i).2]), singleton 0 (cellReply z i).2),
        RunTo.nil _, ⟨z, rfl, rfl, rfl, rfl⟩⟩
  | cons a rest ih =>
      intro z s i
      let r := cellReply z a
      let s₁ : CellState := (s.1 + 1, s.2 ++ [r.2])
      have hstep : ((cellServer 0).toMachine).step (s, singleton 0 z) a r.1
          (s₁, singleton 0 r.2) := ⟨z, rfl, rfl, rfl, rfl⟩
      obtain ⟨s_h, s', hr, hlast⟩ := ih r.2 s₁ i
      exact ⟨s_h, s', RunTo.cons hstep hr, hlast⟩

theorem cellThird_lastReply_from (h : List CellOp) :
    ∀ (z : Int) (s : CellThirdState) (i : CellOp),
      LastReply ((cellThirdServer 0).toMachine) (s, singleton 0 z) h i
        (cellBehaviourFrom z h i) := by
  induction h with
  | nil =>
      intro z s i
      exact ⟨(s, singleton 0 z),
        ((s.1 + 1, QueueRep.push s.2 (cellReply z i).2),
          singleton 0 (cellReply z i).2),
        RunTo.nil _, ⟨z, rfl, rfl, rfl, rfl⟩⟩
  | cons a rest ih =>
      intro z s i
      let r := cellReply z a
      let s₁ : CellThirdState := (s.1 + 1, QueueRep.push s.2 r.2)
      have hstep : ((cellThirdServer 0).toMachine).step (s, singleton 0 z) a r.1
          (s₁, singleton 0 r.2) := ⟨z, rfl, rfl, rfl, rfl⟩
      obtain ⟨s_h, s', hr, hlast⟩ := ih r.2 s₁ i
      exact ⟨s_h, s', RunTo.cons hstep hr, hlast⟩

theorem cellServer_realises_cellBehaviour :
    Realises ((cellServer 0).toMachine) (cellStart.state, cellStart.owned)
      (cellBehaviourFrom 5) := by
  intro h i
  exact cellServer_lastReply_from h 5 cellStart.state i

theorem cellThird_realises_cellBehaviour :
    Realises ((cellThirdServer 0).toMachine)
      (cellThirdStart.state, cellThirdStart.owned) (cellBehaviourFrom 5) := by
  intro h i
  exact cellThird_lastReply_from h 5 cellThirdStart.state i

theorem cellThird_replacement :
    OpenCTT.Same (machineModel ((cellServer 0).toMachine))
      (machineModel ((cellThirdServer 0).toMachine))
      (cellStart.state, cellStart.owned)
      (cellThirdStart.state, cellThirdStart.owned) := by
  exact third_replacement (cellServer 0) (cellThirdServer 0)
    cellServer_realises_cellBehaviour cellThird_realises_cellBehaviour

theorem cellThird_spec :
    ClientSpec (cellThirdServer 0) cellThirdInv (cellResourcePER 0) (cellOutPER 0)
      cellThirdClient := by
  exact client_spec (cellThirdOneRequestRule 0) cellThirdClient

theorem cellThird_client_realises :
    ∃ σ : Behaviour CellOp Int,
      Realises ((cellThirdServer 0).toMachine)
        (cellThirdStart.state, cellThirdStart.owned) σ := by
  have hwit := cellThirdStart_witness
  exact client_realises (cellThirdOneRequestRule 0) cellThirdStart hwit.1 hwit.2.1

end CellThird
end Resources
end OpenCTT
