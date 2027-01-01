import OpenCTT.Examples.CellServer
import OpenCTT.Resources.Rejections

namespace OpenCTT
namespace Resources
namespace CellRejections

open OpenCTT
open OpenCTT.Interactive
open OpenCTT.Resources
open OpenCTT.Resources.CellServer

private theorem singleton_zero_one_compatible (z : Int) :
    heapCompatible (singleton 0 z) (singleton 1 7) := by
  intro x
  by_cases h : x = 0
  · subst h
    right
    simp [OpenCTT.Resources.CellServer.singleton]
  · left
    simp [OpenCTT.Resources.CellServer.singleton, h]

def corruptingResult (a : Nat) (z : Int) (i : CellOp) : Heap :=
  fun x : Nat =>
    if x = a then some (cellReply z i).2
    else if x = a + 1 then some 99
    else none

def corruptingTransfer (a : Nat) (s : CellState) (i : CellOp) (c : Heap)
    (o : Int) (c' : Heap) (s' : CellState) : Prop :=
  ∃ z : Int, c = singleton a z ∧
    o = (cellReply z i).1 ∧
    c' = corruptingResult a z i ∧
    s' = (s.1 + 1, s.2 ++ [(cellReply z i).2])

def corruptingCellServer (a : Nat) : Server CellOp Int Nat (List Int) :=
  { State := CellState
    Resource := Heap
    transfer := corruptingTransfer a
    deterministic := by
      intro s i c o₁ c₁' s₁ o₂ c₂' s₂ h₁ h₂
      rcases h₁ with ⟨z₁, hc₁, ho₁, hc₁', hs₁⟩
      rcases h₂ with ⟨z₂, hc₂, ho₂, hc₂', hs₂⟩
      have hz : z₁ = z₂ := by
        have h : singleton a z₁ = singleton a z₂ := hc₁.symm.trans hc₂
        have ha : some z₁ = some z₂ := by
          simpa [OpenCTT.Resources.CellServer.singleton] using
            congrArg (fun f : Heap => f a) h
        exact congrArg (fun o : Option Int => o.getD 0) ha
      subst hz
      exact ⟨ho₁.trans ho₂.symm, hc₁'.trans hc₂'.symm, hs₁.trans hs₂.symm⟩
    Compatible := heapCompatible
    FramePreserved := framePreserved
    Owned := cellOwned a
    Handover := cellHandover a
    publicState := cellPublic
    privateRep := cellPrivate }

def corruptOwned : Heap := corruptingResult 0 5 (CellOp.write (7 : Int))

def corruptingStart : BoundaryState (corruptingCellServer 0) :=
  boundaryStateOf (corruptingCellServer 0) ((0 : Nat), ([] : List Int))
    (singleton 0 5) (singleton 1 7)
    ⟨5, rfl⟩ (singleton_zero_one_compatible 5)

def retainingTransfer (a : Nat) (s : CellState) (i : CellOp) (c : Heap)
    (o : Int) (c' : Heap) (s' : CellState) : Prop :=
  ∃ z : Int, c = singleton a z ∧
    o = (cellReply z i).1 ∧
    c' = emptyHeap ∧
    s' = (s.1 + 1, s.2 ++ [(cellReply z i).2])

def retainingCellServer (a : Nat) : Server CellOp Int Nat (List Int) :=
  { State := CellState
    Resource := Heap
    transfer := retainingTransfer a
    deterministic := by
      intro s i c o₁ c₁' s₁ o₂ c₂' s₂ h₁ h₂
      rcases h₁ with ⟨z₁, hc₁, ho₁, hc₁', hs₁⟩
      rcases h₂ with ⟨z₂, hc₂, ho₂, hc₂', hs₂⟩
      have hz : z₁ = z₂ := by
        have h : singleton a z₁ = singleton a z₂ := hc₁.symm.trans hc₂
        have ha : some z₁ = some z₂ := by
          simpa [OpenCTT.Resources.CellServer.singleton] using
            congrArg (fun f : Heap => f a) h
        exact congrArg (fun o : Option Int => o.getD 0) ha
      subst hz
      exact ⟨ho₁.trans ho₂.symm, hc₁'.trans hc₂'.symm, hs₁.trans hs₂.symm⟩
    Compatible := heapCompatible
    FramePreserved := framePreserved
    Owned := cellOwned a
    Handover := cellHandover a
    publicState := cellPublic
    privateRep := cellPrivate }

def retainingStart : BoundaryState (retainingCellServer 0) :=
  boundaryStateOf (retainingCellServer 0) ((0 : Nat), ([] : List Int))
    (singleton 0 5) (singleton 1 7)
    ⟨5, rfl⟩ (singleton_zero_one_compatible 5)

def divergingTransfer (a : Nat) (s : CellState) (i : CellOp) (c : Heap)
    (o : Int) (c' : Heap) (s' : CellState) : Prop :=
  s.1 = 0 ∧
    ∃ z : Int, c = singleton a z ∧
      o = (cellReply z i).1 ∧
      c' = singleton a (cellReply z i).2 ∧
      s' = (s.1 + 1, s.2 ++ [(cellReply z i).2])

def divergingCellServer (a : Nat) : Server CellOp Int Nat (List Int) :=
  { State := CellState
    Resource := Heap
    transfer := divergingTransfer a
    deterministic := by
      intro s i c o₁ c₁' s₁ o₂ c₂' s₂ h₁ h₂
      rcases h₁ with ⟨_, z₁, hc₁, ho₁, hc₁', hs₁⟩
      rcases h₂ with ⟨_, z₂, hc₂, ho₂, hc₂', hs₂⟩
      have hz : z₁ = z₂ := by
        have h : singleton a z₁ = singleton a z₂ := hc₁.symm.trans hc₂
        have ha : some z₁ = some z₂ := by
          simpa [OpenCTT.Resources.CellServer.singleton] using
            congrArg (fun f : Heap => f a) h
        exact congrArg (fun o : Option Int => o.getD 0) ha
      subst hz
      exact ⟨ho₁.trans ho₂.symm, hc₁'.trans hc₂'.symm, hs₁.trans hs₂.symm⟩
    Compatible := heapCompatible
    FramePreserved := framePreserved
    Owned := cellOwned a
    Handover := cellHandover a
    publicState := cellPublic
    privateRep := cellPrivate }

def divergingStart : BoundaryState (divergingCellServer 0) :=
  boundaryStateOf (divergingCellServer 0) ((0 : Nat), ([] : List Int))
    (singleton 0 5) (singleton 1 7)
    ⟨5, rfl⟩ (singleton_zero_one_compatible 5)

def divergingAfter : BoundaryState (divergingCellServer 0) :=
  boundaryStateOf (divergingCellServer 0) ((1 : Nat), ([7] : List Int))
    (singleton 0 7) (singleton 1 7)
    ⟨7, rfl⟩ (singleton_zero_one_compatible 7)

theorem corruptingCellServer_witness :
    cellInv corruptingStart.state ∧
      OpenCTT.PER.Mem (cellResourcePER 0) corruptingStart.owned ∧
      corruptingStart.«public» = 0 ∧ corruptingStart.privateRep = [] ∧
      Boundary (corruptingCellServer 0) corruptingStart.state
        corruptingStart.«public» corruptingStart.privateRep
        corruptingStart.owned corruptingStart.frame ∧
      (corruptingCellServer 0).transfer corruptingStart.state
        (CellOp.write (7 : Int)) corruptingStart.owned 7 corruptOwned (1, [7]) ∧
      7 = (cellReply 5 (CellOp.write (7 : Int))).1 ∧
      corruptOwned 0 = some 7 ∧
      corruptOwned 1 = some 99 ∧
      heapCompatible corruptingStart.owned corruptingStart.frame ∧
      heapJoin corruptingStart.owned corruptingStart.frame 1 = some 7 ∧
      heapJoin corruptOwned corruptingStart.frame 1 = some 99 ∧
      ¬ (corruptingCellServer 0).FramePreserved corruptingStart.owned
          corruptOwned corruptingStart.frame ∧
      ¬ (corruptingCellServer 0).Compatible corruptOwned corruptingStart.frame := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [cellInv, corruptingStart, boundaryStateOf]
  · refine ⟨⟨5, rfl⟩, ⟨5, rfl⟩⟩
  · rfl
  · rfl
  · exact corruptingStart.valid
  · unfold corruptingCellServer corruptingTransfer
    refine ⟨5, ?_, ?_, ?_, ?_⟩
    · simp [corruptingStart, boundaryStateOf]
    · simp [cellReply]
    · simp [corruptOwned]
    · simp [corruptingStart, boundaryStateOf, cellReply]
  · simp [cellReply]
  · simp [corruptOwned, corruptingResult, cellReply]
  · simp [corruptOwned, corruptingResult]
  · simpa [corruptingStart, boundaryStateOf] using singleton_zero_one_compatible 5
  · simp [heapJoin, OpenCTT.Resources.CellServer.singleton,
      corruptingStart, boundaryStateOf]
  · simp [heapJoin, corruptOwned, corruptingResult]
  · intro h
    have hneq : corruptingStart.frame 1 ≠ none := by
      simp [corruptingStart, boundaryStateOf, OpenCTT.Resources.CellServer.singleton]
    have h1 := h 1 hneq
    have hl : heapJoin corruptingStart.owned corruptingStart.frame 1 = some 7 := by
      simp [heapJoin, OpenCTT.Resources.CellServer.singleton,
        corruptingStart, boundaryStateOf]
    have hr : heapJoin corruptOwned corruptingStart.frame 1 = some 99 := by
      simp [heapJoin, corruptOwned, corruptingResult]
    rw [hl, hr] at h1
    exact absurd h1 (by decide)
  · intro h
    have h1 := h 1
    have hc : corruptOwned 1 = some 99 := by
      simp [corruptOwned, corruptingResult]
    have hf : corruptingStart.frame 1 = some 7 := by
      simp [corruptingStart, boundaryStateOf, OpenCTT.Resources.CellServer.singleton]
    rw [hc, hf] at h1
    exact absurd h1 (by decide)

theorem corruptingCellServer_not_oneRequestRule :
    ¬ OneRequestRule (corruptingCellServer 0) cellInv
        (cellResourcePER 0) (cellOutPER 0) := by
  obtain ⟨_, _, _, _, _, ht, _, _, _, hcompat, _, _, hnot, _⟩ :=
    corruptingCellServer_witness
  exact not_oneRequestRule_of_framePreservedFailure
    (S := corruptingCellServer 0) (Inv := cellInv)
    (Pin := cellResourcePER 0) (Qout := cellOutPER 0)
    ht hcompat hnot

theorem corruptingCellServer_no_boundaryStep :
    ∀ b' : BoundaryState (corruptingCellServer 0),
      ¬ BoundaryStep (corruptingCellServer 0) corruptingStart b'
          (CellOp.write (7 : Int)) 7 := by
  obtain ⟨_, _, _, _, _, ht, _, _, _, _, _, _, _, hnot⟩ :=
    corruptingCellServer_witness
  exact boundaryStep_absent_of_incompatible (S := corruptingCellServer 0)
    (b := corruptingStart) ht hnot

theorem retainingCellServer_witness :
    cellInv retainingStart.state ∧
      OpenCTT.PER.Mem (cellResourcePER 0) retainingStart.owned ∧
      retainingStart.«public» = 0 ∧ retainingStart.privateRep = [] ∧
      retainingStart.owned = singleton 0 5 ∧
      retainingStart.frame = singleton 1 7 ∧
      singleton 0 5 ≠ emptyHeap ∧
      Boundary (retainingCellServer 0) retainingStart.state
        retainingStart.«public» retainingStart.privateRep
        retainingStart.owned retainingStart.frame ∧
      (retainingCellServer 0).transfer retainingStart.state
        (CellOp.write (7 : Int)) retainingStart.owned 7 emptyHeap (1, [7]) ∧
      7 = (cellReply 5 (CellOp.write (7 : Int))).1 ∧
      emptyHeap 0 = none ∧
      ¬ ((retainingCellServer 0).Owned emptyHeap ∧
          (retainingCellServer 0).Handover retainingStart.owned emptyHeap) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [cellInv, retainingStart, boundaryStateOf]
  · refine ⟨⟨5, rfl⟩, ⟨5, rfl⟩⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · intro h
    have h0 : some (5 : Int) = (none : Option Int) := by
      simpa [OpenCTT.Resources.CellServer.singleton, emptyHeap] using
        congrArg (fun f : Heap => f 0) h
    cases h0
  · exact retainingStart.valid
  · unfold retainingCellServer retainingTransfer
    refine ⟨5, ?_, ?_, ?_, ?_⟩
    · simp [retainingStart, boundaryStateOf]
    · simp [cellReply]
    · rfl
    · simp [retainingStart, boundaryStateOf, cellReply]
  · simp [cellReply]
  · simp [emptyHeap]
  · rintro ⟨hown, _⟩
    rcases hown with ⟨z, hz⟩
    have h0 : (none : Option Int) = some z := by
      simpa [OpenCTT.Resources.CellServer.singleton, emptyHeap] using
        congrArg (fun f : Heap => f 0) hz
    cases h0

theorem retainingCellServer_not_oneRequestRule :
    ¬ OneRequestRule (retainingCellServer 0) cellInv
        (cellResourcePER 0) (cellOutPER 0) := by
  obtain ⟨hinv, hadmit, _, _, _, _, _, _, ht, _, _, hnot⟩ :=
    retainingCellServer_witness
  exact not_oneRequestRule_of_ownershipReturnFailure
    (S := retainingCellServer 0) (Inv := cellInv)
    (Pin := cellResourcePER 0) (Qout := cellOutPER 0)
    hinv hadmit ht hnot

theorem retainingCellServer_no_boundaryStep :
    ∀ b' : BoundaryState (retainingCellServer 0),
      ¬ BoundaryStep (retainingCellServer 0) retainingStart b'
          (CellOp.write (7 : Int)) 7 := by
  obtain ⟨_, _, _, _, _, _, _, _, ht, _, _, _⟩ := retainingCellServer_witness
  have hnotown : ¬ (retainingCellServer 0).Owned emptyHeap := by
    rintro ⟨z, hz⟩
    have h0 : (none : Option Int) = some z := by
      simpa [OpenCTT.Resources.CellServer.singleton, emptyHeap] using
        congrArg (fun f : Heap => f 0) hz
    cases h0
  exact boundaryStep_absent_of_unowned (S := retainingCellServer 0)
    (b := retainingStart) ht hnotown

theorem divergingCellServer_witness :
    BoundaryStep (divergingCellServer 0) divergingStart divergingAfter
        (CellOp.write (7 : Int)) 7 ∧
      BoundaryRun (divergingCellServer 0) divergingStart
        [CellOp.write (7 : Int)] divergingAfter ∧
      divergingStart.owned = singleton 0 5 ∧
      divergingStart.frame = singleton 1 7 ∧
      divergingAfter.owned = singleton 0 7 ∧
      divergingAfter.frame = singleton 1 7 ∧
      7 = (cellReply 5 (CellOp.write (7 : Int))).1 ∧
      cellInv divergingAfter.state ∧
      OpenCTT.PER.Mem (cellResourcePER 0) divergingAfter.owned ∧
      (divergingAfter.«public» = 1 ∧ divergingAfter.privateRep = [7]) ∧
      (∀ (o : Int) (c' : Heap) (s' : CellState),
        ¬ (divergingCellServer 0).transfer divergingAfter.state
            CellOp.read divergingAfter.owned o c' s') := by
  have hstep : BoundaryStep (divergingCellServer 0) divergingStart divergingAfter
      (CellOp.write (7 : Int)) 7 := by
    refine ⟨?_, ?_⟩
    · unfold divergingCellServer divergingTransfer
      refine ⟨?_, ?_⟩
      · simp [divergingStart, boundaryStateOf]
      · refine ⟨5, ?_, ?_, ?_, ?_⟩
        · simp [divergingStart, boundaryStateOf]
        · simp [cellReply]
        · simp [divergingAfter, boundaryStateOf, cellReply]
        · simp [divergingStart, divergingAfter, boundaryStateOf, cellReply]
    · rfl
  refine ⟨hstep, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact BoundaryRun.cons hstep (BoundaryRun.nil divergingAfter)
  · rfl
  · rfl
  · rfl
  · rfl
  · simp [cellReply]
  · simp [cellInv, divergingAfter, boundaryStateOf]
  · refine ⟨⟨7, rfl⟩, ⟨7, rfl⟩⟩
  · exact ⟨rfl, rfl⟩
  · intro o c' s' ht
    unfold divergingCellServer divergingTransfer at ht
    rcases ht with ⟨h0, _⟩
    have h1 : (divergingAfter.state).1 = 1 := by
      simp [divergingAfter, boundaryStateOf]
    rw [h1] at h0
    exact absurd h0 (by decide)

theorem divergingCellServer_not_oneRequestRule :
    ¬ OneRequestRule (divergingCellServer 0) cellInv
        (cellResourcePER 0) (cellOutPER 0) := by
  obtain ⟨_, _, _, _, _, _, _, hinv, hadmit, _, hstuck⟩ :=
    divergingCellServer_witness
  exact not_oneRequestRule_of_safeProgressFailure
    (S := divergingCellServer 0) (Inv := cellInv)
    (Pin := cellResourcePER 0) (Qout := cellOutPER 0)
    (s := divergingAfter.state) (i := CellOp.read) (c := divergingAfter.owned)
    hinv hadmit hstuck

theorem divergingCellServer_no_boundaryStep :
    ∀ (o : Int) (b' : BoundaryState (divergingCellServer 0)),
      ¬ BoundaryStep (divergingCellServer 0) divergingAfter b' CellOp.read o := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hstuck⟩ := divergingCellServer_witness
  exact boundaryStep_absent_of_stuck (S := divergingCellServer 0)
    divergingAfter CellOp.read hstuck

theorem divergingCellServer_not_realises :
    ∀ σ : Behaviour CellOp Int,
      ¬ Realises (divergingCellServer 0).toMachine
          (divergingStart.state, divergingStart.owned) σ := by
  obtain ⟨_, hrun, _, _, _, _, _, _, _, _, hstuck⟩ := divergingCellServer_witness
  exact not_realises_of_stuck_after_boundaryRun
    (S := divergingCellServer 0) (b := divergingStart)
    (b_h := divergingAfter) (h := [CellOp.write (7 : Int)]) (i := CellOp.read)
    hrun hstuck

end CellRejections
end Resources
end OpenCTT
