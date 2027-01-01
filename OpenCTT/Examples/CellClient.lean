import OpenCTT.Examples.CellServer
import OpenCTT.Resources.Client
import OpenCTT.Resources.Server
import OpenCTT.Resources.Cell
import OpenCTT.Interactive.Machine
import OpenCTT.Interactive.Behaviour
import OpenCTT.Core.Realisation

namespace OpenCTT
namespace Resources
namespace CellClient

open OpenCTT
open OpenCTT.Interactive
open OpenCTT.Resources
open OpenCTT.Resources.CellServer

def cellClientRead (c : Heap) : Int :=
  (c 0).getD 0

def cellClientFollowUp (o : Int) (r : Int) : CellOp :=
  if o = 7 then CellOp.add r else CellOp.write r

def cellClient : TwoStepClient (cellServer 0) Int where
  first := CellOp.add 2
  read := cellClientRead
  second := cellClientFollowUp

theorem cellSingletonCompatible (z : Int) :
    heapCompatible (singleton 0 z) (singleton 1 7) := by
  intro x
  by_cases h : x = 0
  · subst h
    right
    unfold OpenCTT.Resources.CellServer.singleton
    simp
  · left
    unfold OpenCTT.Resources.CellServer.singleton
    simp [h]

def cellAfterSecond : BoundaryState (cellServer 0) :=
  boundaryStateOf (cellServer 0) ((2 : Nat), ([7, 14] : List Int))
    (singleton 0 14) (singleton 1 7)
    ⟨14, rfl⟩ (cellSingletonCompatible 14)

theorem cellClient_branch_witness :
    cellClientFollowUp 7 7 = CellOp.add 7 ∧
      cellClientFollowUp 0 7 = CellOp.write 7 ∧
      cellClientFollowUp 7 7 ≠ cellClientFollowUp 0 7 := by
  decide

theorem cellClient_read_witness :
    cellClientRead cellAfterAdd2.owned = 7 := by
  unfold cellClientRead cellAfterAdd2 boundaryStateOf OpenCTT.Resources.CellServer.singleton
  simp

theorem cellClient_first_advance :
    ClientAdvance (cellServer 0) cellInv (cellResourcePER 0) (cellOutPER 0)
      cellStart cellAfterAdd2 (CellOp.add 2) 7 := by
  unfold ClientAdvance
  refine ⟨cellBoundary_example.1, ?_, ?_, ?_, cellBoundary_example.2.1, ?_, ?_, ?_, ?_⟩
  · simp [cellInv, cellAfterAdd2, boundaryStateOf]
  · exact ⟨⟨7, rfl⟩, ⟨7, rfl⟩⟩
  · exact ⟨rfl, ⟨7, rfl⟩, ⟨7, rfl⟩⟩
  · exact cellSingletonCompatible 7
  · change framePreserved (singleton 0 5) (singleton 0 7) (singleton 1 7)
    intro x hfx
    have hx : x ≠ 0 := by
      intro h
      subst h
      exact hfx (by unfold OpenCTT.Resources.CellServer.singleton; simp)
    unfold heapJoin OpenCTT.Resources.CellServer.singleton
    simp [hx]
  · exact ⟨7, rfl⟩
  · exact ⟨5, 7, rfl, rfl⟩

theorem cellClient_second_advance :
    ClientAdvance (cellServer 0) cellInv (cellResourcePER 0) (cellOutPER 0)
      cellAfterAdd2 cellAfterSecond (CellOp.add 7) 14 := by
  unfold ClientAdvance
  refine ⟨⟨⟨7, rfl, rfl, rfl, rfl⟩, rfl⟩, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · simp [cellInv, cellAfterSecond, boundaryStateOf]
  · exact ⟨⟨14, rfl⟩, ⟨14, rfl⟩⟩
  · exact ⟨rfl, ⟨14, rfl⟩, ⟨14, rfl⟩⟩
  · exact cellSingletonCompatible 14
  · change framePreserved (singleton 0 7) (singleton 0 14) (singleton 1 7)
    intro x hfx
    have hx : x ≠ 0 := by
      intro h
      subst h
      exact hfx (by unfold OpenCTT.Resources.CellServer.singleton; simp)
    unfold heapJoin OpenCTT.Resources.CellServer.singleton
    simp [hx]
  · exact ⟨14, rfl⟩
  · exact ⟨7, 14, rfl, rfl⟩

theorem cellClient_twoStep :
    BoundaryRun (cellServer 0) cellStart
        [CellOp.add 2, CellOp.add 7] cellAfterSecond ∧
      observeBoundary (cellServer 0) cellAfterSecond =
        { «public» := 2, owned := singleton 0 14, frame := singleton 1 7 } ∧
      cellAfterSecond.privateRep = [7, 14] ∧
      cellAfterSecond.frame = cellStart.frame ∧
      cellAfterSecond.owned = singleton 0 14 ∧
      heapJoin cellAfterSecond.owned cellAfterSecond.frame 0 = some 14 ∧
      heapJoin cellAfterSecond.owned cellAfterSecond.frame 1 = some 7 ∧
      cellOwned 0 cellAfterAdd2.owned ∧
      cellHandover 0 cellStart.owned cellAfterAdd2.owned ∧
      cellOwned 0 cellAfterSecond.owned ∧
      cellHandover 0 cellAfterAdd2.owned cellAfterSecond.owned := by
  have hstep₁ : BoundaryStep (cellServer 0) cellStart cellAfterAdd2 (CellOp.add 2) 7 :=
    cellBoundary_example.1
  have hstep₂ : BoundaryStep (cellServer 0) cellAfterAdd2 cellAfterSecond (CellOp.add 7) 14 := by
    refine ⟨⟨7, rfl, rfl, rfl, rfl⟩, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact BoundaryRun.cons hstep₁ (BoundaryRun.cons hstep₂ (BoundaryRun.nil cellAfterSecond))
  · rfl
  · rfl
  · rfl
  · rfl
  · change heapJoin (singleton 0 14) (singleton 1 7) 0 = some 14
    unfold heapJoin OpenCTT.Resources.CellServer.singleton
    simp
  · change heapJoin (singleton 0 14) (singleton 1 7) 1 = some 7
    unfold heapJoin OpenCTT.Resources.CellServer.singleton
    simp
  · exact ⟨7, rfl⟩
  · exact ⟨5, 7, rfl, rfl⟩
  · exact ⟨14, rfl⟩
  · exact ⟨7, 14, rfl, rfl⟩

theorem cellClient_spec :
    ClientSpec (cellServer 0) cellInv (cellResourcePER 0) (cellOutPER 0)
      cellClient := by
  exact client_spec (cellOneRequestRule 0) cellClient

theorem cellClient_realises :
    ∃ σ : Behaviour CellOp Int,
      Realises ((cellServer 0).toMachine)
        (cellStart.state, cellStart.owned) σ := by
  have hwit := cellStart_witness
  exact client_realises (cellOneRequestRule 0) cellStart hwit.1 hwit.2.1

end CellClient
end Resources
end OpenCTT
