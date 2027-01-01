import OpenCTT.Core.Realisation
import OpenCTT.Resources.Cell
import OpenCTT.Resources.Server

namespace OpenCTT
namespace Resources
namespace CellServer

open OpenCTT
open OpenCTT.Interactive
open OpenCTT.Resources

inductive CellOp where
  | read
  | write (v : Int)
  | add (k : Int)
  deriving DecidableEq

abbrev Heap := Nat → Option Int

def singleton (a : Nat) (z : Int) : Heap :=
  fun x => if x = a then some z else none

def emptyHeap : Heap := fun _ => none

def heapCompatible (c f : Heap) : Prop :=
  ∀ x : Nat, c x = none ∨ f x = none

def heapJoin (c f : Heap) : Heap :=
  fun x => match c x with
    | some v => some v
    | none => f x

def framePreserved (c c' f : Heap) : Prop :=
  ∀ x : Nat, f x ≠ none → heapJoin c f x = heapJoin c' f x

def cellOwned (a : Nat) (c : Heap) : Prop :=
  ∃ z : Int, c = singleton a z

def cellHandover (a : Nat) (c c' : Heap) : Prop :=
  ∃ z z' : Int, c = singleton a z ∧ c' = singleton a z'

abbrev CellState := Nat × List Int

def cellPublic (s : CellState) : Nat := s.1

def cellPrivate (s : CellState) : List Int := s.2

def cellReply (z : Int) : CellOp → Int × Int
  | CellOp.read => (z, z)
  | CellOp.write v => (v, v)
  | CellOp.add k => (z + k, z + k)

def cellTransfer (a : Nat) (s : CellState) (i : CellOp) (c : Heap) (o : Int)
    (c' : Heap) (s' : CellState) : Prop :=
  ∃ z : Int, c = singleton a z ∧
    o = (cellReply z i).1 ∧
    c' = singleton a (cellReply z i).2 ∧
    s' = (s.1 + 1, s.2 ++ [(cellReply z i).2])

def cellServer (a : Nat) : Server CellOp Int Nat (List Int) :=
  { State := CellState
    Resource := Heap
    transfer := cellTransfer a
    deterministic := by
      intro s i c o₁ c₁' s₁ o₂ c₂' s₂ h₁ h₂
      rcases h₁ with ⟨z₁, hc₁, ho₁, hc₁', hs₁⟩
      rcases h₂ with ⟨z₂, hc₂, ho₂, hc₂', hs₂⟩
      have hz : z₁ = z₂ := by
        have h : singleton a z₁ = singleton a z₂ := hc₁.symm.trans hc₂
        have ha : some z₁ = some z₂ := by
          simpa [singleton] using congrArg (fun f : Heap => f a) h
        exact congrArg (fun o : Option Int => o.getD 0) ha
      subst hz
      exact ⟨ho₁.trans ho₂.symm, hc₁'.trans hc₂'.symm, hs₁.trans hs₂.symm⟩
    Compatible := heapCompatible
    FramePreserved := framePreserved
    Owned := cellOwned a
    Handover := cellHandover a
    publicState := cellPublic
    privateRep := cellPrivate }

def cellInv (s : CellState) : Prop := s.2.length = s.1

def cellResourcePER (a : Nat) : OpenCTT.PER Heap where
  rel c k := cellOwned a c ∧ cellOwned a k
  symm := by intro c k h; exact ⟨h.2, h.1⟩
  trans := by intro c k m h₁ h₂; exact ⟨h₁.1, h₂.2⟩

def cellOutPER (a : Nat) : OpenCTT.PER (Int × Heap) where
  rel p q := p.1 = q.1 ∧ cellOwned a p.2 ∧ cellOwned a q.2
  symm := by intro p q h; exact ⟨h.1.symm, h.2.2, h.2.1⟩
  trans := by intro p q r h₁ h₂; exact ⟨h₁.1.trans h₂.1, h₁.2.1, h₂.2.2⟩

private theorem singleton_compatible_zero (z : Int) :
    heapCompatible (singleton 0 z) (singleton 1 7) := by
  intro x
  by_cases h : x = 0
  · subst h
    right
    simp [singleton]
  · left
    simp [singleton, h]

def cellStart : BoundaryState (cellServer 0) :=
  boundaryStateOf (cellServer 0) ((0 : Nat), ([] : List Int))
    (singleton 0 5) (singleton 1 7)
    ⟨5, rfl⟩ (singleton_compatible_zero 5)

def cellAfterAdd2 : BoundaryState (cellServer 0) :=
  boundaryStateOf (cellServer 0) ((1 : Nat), ([7] : List Int))
    (singleton 0 7) (singleton 1 7)
    ⟨7, rfl⟩ (singleton_compatible_zero 7)

theorem cellStart_witness :
    cellInv cellStart.state ∧
      OpenCTT.PER.Mem (cellResourcePER 0) cellStart.owned ∧
      cellStart.«public» = 0 ∧ cellStart.privateRep = [] ∧
      Boundary (cellServer 0) cellStart.state cellStart.«public»
        cellStart.privateRep cellStart.owned cellStart.frame := by
  refine ⟨?_, ⟨⟨5, rfl⟩, ⟨5, rfl⟩⟩, rfl, rfl, cellStart.valid⟩
  simp [cellInv, cellStart, boundaryStateOf]

theorem cellBoundary_example :
    BoundaryStep (cellServer 0) cellStart cellAfterAdd2 (CellOp.add (2 : Int)) 7 ∧
      cellAfterAdd2.frame = cellStart.frame ∧
      cellAfterAdd2.owned = singleton 0 7 ∧
      cellAfterAdd2.«public» = 1 ∧
      cellAfterAdd2.privateRep = [7] ∧
      heapJoin cellAfterAdd2.owned cellAfterAdd2.frame 1 = some 7 := by
  refine ⟨⟨?_, rfl⟩, rfl, rfl, rfl, rfl, ?_⟩
  · exact ⟨5, rfl, rfl, rfl, rfl⟩
  · simp [heapJoin, singleton, cellAfterAdd2, boundaryStateOf]

theorem cellOneRequestRule (a : Nat) :
    OneRequestRule (cellServer a) cellInv (cellResourcePER a) (cellOutPER a) := by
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
    refine ⟨r.1, singleton a r.2, (s.1 + 1, s.2 ++ [r.2]), ?_, ?_⟩
    · exact ⟨z, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, ⟨r.2, rfl⟩, ⟨r.2, rfl⟩⟩
  · intro s i c o c' s' hinv hadmit ht
    rcases ht with ⟨z, hc, ho, hc', hs'⟩
    subst hc
    subst hc'
    subst hs'
    constructor
    · simp only [cellInv] at hinv ⊢
      change (s.2 ++ [(cellReply z i).2]).length = s.1 + 1
      simp [List.length_append, hinv]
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
      · have hz : singleton a z a = some z := by simp [singleton]
        rw [hz] at h
        cases h
      · exact h
    · left
      simp [singleton, hx]
  · intro s i c o c' s' ht f hcompat
    rcases ht with ⟨z, hc, ho, hc', hs'⟩
    subst hc
    subst hc'
    intro x hfx
    have hxa : x ≠ a := by
      intro hx
      rw [hx] at hfx
      rcases hcompat a with h | h
      · have hz : singleton a z a = some z := by simp [singleton]
        rw [hz] at h
        cases h
      · exact hfx h
    simp [heapJoin, singleton, hxa]
  · intro s i c o c' s' hinv hadmit ht
    rcases ht with ⟨z, hc, ho, hc', hs'⟩
    subst hc
    subst hc'
    exact ⟨⟨(cellReply z i).2, rfl⟩, z, (cellReply z i).2, rfl, rfl⟩

end CellServer
end Resources
end OpenCTT
