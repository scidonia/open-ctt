import OpenCTT.Linking.Network
import OpenCTT.Linking.Progress
import OpenCTT.Linking.Composition
import OpenCTT.Interactive.Machine
import OpenCTT.Interactive.Behaviour
import OpenCTT.Interactive.Model
import OpenCTT.Resources.Server
import OpenCTT.Resources.Cell
import OpenCTT.Examples.CellServer

namespace OpenCTT
namespace LinkingExample

open OpenCTT.Interactive
open OpenCTT.Linking
open OpenCTT.Resources
open OpenCTT.Resources.CellServer

def oneCellClientRun : Bool → (Unit ⊕ Int) → (Int ⊕ CellOp) × Bool
  | s, Sum.inl () =>
      if s = false then (Sum.inr (CellOp.add 2), true)
      else (Sum.inl 0, s)
  | _, Sum.inr j => (Sum.inl j, false)

def oneCellClient : Machine (Unit ⊕ Int) (Int ⊕ CellOp) :=
  machineOfRun oneCellClientRun

def loopClientRun (s : Nat) : Unit ⊕ Nat → (Unit ⊕ Nat) × Nat
  | Sum.inl () => (Sum.inr 0, s + 1)
  | Sum.inr j => (Sum.inr (j + 1), s + 1)

@[reducible] def loopClient : Machine (Unit ⊕ Nat) (Unit ⊕ Nat) where
  State := Nat
  step s x o s' := (o, s') = loopClientRun s x
  deterministic := runStepDet loopClientRun

def loopServiceRun (_ : Unit) (k : Nat) : Nat × Unit :=
  (k, ())

@[reducible] def loopService : Machine Nat Nat where
  State := Unit
  step s k o s' := (o, s') = loopServiceRun s k
  deterministic := runStepDet loopServiceRun

private theorem responsive_machineOfRun {I O S : Type} (run : S → I → O × S)
    (s : S) : Responsive (machineOfRun run) s := by
  intro t _ i
  exact ⟨(run t i).1, (run t i).2, rfl⟩

private theorem responsive_of_total {I O : Type} {M : Machine I O}
    (h : ∀ s i, ∃ o s', M.step s i o s') (s : M.State) :
    Responsive M s := by
  intro t _ i
  exact h t i

theorem oneCellClient_feedForward :
    FeedForwardClient oneCellClient false := by
  refine ⟨?_, ?_⟩
  · intro a _
    exact responsive_machineOfRun oneCellClientRun a a (Reachable.refl a)
  · refine ⟨fun s : Bool => if s then 0 else 1, ?_⟩
    intro a x k a' _ hstep
    change (Sum.inr k, a') = oneCellClientRun a x at hstep
    cases a with
    | false =>
        cases x with
        | inl u =>
            cases u
            have hsnd : a' = true := congrArg Prod.snd hstep
            rw [hsnd]
            simp
        | inr j =>
            have hfst : Sum.inr k = Sum.inl j := congrArg Prod.fst hstep
            cases hfst
    | true =>
        cases x with
        | inl u =>
            cases u
            have hfst : Sum.inr k = Sum.inl (0 : Int) := congrArg Prod.fst hstep
            cases hfst
        | inr j =>
            have hfst : Sum.inr k = Sum.inl j := congrArg Prod.fst hstep
            cases hfst

theorem cellServer_component_responsive :
    Responsive (cellServer 0).toMachine (cellStart.state, cellStart.owned) := by
  obtain ⟨hinv, hadmit, _⟩ := cellStart_witness
  exact oneRequest_responsive (cellOneRequestRule 0) cellStart.state cellStart.owned
    hinv hadmit

theorem oneCellLink_step :
    (LinkMachine oneCellClient (cellServer 0).toMachine).step
      (false, (cellStart.state, cellStart.owned)) () 7
      (false, (cellAfterAdd2.state, cellAfterAdd2.owned)) := by
  have hA : oneCellClient.step false (Sum.inl ()) (Sum.inr (CellOp.add 2)) true := by
    change (Sum.inr (CellOp.add 2), true) = oneCellClientRun false (Sum.inl ())
    rfl
  have hB : (cellServer 0).toMachine.step
      (cellStart.state, cellStart.owned) (CellOp.add 2) 7
      (cellAfterAdd2.state, cellAfterAdd2.owned) :=
    cellBoundary_example.1.1
  have hR : oneCellClient.step true (Sum.inr (7 : Int)) (Sum.inl (7 : Int)) false := by
    change (Sum.inl (7 : Int), false) = oneCellClientRun true (Sum.inr (7 : Int))
    rfl
  exact Run.feedback hA hB (Resume.done hR)

theorem oneCellLink_realises :
    ∃ σ : Behaviour Unit Int,
      Realises (LinkMachine oneCellClient (cellServer 0).toMachine)
        (false, (cellStart.state, cellStart.owned)) σ :=
  (feedForward_composition oneCellClient_feedForward
    cellServer_component_responsive).2

theorem loopComponents_responsive :
    Responsive loopClient 0 ∧ Responsive loopService () := by
  constructor
  · exact responsive_of_total (M := loopClient)
      (fun s i => ⟨(loopClientRun s i).1, (loopClientRun s i).2, rfl⟩) 0
  · exact responsive_of_total (M := loopService)
      (fun s i => ⟨(loopServiceRun s i).1, (loopServiceRun s i).2, rfl⟩) ()

theorem loopClient_noExternal :
    ∀ (s : Nat) (x : Unit ⊕ Nat) (o : Unit) (s' : Nat),
      ¬ loopClient.step s x (Sum.inl o) s' := by
  intro s x o s' hstep
  change (Sum.inl o, s') = loopClientRun s x at hstep
  cases x with
  | inl u =>
      cases u
      have hfst : Sum.inl o = Sum.inr (0 : Nat) := congrArg Prod.fst hstep
      cases hfst
  | inr j =>
      have hfst : Sum.inl o = Sum.inr (j + 1) := congrArg Prod.fst hstep
      cases hfst

theorem loopFeedback_continues :
    ∀ (a : Nat) (j : Nat),
      loopClient.step a (Sum.inr j) (Sum.inr (j + 1)) (a + 1) ∧
        loopService.step () (j + 1) (j + 1) () := by
  intro a j
  constructor
  · change (Sum.inr (j + 1), a + 1) = loopClientRun a (Sum.inr j)
    rfl
  · change (j + 1, ()) = loopServiceRun () (j + 1)
    rfl

theorem loopLink_not_responsive :
    ¬ Responsive (LinkMachine loopClient loopService) (0, ()) ∧
      ¬ ∃ σ : Behaviour Unit Unit,
        Realises (LinkMachine loopClient loopService) (0, ()) σ := by
  have hnr : ¬ Responsive (LinkMachine loopClient loopService) (0, ()) :=
    link_not_responsive_of_noExternal loopClient loopService
      loopClient_noExternal 0 () ()
  refine ⟨hnr, ?_⟩
  intro hreal
  exact hnr ((exists_realises_iff_responsive (LinkMachine loopClient loopService)
    (0, ())).mp hreal)

end LinkingExample
end OpenCTT
