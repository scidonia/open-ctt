import OpenCTT.Concurrency.Interference
import OpenCTT.Concurrency.SharedQueue
import OpenCTT.Resources.Server
import OpenCTT.Resources.Cell
import OpenCTT.Resources.Client
import OpenCTT.Core.Realisation

/-!
Step-indexing assessment.

No step-indexing is needed in the shared-queue model, and no step index appears
in client proofs. Every shared predicate is a plain first-order `Prop` on a
concrete state; there is no recursive program-logic predicate and no
impredicative invariant recursion mentioning itself under a guarded or later
modality. Traces and interference closure are finite inductives (`List`, `Star`,
`ExecTo`, `ConcRun`, `BoundaryRun`) proved by structural induction. The
coinductive interactive layer already represents greatest fixed points as the
union of post-fixed predicates in `Prop`
(`OpenCTT.Interactive.GreatestFixpoint.gfp`), and client proofs (`Realises`,
`ClientSpec`, `client_spec`, `client_twoStep_run`) quantify over finite histories
and never introduce a step index.

The checkable evidence in this module is:
- `InvApprox` is the bounded-step approximation with
  `InvApprox Inv R 0 = Inv` and
  `InvApprox Inv R (n+1) s = Inv s ∧ ∀ s', R s s' → InvApprox Inv R n s'`.
- `invApprox_eq_of_stable` proves that whenever `Inv` is stable under `R`, the
  approximation collapses to the plain `Inv` at every index.
- `mixedStar_invariant` proves invariant preservation for arbitrary finite mixes
  of other-thread interference and opened sections, with no index.
- `clientRun_invariant` states the frozen two-step client's invariant
  consequence as a plain finite-run obligation using `ClientAdvance` and
  `BoundaryRun`.

Executable examples validating the assessment are in
`OpenCTT/Examples/Concurrency.lean` (`invApprox_unindexed_example`,
`queue_prefix_invariant_example`, `clientRun_invariant_example`).
-/

namespace OpenCTT
namespace Concurrency

open OpenCTT.Resources

def InvApprox {S : Type} (Inv : S → Prop) (R : S → S → Prop) :
      Nat → S → Prop :=
      Nat.rec Inv
        (fun _ ih => fun s => Inv s ∧ ∀ s' : S, R s s' → ih s')

theorem invApprox_eq_of_stable {S : Type} {Inv : S → Prop}
      {R : S → S → Prop} (h : Stable Inv R) :
      ∀ (n : Nat) (s : S), InvApprox Inv R n s ↔ Inv s := by
  intro n
  induction n with
  | zero =>
      intro s
      rfl
  | succ n ih =>
      intro s
      change (Inv s ∧ ∀ s' : S, R s s' → InvApprox Inv R n s') ↔ Inv s
      constructor
      · intro hs
        exact hs.1
      · intro hs
        refine ⟨hs, ?_⟩
        intro s' hrel
        exact (ih s').mpr (h hs hrel)

theorem mixedStar_invariant {Tid Op Resp : Type}
      (C : SharedQueue Tid Op Resp) (hvalid : C.Valid) (t : Tid) :
      ∀ ⦃s s' : C.seq.State⦄, C.Inv s →
        Star (fun a b : C.seq.State =>
          otherSteps (queueSystem C) t a b ∨
            ∃ (i : Op) (o : Resp), C.SectionStep t a i o b) s s' →
          C.Inv s' := by
  intro s s' hs hstar
  have hstep : Stable C.Inv
      (fun a b : C.seq.State =>
        otherSteps (queueSystem C) t a b ∨
          ∃ (i : Op) (o : Resp), C.SectionStep t a i o b) := by
    intro a b ha hrel
    rcases hrel with hother | ⟨i, o, hsec⟩
    · exact queue_interference_stable C hvalid t ha hother
    · exact sharedSection_invariant C hvalid ha hsec
  exact stable_star hstep hs hstar

theorem clientRun_invariant {I O P Q R : Type} {S : Server I O P Q}
      {Inv : S.State → Prop} {Pin : OpenCTT.PER S.Resource}
      {Qout : OpenCTT.PER (O × S.Resource)}
      (hrule : OneRequestRule S Inv Pin Qout)
      (C : TwoStepClient S R) (b₀ : BoundaryState S)
      (hinv : Inv b₀.state) (hadmit : OpenCTT.PER.Mem Pin b₀.owned) :
      ∃ (o₁ o₂ : O) (b₁ b₂ : BoundaryState S),
        ClientAdvance S Inv Pin Qout b₀ b₁ C.first o₁ ∧
        ClientAdvance S Inv Pin Qout b₁ b₂
          (C.second o₁ (C.read b₁.owned)) o₂ ∧
        BoundaryRun S b₀ (clientRequests C b₁ o₁) b₂ ∧
        Inv b₂.state := by
  obtain ⟨o₁, o₂, b₁, b₂, h₁, h₂, hrun, _⟩ :=
    client_twoStep_run hrule C b₀ hinv hadmit
  have hinv₂ : Inv b₂.state := by
    unfold ClientAdvance at h₂
    exact h₂.2.1
  exact ⟨o₁, o₂, b₁, b₂, h₁, h₂, hrun, hinv₂⟩

end Concurrency
end OpenCTT
