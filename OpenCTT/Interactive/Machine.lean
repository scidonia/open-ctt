/-
Deterministic partial request/response machines, finite runs, reachability and
responsiveness. No totality assumption is made on the machine definition.
-/

namespace OpenCTT
namespace Interactive

/-- A deterministic partial machine with request type `I` and response type `O`.
A transition `step s i o s'` witnesses a finite successful answer `o` and next
state `s'`. Faults and non-terminating internal computation have no transition. -/
structure Machine (I O : Type) where
  State : Type
  step : State → I → O → State → Prop
  deterministic : ∀ {s i o₁ s₁ o₂ s₂},
    step s i o₁ s₁ → step s i o₂ s₂ → o₁ = o₂ ∧ s₁ = s₂

variable {I O : Type}

namespace Machine

/-- Total response behaviour at a state (Not assumed by `Machine`). -/
def Total (M : Machine I O) : Prop :=
  ∀ s i, ∃ o s', M.step s i o s'

end Machine

/-- Determinism of a transition relation defined by equality to a run function. -/
theorem runStepDet {S I O : Type} (run : S → I → O × S) :
    ∀ {s i o₁ s₁ o₂ s₂},
      (o₁, s₁) = run s i → (o₂, s₂) = run s i → o₁ = o₂ ∧ s₁ = s₂ := by
  intro s i o₁ s₁ o₂ s₂ h₁ h₂
  have h := h₁.trans h₂.symm
  cases h
  exact ⟨rfl, rfl⟩

/-- A deterministic total-on-runs machine from a functional transition. -/
def machineOfRun {I O S : Type} (run : S → I → O × S) : Machine I O where
  State := S
  step s i o s' := (o, s') = run s i
  deterministic := runStepDet run

/-- State after a finite history under a run function. -/
def runSteps {I O S : Type} (run : S → I → O × S) (s : S) : List I → S
  | [] => s
  | i :: rest => runSteps run (run s i).2 rest

/-- A finite successful run from `s` on request list `h`, ending at `s'`. -/
inductive RunTo (M : Machine I O) : M.State → List I → M.State → Prop
  | nil (s : M.State) : RunTo M s [] s
  | cons {s : M.State} {i : I} {o : O} {s' : M.State} {rest : List I} {t : M.State}
      : M.step s i o s' → RunTo M s' rest t → RunTo M s (i :: rest) t

/-- The last reply of a finite run on history `h` followed by request `i`. -/
def LastReply (M : Machine I O) (s : M.State) (h : List I) (i : I) (o : O) : Prop :=
  ∃ s_h s', RunTo M s h s_h ∧ M.step s_h i o s'

/-- Every finite history admits a run in a machine defined by a run function. -/
theorem runTo_machineOfRun_exists {I O S : Type} (run : S → I → O × S) :
    ∀ (s : S) (h : List I), ∃ s', RunTo (machineOfRun run) s h s'
  | s, [] => ⟨s, @RunTo.nil I O (machineOfRun run) s⟩
  | s, i :: rest => by
      rcases runTo_machineOfRun_exists run (run s i).2 rest with ⟨s', hr⟩
      exact ⟨s', @RunTo.cons I O (machineOfRun run) s i (run s i).1
        (run s i).2 rest s'
        (show ((run s i).1, (run s i).2) = run s i from rfl) hr⟩

/-- Every finite history and next request has some last reply in a machine
defined by a run function. -/
theorem lastReply_machineOfRun_exists {I O S : Type} (run : S → I → O × S)
    (s : S) (h : List I) (i : I) :
    ∃ o, LastReply (machineOfRun run) s h i o := by
  rcases runTo_machineOfRun_exists run s h with ⟨s_h, hr⟩
  refine ⟨(run s_h i).1, s_h, (run s_h i).2, hr, ?_⟩
  exact rfl

/-- Operational reachability of a state from an initial state via finite
successful transitions. -/
inductive Reachable (M : Machine I O) : M.State → M.State → Prop
  | refl (s : M.State) : Reachable M s s
  | step {s : M.State} {i : I} {o : O} {s' : M.State} {t : M.State}
      : M.step s i o s' → Reachable M s' t → Reachable M s t

/-- Extend a reachable path by one transition. -/
theorem Reachable.extend {M : Machine I O} {a b c : M.State}
    {i : I} {o : O} (hr : Reachable M a b) (hstep : M.step b i o c) :
    Reachable M a c := by
  induction hr with
  | refl => exact Reachable.step hstep (Reachable.refl c)
  | step hfirst _ ih => exact Reachable.step hfirst (ih hstep)

/-- A state answers every request in finite time. -/
def ResponsiveAt (M : Machine I O) (s : M.State) : Prop :=
  ∀ i : I, ∃ o s', M.step s i o s'

/-- Every state reachable from `s` answers every request in finite time. -/
def Responsive (M : Machine I O) (s : M.State) : Prop :=
  ∀ t, Reachable M s t → ResponsiveAt M t

/-- Finite runs are deterministic in their final state. -/
theorem runTo_det {M : Machine I O} {s : M.State} {h : List I} {s₁ s₂ : M.State}
    (h₁ : RunTo M s h s₁) (h₂ : RunTo M s h s₂) : s₁ = s₂ := by
  induction h generalizing s s₁ s₂ with
  | nil =>
      cases h₁
      cases h₂
      rfl
  | cons i rest ih =>
      cases h₁ with
      | cons step₁ tail₁ =>
        cases h₂ with
        | cons step₂ tail₂ =>
          obtain ⟨_, hs⟩ := M.deterministic step₁ step₂
          subst hs
          exact ih tail₁ tail₂

/-- The last reply of a history is unique. -/
theorem lastReply_det {M : Machine I O} {s : M.State} {h : List I} {i : I} {o₁ o₂ : O}
    (h₁ : LastReply M s h i o₁) (h₂ : LastReply M s h i o₂) : o₁ = o₂ := by
  rcases h₁ with ⟨s₁, s₁', hr₁, st₁⟩
  rcases h₂ with ⟨s₂, s₂', hr₂, st₂⟩
  have hs : s₁ = s₂ := runTo_det hr₁ hr₂
  subst hs
  exact (M.deterministic st₁ st₂).1

/-- A `LastReply` on the empty history is an immediate transition. -/
theorem lastReply_nil_iff {M : Machine I O} {s : M.State} {i : I} {o : O} :
    LastReply M s [] i o ↔ ∃ s', M.step s i o s' := by
  constructor
  · rintro ⟨s_h, s', hr, hst⟩
    cases hr
    exact ⟨s', hst⟩
  · rintro ⟨s', hst⟩
    exact ⟨s, s', RunTo.nil s, hst⟩

/-- A run can be decomposed into its first transition and its tail. -/
theorem runTo_cons_inv {M : Machine I O} {s : M.State} {i : I} {rest : List I}
    {t : M.State} (hr : RunTo M s (i :: rest) t) :
    ∃ o s', M.step s i o s' ∧ RunTo M s' rest t := by
  cases hr with
  | cons hstep htail => exact ⟨_, _, hstep, htail⟩

end Interactive
end OpenCTT
