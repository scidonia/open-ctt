import OpenCTT.Concurrency.Opening
import OpenCTT.Interactive.Machine

/-!
Shared-queue concurrency model.

The generic thread-labelled shared-state transition system, its other-thread
interference relation, and pointwise and finite-sequence stability provide the
interference model. An `OpenProtocol` opens an invariant state into a private
cell admitted by a private predicate, runs private body steps, and restores the
shared invariant; opened sections preserve the invariant. A `SharedQueue`
packages a sequential reference machine, invariant, private admission and opened
protocol, and its sections yield a thread system whose sections preserve the
invariant and implement the reference step. Finite concurrent runs linearise to
sequential executions of the reference machine. The step-indexing assessment is
stated and evidenced in `Assessment.lean`.
-/

namespace OpenCTT
namespace Concurrency

open OpenCTT.Interactive

structure Event (Tid Op Resp : Type) where
      thread : Tid
      op : Op
      resp : Resp

inductive ExecTo {Tid Op Resp : Type} (M : Machine Op Resp) :
      M.State → List (Event Tid Op Resp) → M.State → Prop
      | nil (s : M.State) : ExecTo M s [] s
      | cons {s s' s'' : M.State} {e : Event Tid Op Resp}
          {rest : List (Event Tid Op Resp)} :
          M.step s e.op e.resp s' → ExecTo M s' rest s'' →
            ExecTo M s (e :: rest) s''

def threadEvents {Tid Op Resp : Type} [DecidableEq Tid]
      (t : Tid) (h : List (Event Tid Op Resp)) :
      List (Event Tid Op Resp) :=
    h.filter (fun e => e.thread = t)

structure Linearises {Tid Op Resp : Type} [DecidableEq Tid]
      (M : Machine Op Resp) (s₀ : M.State)
      (trace order : List (Event Tid Op Resp)) : Prop where
      order_by_thread : ∀ t : Tid, threadEvents t order = threadEvents t trace
      executes : ∃ s', ExecTo M s₀ order s'

structure SharedQueue (Tid Op Resp : Type) where
      seq : Machine Op Resp
      init : seq.State
      Inv : seq.State → Prop
      Private : Type
      PInv : Private → Prop
      protocol : OpenProtocol Tid seq.State Private Op Resp Inv PInv

def SharedQueue.Valid {Tid Op Resp : Type}
      (C : SharedQueue Tid Op Resp) : Prop :=
      C.Inv C.init ∧ C.protocol.Valid ∧
        (∀ {t : Tid} {s s' : C.seq.State} {i : Op}
          {p p' : C.Private} {o : Resp},
          C.protocol.open t s i p → Star C.protocol.body p p' →
            C.protocol.restore t p' o s' → C.seq.step s i o s')

def SharedQueue.SectionStep {Tid Op Resp : Type}
      (C : SharedQueue Tid Op Resp) (t : Tid) (s : C.seq.State)
      (i : Op) (o : Resp) (s' : C.seq.State) : Prop :=
      OpenedStep C.protocol t s i o s'

def queueSystem {Tid Op Resp : Type} (C : SharedQueue Tid Op Resp) :
      ThreadSystem Tid C.seq.State where
      step t s s' := ∃ (i : Op) (o : Resp), C.SectionStep t s i o s'

theorem sharedSection_invariant {Tid Op Resp : Type}
      (C : SharedQueue Tid Op Resp) (hvalid : C.Valid)
      {t : Tid} {s s' : C.seq.State} {i : Op} {o : Resp}
      (hinv : C.Inv s) (hstep : C.SectionStep t s i o s') : C.Inv s' := by
  unfold SharedQueue.Valid at hvalid
  have hprot : C.protocol.Valid := hvalid.2.1
  exact openedStep_invariant C.protocol hprot hinv hstep

theorem sharedSection_linearises {Tid Op Resp : Type}
      (C : SharedQueue Tid Op Resp) (hvalid : C.Valid)
      {t : Tid} {s s' : C.seq.State} {i : Op} {o : Resp}
      (hstep : C.SectionStep t s i o s') : C.seq.step s i o s' := by
  unfold SharedQueue.Valid at hvalid
  unfold SharedQueue.SectionStep OpenedStep at hstep
  rcases hstep with ⟨p, p', hopen, hbody, hrestore⟩
  exact hvalid.2.2 hopen hbody hrestore

theorem queue_interference_stable {Tid Op Resp : Type}
      (C : SharedQueue Tid Op Resp) (hvalid : C.Valid) (t : Tid) :
      Stable C.Inv (otherSteps (queueSystem C) t) := by
  refine stable_other_of_steps (queueSystem C) ?_ t
  intro t' s s' hs hstep
  rcases hstep with ⟨i, o, hsec⟩
  exact sharedSection_invariant C hvalid hs hsec

theorem queue_interference_star_stable {Tid Op Resp : Type}
      (C : SharedQueue Tid Op Resp) (hvalid : C.Valid) (t : Tid) :
      Stable C.Inv (Star (otherSteps (queueSystem C) t)) := by
  exact stable_star (queue_interference_stable C hvalid t)

inductive ConcRun {Tid Op Resp : Type} (C : SharedQueue Tid Op Resp) :
      C.seq.State → List (Event Tid Op Resp) → C.seq.State → Prop
      | nil (s : C.seq.State) : ConcRun C s [] s
      | cons {s s' s'' : C.seq.State} {t : Tid} {i : Op} {o : Resp}
          {rest : List (Event Tid Op Resp)} :
          C.SectionStep t s i o s' → ConcRun C s' rest s'' →
            ConcRun C s (Event.mk t i o :: rest) s''

theorem concRun_invariant {Tid Op Resp : Type}
      (C : SharedQueue Tid Op Resp) (hvalid : C.Valid)
      {s s' : C.seq.State} {trace : List (Event Tid Op Resp)}
      (hrun : ConcRun C s trace s') (hinv : C.Inv s) : C.Inv s' := by
  refine ConcRun.rec (C := C) (motive := fun a _ c _ => C.Inv a → C.Inv c)
    ?_ ?_ hrun hinv
  · intro x hx
    exact hx
  · intro s0 s1 s2 t i o rest hstep _ ih ha
    exact ih (sharedSection_invariant C hvalid ha hstep)

theorem concRun_execTo {Tid Op Resp : Type}
      (C : SharedQueue Tid Op Resp) (hvalid : C.Valid)
      {s s' : C.seq.State} {trace : List (Event Tid Op Resp)}
      (hrun : ConcRun C s trace s') : ExecTo C.seq s trace s' := by
  refine ConcRun.rec (C := C) (motive := fun a trace c _ => ExecTo C.seq a trace c)
    ?_ ?_ hrun
  · intro x
    exact ExecTo.nil x
  · intro s0 s1 s2 t i o rest hstep _ ih
    exact ExecTo.cons (sharedSection_linearises C hvalid hstep) ih

theorem concRun_linearises {Tid Op Resp : Type} [DecidableEq Tid]
      (C : SharedQueue Tid Op Resp) (hvalid : C.Valid)
      {s' : C.seq.State} {trace : List (Event Tid Op Resp)}
      (hrun : ConcRun C C.init trace s') :
      ∃ order : List (Event Tid Op Resp),
        Linearises C.seq C.init trace order := by
  refine ⟨trace, ?_⟩
  exact { order_by_thread := fun _ => rfl
          executes := ⟨s', concRun_execTo C hvalid hrun⟩ }

private theorem execTo_append {Tid Op Resp : Type} {M : Machine Op Resp}
    {l₁ l₂ : List (Event Tid Op Resp)} :
    ∀ {s s' : M.State}, ExecTo M s (l₁ ++ l₂) s' →
      ∃ mid : M.State, ExecTo M s l₁ mid ∧ ExecTo M mid l₂ s' := by
  induction l₁ with
  | nil =>
      intro s s' h
      exact ⟨s, ExecTo.nil s, h⟩
  | cons e rest ih =>
      intro s s' h
      cases h with
      | cons hstep htail =>
          obtain ⟨mid, hpre, hpost⟩ := ih htail
          exact ⟨mid, ExecTo.cons hstep hpre, hpost⟩

theorem linearises_reply_at {Tid Op Resp : Type} [DecidableEq Tid]
      {M : Machine Op Resp} {s₀ : M.State}
      {trace order : List (Event Tid Op Resp)}
      (hlin : Linearises M s₀ trace order)
      {pre post : List (Event Tid Op Resp)} {e : Event Tid Op Resp}
      (horder : order = pre ++ e :: post) :
      ∃ s_mid s_next : M.State,
        ExecTo M s₀ pre s_mid ∧ M.step s_mid e.op e.resp s_next := by
  rcases hlin.executes with ⟨s_end, hexec⟩
  rw [horder] at hexec
  obtain ⟨s_mid, hpre, htail⟩ := execTo_append hexec
  cases htail with
  | cons hstep _ =>
      exact ⟨s_mid, _, hpre, hstep⟩

end Concurrency
end OpenCTT
