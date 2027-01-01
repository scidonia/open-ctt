import OpenCTT.Concurrency.SharedQueue
import OpenCTT.Concurrency.Interference
import OpenCTT.Resources.Server
import OpenCTT.Resources.Cell
import OpenCTT.Interactive.Machine
import OpenCTT.Core.Realisation

/-!
Connection of the landed one-request cell rule to the shared-queue model:
thread-labelled server transitions, thread and interference stability, finite
boundary-run invariance, the server-as-shared-queue instance and its validity
and interference stability.
-/

namespace OpenCTT
namespace Concurrency

open OpenCTT.Interactive
open OpenCTT.Resources

def serverSystem {Tid I O P Q : Type} (S : Server I O P Q)
      (Pin : OpenCTT.PER S.Resource) : ThreadSystem Tid S.State where
      step _ s s' := ∃ (i : I) (o : O) (c c' : S.Resource),
        OpenCTT.PER.Mem Pin c ∧ S.transfer s i c o c' s'

theorem oneRequest_thread_stable {Tid I O P Q : Type}
      {S : Server I O P Q} {Inv : S.State → Prop}
      {Pin : OpenCTT.PER S.Resource} {Qout : OpenCTT.PER (O × S.Resource)}
      (hrule : OneRequestRule S Inv Pin Qout) (t : Tid) :
      Stable Inv ((serverSystem S Pin).step t) := by
  intro s s' hs hstep
  rcases hstep with ⟨i, o, c, c', hmem, htrans⟩
  exact (hrule.successor_closed hs hmem htrans).1

theorem oneRequest_interference_stable {Tid I O P Q : Type}
      {S : Server I O P Q} {Inv : S.State → Prop}
      {Pin : OpenCTT.PER S.Resource} {Qout : OpenCTT.PER (O × S.Resource)}
      (hrule : OneRequestRule S Inv Pin Qout) (t : Tid) :
      Stable Inv (otherSteps (serverSystem S Pin) t) := by
  exact stable_other_of_steps (serverSystem S Pin)
    (fun t' => oneRequest_thread_stable hrule t') t

theorem oneRequest_interference_star_stable
      {Tid I O P Q : Type} {S : Server I O P Q} {Inv : S.State → Prop}
      {Pin : OpenCTT.PER S.Resource} {Qout : OpenCTT.PER (O × S.Resource)}
      (hrule : OneRequestRule S Inv Pin Qout) (t : Tid) :
      Stable Inv (Star (otherSteps (serverSystem S Pin) t)) := by
  exact stable_star (oneRequest_interference_stable hrule t)

theorem boundaryRun_invariant {I O P Q : Type} {S : Server I O P Q}
      {Inv : S.State → Prop} {Pin : OpenCTT.PER S.Resource}
      {Qout : OpenCTT.PER (O × S.Resource)}
      (hrule : OneRequestRule S Inv Pin Qout)
      {b b' : BoundaryState S} {h : List I}
      (hrun : BoundaryRun S b h b')
      (hinv : Inv b.state) (hadmit : OpenCTT.PER.Mem Pin b.owned) :
      Inv b'.state := by
  refine BoundaryRun.rec (S := S)
    (motive := fun (a : BoundaryState S) (l : List I) (c : BoundaryState S)
      (_ : BoundaryRun S a l c) =>
      Inv a.state → OpenCTT.PER.Mem Pin a.owned → Inv c.state)
    (fun x hx _ => hx)
    ?_ hrun hinv hadmit
  intro a b0 c0 i o rest hstep htail ih hinv hadmit
  rcases hstep with ⟨htrans, _⟩
  obtain ⟨hinv1, hadmit1⟩ := hrule.successor_closed hinv hadmit htrans
  exact ih hinv1 hadmit1

private theorem star_eq_of_same {T : Type} {p p' : T}
    (h : Star (fun a b : T => b = a) p p') : p' = p := by
  refine Star.rec (motive := fun a b _ => b = a) ?_ ?_ h
  · intro x
    rfl
  · intro a b c hrel _ ih
    exact ih.trans hrel

def serverQueue {Tid I O P Q : Type} (S : Server I O P Q)
      (Inv : S.State → Prop) (Pin : OpenCTT.PER S.Resource)
      (x₀ : S.State × S.Resource) : SharedQueue Tid I O where
      seq := S.toMachine
      init := x₀
      Inv := fun x => Inv x.1 ∧ OpenCTT.PER.Mem Pin x.2
      Private := S.State × S.Resource × I
      PInv := fun p => Inv p.1 ∧ OpenCTT.PER.Mem Pin p.2.1
      protocol :=
        { «open» := fun _ x i p => p = (x.1, x.2, i)
          body := fun p p' => p' = p
          restore := fun _ p o x' =>
            S.transfer p.1 p.2.2 p.2.1 o x'.2 x'.1 }

theorem serverQueue_valid {Tid I O P Q : Type} {S : Server I O P Q}
      {Inv : S.State → Prop} {Pin : OpenCTT.PER S.Resource}
      {Qout : OpenCTT.PER (O × S.Resource)}
      (hrule : OneRequestRule S Inv Pin Qout)
      (x₀ : S.State × S.Resource)
      (hx₀ : Inv x₀.1 ∧ OpenCTT.PER.Mem Pin x₀.2) :
      (serverQueue (Tid := Tid) S Inv Pin x₀).Valid := by
  unfold SharedQueue.Valid
  refine ⟨hx₀, ?_, ?_⟩
  · unfold OpenProtocol.Valid
    refine ⟨?_, ?_, ?_⟩
    · intro t x i p hs hopen
      change p = (x.1, x.2, i) at hopen
      subst hopen
      exact hs
    · intro p p' hp hbody
      change p' = p at hbody
      subst hbody
      exact hp
    · intro t p o x' hp hrestore
      change S.transfer p.1 p.2.2 p.2.1 o x'.2 x'.1 at hrestore
      exact hrule.successor_closed hp.1 hp.2 hrestore
  · intro t s s' i p p' o hopen hbody hrestore
    change p = (s.1, s.2, i) at hopen
    change Star (fun a b : S.State × S.Resource × I => b = a) p p' at hbody
    change S.transfer p'.1 p'.2.2 p'.2.1 o s'.2 s'.1 at hrestore
    subst hopen
    have hp' : p' = (s.1, s.2, i) := star_eq_of_same hbody
    subst hp'
    exact hrestore

theorem serverQueue_interference_stable {Tid I O P Q : Type}
      {S : Server I O P Q} {Inv : S.State → Prop}
      {Pin : OpenCTT.PER S.Resource} {Qout : OpenCTT.PER (O × S.Resource)}
      (hrule : OneRequestRule S Inv Pin Qout)
      (x₀ : S.State × S.Resource)
      (hx₀ : Inv x₀.1 ∧ OpenCTT.PER.Mem Pin x₀.2) (t : Tid) :
      Stable (serverQueue (Tid := Tid) S Inv Pin x₀).Inv
        (otherSteps (queueSystem (serverQueue (Tid := Tid) S Inv Pin x₀)) t) := by
  exact queue_interference_stable (serverQueue (Tid := Tid) S Inv Pin x₀)
    (serverQueue_valid hrule x₀ hx₀) t

end Concurrency
end OpenCTT
