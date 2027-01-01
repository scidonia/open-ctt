import OpenCTT.Resources.Server
import OpenCTT.Resources.Client
import OpenCTT.Interactive.Machine
import OpenCTT.Interactive.Behaviour
import OpenCTT.Interactive.Model
import OpenCTT.Core.Realisation

namespace OpenCTT
namespace Resources

open OpenCTT.Interactive

structure QueueRep (α : Type) where
  front : List α
  back : List α

def QueueRep.empty (α : Type) : QueueRep α :=
  { front := [], back := [] }

def QueueRep.toList {α : Type} (q : QueueRep α) : List α :=
  q.front ++ q.back.reverse

def QueueRep.push {α : Type} (q : QueueRep α) (v : α) : QueueRep α :=
  { q with back := v :: q.back }

theorem QueueRep.toList_empty (α : Type) :
    QueueRep.toList (QueueRep.empty α) = [] := by
  simp [QueueRep.toList, QueueRep.empty]

theorem QueueRep.toList_push {α : Type} (q : QueueRep α) (v : α) :
    QueueRep.toList (QueueRep.push q v) = QueueRep.toList q ++ [v] := by
  unfold QueueRep.toList QueueRep.push
  rw [List.reverse_cons, List.append_assoc]

theorem QueueRep.toList_push_length {α : Type} (q : QueueRep α) (v : α) :
    (QueueRep.toList (QueueRep.push q v)).length = (QueueRep.toList q).length + 1 := by
  rw [QueueRep.toList_push]
  simp [List.length_append]

theorem third_replacement {I O P Q₁ Q₂ : Type}
    (S₁ : Server I O P Q₁) (S₂ : Server I O P Q₂)
    {b₁ : BoundaryState S₁} {b₂ : BoundaryState S₂}
    {σ : Behaviour I O}
    (h₁ : Realises S₁.toMachine (b₁.state, b₁.owned) σ)
    (h₂ : Realises S₂.toMachine (b₂.state, b₂.owned) σ) :
    OpenCTT.Same (machineModel S₁.toMachine) (machineModel S₂.toMachine)
      (b₁.state, b₁.owned) (b₂.state, b₂.owned) := by
  exact client_replacement h₁ h₂

end Resources
end OpenCTT
