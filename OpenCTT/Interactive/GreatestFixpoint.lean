/-
Greatest fixed points of monotone `Prop`-valued predicate transformers.

The greatest fixed point is the union of all post-fixed predicates. This
representations makes unfolding and coinduction direct consequences of
monotonicity and of the definition itself.
-/

namespace OpenCTT
namespace Interactive

universe u

/-- Monotonicity of a predicate transformer on `α → Prop`. -/
def PredMono {α : Type u} (F : (α → Prop) → α → Prop) : Prop :=
  ∀ R S : α → Prop, (∀ x, R x → S x) → ∀ x, F R x → F S x

/-- A predicate is post-fixed for `F` when `R ⊆ F R`. -/
def PostFixed {α : Type u} (F : (α → Prop) → α → Prop)
    (R : α → Prop) : Prop :=
  ∀ x, R x → F R x

/-- Greatest fixed point of `F`: the union of all post-fixed predicates. -/
def gfp {α : Type u} (F : (α → Prop) → α → Prop) (x : α) : Prop :=
  ∃ R : α → Prop, PostFixed F R ∧ R x

/-- Coinduction: every post-fixed predicate is contained in `gfp F`. -/
theorem gfp_coind {α : Type u} {F : (α → Prop) → α → Prop}
    {R : α → Prop} (hR : PostFixed F R) {x : α} (hx : R x) :
    gfp F x :=
  ⟨R, hR, hx⟩

/-- `gfp F` is post-fixed: it is contained in `F (gfp F)`. -/
theorem gfp_postfixed {α : Type u} {F : (α → Prop) → α → Prop}
    (hmono : PredMono F) : ∀ x, gfp F x → F (gfp F) x := by
  rintro x ⟨R, hR, hx⟩
  exact hmono R (gfp F) (fun y hy => ⟨R, hR, hy⟩) x (hR x hx)

/-- `gfp F` is pre-fixed: it contains `F (gfp F)`. -/
theorem gfp_prefixed {α : Type u} {F : (α → Prop) → α → Prop}
    (hmono : PredMono F) : ∀ x, F (gfp F) x → gfp F x := by
  intro x hx
  refine ⟨F (gfp F), ?_, hx⟩
  intro y hy
  exact hmono (gfp F) (F (gfp F)) (fun z hz => gfp_postfixed hmono z hz) y hy

/-- Unfolding of the greatest fixed point. -/
theorem gfp_unfold {α : Type u} {F : (α → Prop) → α → Prop}
    (hmono : PredMono F) (x : α) :
    gfp F x ↔ F (gfp F) x :=
  ⟨gfp_postfixed hmono x, gfp_prefixed hmono x⟩

/-- The greatest fixed point is monotone in the transformer. -/
theorem gfp_mono {α : Type u} {F G : (α → Prop) → α → Prop}
    (hFG : ∀ R x, F R x → G R x) {x : α} (hx : gfp F x) : gfp G x := by
  rcases hx with ⟨R, hR, hRx⟩
  exact ⟨R, fun y hy => hFG R y (hR y hy), hRx⟩

end Interactive
end OpenCTT
