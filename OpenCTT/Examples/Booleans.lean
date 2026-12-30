import OpenCTT.Core.Extension
import OpenCTT.Core.Support

namespace OpenCTT
namespace Booleans

/-- The old language at `Bool`: it can produce only `false`. -/
def oldBoolModel : Model Bool where
  Prog := Unit
  realises _ b := b = false
  unique h₁ h₂ := h₁.trans h₂.symm

/-- A fresh language that can produce `true` as well. -/
def freshBoolModel : Model Bool where
  Prog := Bool
  realises p b := p = b
  unique h₁ h₂ := h₁.symm.trans h₂

theorem oldBool_supports_false : Supports oldBoolModel false :=
  ⟨(), rfl⟩

theorem not_oldBool_supports_true : ¬ Supports oldBoolModel true := by
  rintro ⟨p, hp⟩
  cases hp

theorem freshBool_supports_true : Supports freshBoolModel true :=
  ⟨true, rfl⟩

theorem freshBool_supports_false : Supports freshBoolModel false :=
  ⟨false, rfl⟩

def idFun : Bool → Bool := fun b => b

def constFalseFun : Bool → Bool := fun _ => false

theorem idFun_ne_constFalseFun : idFun ≠ constFalseFun := by
  intro h
  have htrue : idFun true = constFalseFun true := congrFun h true
  cases htrue

/-- Agreement on a set of observable inputs. -/
def AgreeOn (P : Bool → Prop) (f g : Bool → Bool) : Prop :=
  ∀ b : Bool, P b → f b = g b

/-- The old language can supply only `false` as an input. -/
def oldProducible : Bool → Prop := fun b => b = false

/-- After adding a language producing `true`, both inputs are producible. -/
def newProducible : Bool → Prop := fun _ => True

theorem old_agree_id_constFalse :
    AgreeOn oldProducible idFun constFalseFun := by
  intro b hb
  rw [hb]
  rfl

theorem new_not_agree_id_constFalse :
    ¬ AgreeOn newProducible idFun constFalseFun := by
  intro h
  have htrue : idFun true = constFalseFun true := h true trivial
  cases htrue

/-- The trap: defining function equality by agreement only on currently
producible inputs is not conservative under extending the language family. -/
theorem observation_on_producible_inputs_not_conservative :
    AgreeOn oldProducible idFun constFalseFun ∧
      ¬ AgreeOn newProducible idFun constFalseFun :=
  ⟨old_agree_id_constFalse, new_not_agree_id_constFalse⟩

theorem agreeOn_all_iff_eq (f g : Bool → Bool) :
    AgreeOn (fun _ => True) f g ↔ f = g := by
  constructor
  · intro h
    funext b
    exact h b trivial
  · intro h b _
    exact congrFun h b

theorem fixed_domain_separates_id_constFalse :
    ¬ AgreeOn (fun _ => True) idFun constFalseFun := by
  intro h
  exact idFun_ne_constFalseFun ((agreeOn_all_iff_eq idFun constFalseFun).mp h)

/-- The old language at the function type `Bool → Bool`: because it can produce
only `false`, the only implementable total function is the constant-false one. -/
def oldFunModel : Model (Bool → Bool) where
  Prog := Unit
  realises _ f := f = constFalseFun
  unique h₁ h₂ := h₁.trans h₂.symm

/-- The fresh language implements functions over the fixed input domain `Bool`. -/
def freshFunModel : Model (Bool → Bool) where
  Prog := Bool → Bool
  realises p f := p = f
  unique h₁ h₂ := h₁.symm.trans h₂

theorem oldFun_supports_constFalse : Supports oldFunModel constFalseFun :=
  ⟨(), rfl⟩

theorem not_oldFun_supports_id : ¬ Supports oldFunModel idFun := by
  rintro ⟨p, hp⟩
  exact idFun_ne_constFalseFun hp

theorem freshFun_supports_id : Supports freshFunModel idFun :=
  ⟨idFun, rfl⟩

theorem freshFun_supports_constFalse : Supports freshFunModel constFalseFun :=
  ⟨constFalseFun, rfl⟩

/-- The old language's explicit restricted interface: only `false` inputs are
required, and the implementation must return `false` on each of them. -/
def OldInput : Type := {b : Bool // b = false}

def oldRestrictedFunModel : Model (OldInput → Bool) where
  Prog := Unit
  realises _ f := ∀ x : OldInput, f x = false
  unique h₁ h₂ := by
    funext x
    exact (h₁ x).trans (h₂ x).symm

def restrictedIdentity : OldInput → Bool := fun x => x.1

theorem oldRestricted_supports_identity :
    Supports oldRestrictedFunModel restrictedIdentity :=
  ⟨(), fun x => x.2⟩

/-- The old family at the function type and the fresh language that extends it. -/
def oldFunctionFamily : Unit → Model (Bool → Bool) := fun _ => oldFunModel

def freshFunctionLanguage : Unit → Model (Bool → Bool) := fun _ => freshFunModel

theorem old_fun_relation_preserved (x y : Tagged oldFunctionFamily) :
    taggedRel (extendFamily oldFunctionFamily freshFunctionLanguage)
      (taggedInclusion (E := freshFunctionLanguage) x)
      (taggedInclusion (E := freshFunctionLanguage) y) ↔
      taggedRel oldFunctionFamily x y :=
  taggedRel_extend_iff x y

theorem freshFun_support_grows :
    ¬ TaggedSupport oldFunctionFamily idFun ∧
      TaggedSupport (extendFamily oldFunctionFamily freshFunctionLanguage) idFun := by
  constructor
  · rintro ⟨x, hx⟩
    exact not_oldFun_supports_id ⟨x.2, hx⟩
  · exact taggedSupport_extend_new (E := freshFunctionLanguage) (e := ())
      ⟨idFun, rfl⟩

def oldBoolFamily : Unit → Model Bool := fun _ => oldBoolModel

def freshBoolLanguage : Unit → Model Bool := fun _ => freshBoolModel

theorem bool_support_grows :
    ¬ TaggedSupport oldBoolFamily true ∧
      TaggedSupport (extendFamily oldBoolFamily freshBoolLanguage) true := by
  constructor
  · rintro ⟨x, hx⟩
    exact not_oldBool_supports_true ⟨x.2, hx⟩
  · exact taggedSupport_extend_new (E := freshBoolLanguage) (e := ())
      freshBool_supports_true

end Booleans
end OpenCTT
