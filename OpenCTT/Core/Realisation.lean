/-
Realisation models, the heterogeneous relation `Same`, and the induced partial
equivalence relation on language-tagged programs.
-/

namespace OpenCTT

/-- A language model at a carrier `V` of abstract behaviours.

`Prog` is the type of programs of the language. A program may realise at most
one behaviour, and may realise none at this carrier. The uniqueness field is
what makes `Same` an equivalence relation on the supported programs. -/
structure Model (V : Type) where
  Prog : Type
  realises : Prog → V → Prop
  unique : ∀ {p : Prog} {a b : V}, realises p a → realises p b → a = b

/-- Two programs from possibly different models realise a common behaviour. -/
def Same {V : Type} (L M : Model V) (p : L.Prog) (q : M.Prog) : Prop :=
  ∃ a : V, L.realises p a ∧ M.realises q a

/-- A behaviour is supported by a model if some program realises it. -/
def Supports {V : Type} (L : Model V) (a : V) : Prop :=
  ∃ p : L.Prog, L.realises p a

/-- A program is supported if it realises some behaviour. -/
def ProgramSupported {V : Type} (L : Model V) (p : L.Prog) : Prop :=
  ∃ a : V, L.realises p a

/-- Fixing a realisation of `p`, `Same` against another model is just
realisation of that same behaviour. -/
theorem same_iff_realises {V : Type} {L M : Model V} {p : L.Prog} {q : M.Prog}
    {a : V} (hp : L.realises p a) :
    Same L M p q ↔ M.realises q a := by
  constructor
  · rintro ⟨b, hpb, hqb⟩
    have hba : b = a := L.unique hpb hp
    rw [hba] at hqb
    exact hqb
  · intro hq
    exact ⟨a, hp, hq⟩

theorem same_symm {V : Type} {L M : Model V} {p : L.Prog} {q : M.Prog}
    (h : Same L M p q) : Same M L q p := by
  rcases h with ⟨a, hp, hq⟩
  exact ⟨a, hq, hp⟩

theorem same_trans {V : Type} {L M N : Model V} {p : L.Prog} {q : M.Prog}
    {r : N.Prog} (h₁ : Same L M p q) (h₂ : Same M N q r) :
    Same L N p r := by
  rcases h₁ with ⟨a, hp, hq⟩
  rcases h₂ with ⟨b, hq', hr⟩
  have hab : a = b := M.unique hq hq'
  rw [← hab] at hr
  exact ⟨a, hp, hr⟩

theorem same_self_iff_programSupported {V : Type} (L : Model V) (p : L.Prog) :
    Same L L p p ↔ ProgramSupported L p := by
  constructor
  · rintro ⟨a, hp, _⟩
    exact ⟨a, hp⟩
  · rintro ⟨a, hp⟩
    exact ⟨a, hp, hp⟩

/-- A partial equivalence relation on a type: symmetric and transitive, not
necessarily reflexive. -/
structure PER (α : Type) where
  rel : α → α → Prop
  symm : ∀ {x y : α}, rel x y → rel y x
  trans : ∀ {x y z : α}, rel x y → rel y z → rel x z

namespace PER

/-- Membership in the domain of a PER. -/
def Mem {α : Type} (R : PER α) (x : α) : Prop := R.rel x x

end PER

/-- Programs from an arbitrary family of languages, tagged by their language. -/
def Tagged {V Lang : Type} (L : Lang → Model V) : Type :=
  Sigma (fun ℓ : Lang => (L ℓ).Prog)

/-- The heterogeneous `Same` relation on tagged programs. -/
def taggedRel {V Lang : Type} (L : Lang → Model V) (x y : Tagged L) : Prop :=
  ∃ a : V, (L x.1).realises x.2 a ∧ (L y.1).realises y.2 a

theorem taggedRel_iff_same {V Lang : Type} {L : Lang → Model V}
    (x y : Tagged L) :
    taggedRel L x y ↔ Same (L x.1) (L y.1) x.2 y.2 :=
  Iff.rfl

/-- The PER on tagged programs induced by `Same` and uniqueness. -/
def taggedPER {V Lang : Type} (L : Lang → Model V) : PER (Tagged L) where
  rel := taggedRel L
  symm := by
    intro x y h
    exact same_symm h
  trans := by
    intro x y z h₁ h₂
    exact same_trans h₁ h₂

/-- Membership in the PER domain is precisely support of the underlying
program in its language. -/
theorem taggedPER_mem_iff {V Lang : Type} {L : Lang → Model V} {x : Tagged L} :
    PER.Mem (taggedPER L) x ↔ ProgramSupported (L x.1) x.2 := by
  constructor
  · rintro ⟨a, hx, _⟩
    exact ⟨a, hx⟩
  · rintro ⟨a, hx⟩
    exact ⟨a, hx, hx⟩

/-- The domain at a language `L ℓ` consists exactly of its supported programs. -/
theorem taggedPER_mem_at_iff {V Lang : Type} {L : Lang → Model V}
    (ℓ : Lang) (p : (L ℓ).Prog) :
    PER.Mem (taggedPER L) ⟨ℓ, p⟩ ↔ ProgramSupported (L ℓ) p :=
  taggedPER_mem_iff

/-- Supported tagged programs: the domain of the tagged PER. -/
def TaggedAdmitted {V Lang : Type} (L : Lang → Model V) : Type :=
  {x : Tagged L // PER.Mem (taggedPER L) x}

/-- The relation of the tagged PER restricted to its domain. -/
def taggedQuotRel {V Lang : Type} (L : Lang → Model V) :
    TaggedAdmitted L → TaggedAdmitted L → Prop :=
  fun x y => (taggedPER L).rel x.1 y.1

/-- The quotient of the tagged PER's domain. -/
def TaggedQuotient {V Lang : Type} (L : Lang → Model V) : Type :=
  Quot (taggedQuotRel L)

/-- The unique behaviour of an admitted tagged program. -/
noncomputable def admittedBehaviour {V Lang : Type} {L : Lang → Model V}
    (x : TaggedAdmitted L) : V :=
  Classical.choose (taggedPER_mem_iff.mp x.2)

theorem admittedBehaviour_spec {V Lang : Type} {L : Lang → Model V}
    (x : TaggedAdmitted L) :
    (L x.1.1).realises x.1.2 (admittedBehaviour x) := by
  unfold admittedBehaviour
  exact Classical.choose_spec (taggedPER_mem_iff.mp x.2)

theorem admittedBehaviour_eq_of_rel {V Lang : Type} {L : Lang → Model V}
    {x y : TaggedAdmitted L}
    (h : (taggedPER L).rel x.1 y.1) :
    admittedBehaviour x = admittedBehaviour y := by
  rcases h with ⟨a, hxa, hya⟩
  have hx := admittedBehaviour_spec x
  have hy := admittedBehaviour_spec y
  have hx_eq : admittedBehaviour x = a := (L x.1.1).unique hx hxa
  have hy_eq : admittedBehaviour y = a := (L y.1.1).unique hy hya
  exact hx_eq.trans hy_eq.symm

/-- The quotient of the domain embeds into the carrier of behaviours. -/
noncomputable def taggedQuotientToCarrier {V Lang : Type} {L : Lang → Model V}
    (q : TaggedQuotient L) : V :=
  Quot.lift (fun x : TaggedAdmitted L => admittedBehaviour x)
    (fun _ _ h => admittedBehaviour_eq_of_rel h) q

theorem taggedQuotientToCarrier_mk {V Lang : Type} {L : Lang → Model V}
    (x : TaggedAdmitted L) :
    taggedQuotientToCarrier (Quot.mk (taggedQuotRel L) x) = admittedBehaviour x :=
  rfl

theorem taggedQuotientToCarrier_injective {V Lang : Type} {L : Lang → Model V} :
    Function.Injective (taggedQuotientToCarrier (L := L)) := by
  intro q₁ q₂ h
  revert h
  refine Quot.ind
    (β := fun q => taggedQuotientToCarrier q = taggedQuotientToCarrier q₂ → q = q₂) ?_ q₁
  intro x
  refine Quot.ind
    (β := fun q => taggedQuotientToCarrier (Quot.mk (taggedQuotRel L) x) =
      taggedQuotientToCarrier q → Quot.mk (taggedQuotRel L) x = q) ?_ q₂
  intro y hxy
  have hbeh : admittedBehaviour x = admittedBehaviour y := hxy
  apply Quot.sound
  have hx := admittedBehaviour_spec x
  have hy := admittedBehaviour_spec y
  rw [← hbeh] at hy
  exact ⟨admittedBehaviour x, hx, hy⟩

theorem exists_tagged_realises_of_quotient {V Lang : Type} {L : Lang → Model V}
    (q : TaggedQuotient L) :
    ∃ x : Tagged L, (L x.1).realises x.2 (taggedQuotientToCarrier q) := by
  refine Quot.ind
    (β := fun q => ∃ x : Tagged L, (L x.1).realises x.2 (taggedQuotientToCarrier q)) ?_ q
  intro xa
  exact ⟨xa.1, admittedBehaviour_spec xa⟩

theorem exists_quotient_of_tagged_realises {V Lang : Type} {L : Lang → Model V}
    {a : V} (h : ∃ x : Tagged L, (L x.1).realises x.2 a) :
    ∃ q : TaggedQuotient L, taggedQuotientToCarrier q = a := by
  rcases h with ⟨x, hx⟩
  have hmem : PER.Mem (taggedPER L) x :=
    (taggedPER_mem_iff (L := L) (x := x)).mpr ⟨a, hx⟩
  let xa : TaggedAdmitted L := ⟨x, hmem⟩
  refine ⟨Quot.mk (taggedQuotRel L) xa, ?_⟩
  change admittedBehaviour xa = a
  exact (L x.1).unique (admittedBehaviour_spec xa) hx

/-- The image of the embedding is exactly the union of the language supports. -/
theorem mem_range_iff {V Lang : Type} {L : Lang → Model V} (a : V) :
    (∃ q : TaggedQuotient L, taggedQuotientToCarrier q = a) ↔
      ∃ x : Tagged L, (L x.1).realises x.2 a := by
  constructor
  · rintro ⟨q, rfl⟩
    exact exists_tagged_realises_of_quotient q
  · intro h
    exact exists_quotient_of_tagged_realises h

theorem taggedSupports_iff {V Lang : Type} {L : Lang → Model V} {a : V} :
    (∃ x : Tagged L, (L x.1).realises x.2 a) ↔
      ∃ ℓ : Lang, Supports (L ℓ) a := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x.1, x.2, hx⟩
  · rintro ⟨ℓ, p, hp⟩
    exact ⟨⟨ℓ, p⟩, hp⟩

theorem mem_range_iff_exists_supports {V Lang : Type} {L : Lang → Model V} (a : V) :
    (∃ q : TaggedQuotient L, taggedQuotientToCarrier q = a) ↔
      ∃ ℓ : Lang, Supports (L ℓ) a :=
  (mem_range_iff (L := L) a).trans (taggedSupports_iff (L := L) (a := a))

/- Negative control: without uniqueness for the middle program, transitivity of
`Same` fails. A contract admitting both values cannot serve as the unique
realised behaviour; satisfaction of such a contract is a separate judgement. -/
namespace UniquenessFailure

/-- A relation without the uniqueness requirement, used only for the control. -/
structure NonFunctionalModel (V : Type) where
  Prog : Type
  realises : Prog → V → Prop

def weakSame {V : Type} (L M : NonFunctionalModel V) (p : L.Prog) (q : M.Prog) : Prop :=
  ∃ a : V, L.realises p a ∧ M.realises q a

def leftModel : NonFunctionalModel Bool where
  Prog := Unit
  realises _ b := b = false

def middleModel : NonFunctionalModel Bool where
  Prog := Unit
  realises _ b := b = false ∨ b = true

def rightModel : NonFunctionalModel Bool where
  Prog := Unit
  realises _ b := b = true

theorem middle_realises_false : middleModel.realises () false :=
  Or.inl rfl

theorem middle_realises_true : middleModel.realises () true :=
  Or.inr rfl

theorem middle_not_unique :
    ¬ ∀ {p : middleModel.Prog} {a b : Bool},
        middleModel.realises p a → middleModel.realises p b → a = b := by
  intro h
  have heq : false = true := h middle_realises_false middle_realises_true
  cases heq

theorem weakSame_left_middle : weakSame leftModel middleModel () () :=
  ⟨false, rfl, Or.inl rfl⟩

theorem weakSame_middle_right : weakSame middleModel rightModel () () :=
  ⟨true, Or.inr rfl, rfl⟩

theorem not_weakSame_left_right : ¬ weakSame leftModel rightModel () () := by
  rintro ⟨a, ha, hb⟩
  have h : false = true := ha.symm.trans hb
  cases h

theorem weakSame_transitivity_fails :
    weakSame leftModel middleModel () () ∧
      weakSame middleModel rightModel () () ∧
      ¬ weakSame leftModel rightModel () () :=
  ⟨weakSame_left_middle, weakSame_middle_right, not_weakSame_left_right⟩

end UniquenessFailure

end OpenCTT
