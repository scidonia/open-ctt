import OpenCTT.Core.Realisation

namespace OpenCTT

/-- Relational composition: there exists an actual intermediate witness. -/
def RelComp {α β γ : Type} (R : α → β → Prop) (S : β → γ → Prop)
    (x : α) (z : γ) : Prop :=
  ∃ y : β, R x y ∧ S y z

/-- Composition of `Same` relations through an intermediate language. -/
def SameComp {V : Type} (L M N : Model V) (p : L.Prog) (r : N.Prog) : Prop :=
  RelComp (Same L M) (Same M N) p r

/-- Exact coverage: a composite factorisation exists exactly when the endpoints
share a behaviour supported by the middle language. -/
theorem sameComp_iff {V : Type} (C Z L : Model V) (p : C.Prog) (r : L.Prog) :
    SameComp C Z L p r ↔
      ∃ a : V, C.realises p a ∧ L.realises r a ∧ Supports Z a := by
  constructor
  · rintro ⟨q, hCZ, hZL⟩
    rcases hCZ with ⟨a, hpa, hqa⟩
    rcases hZL with ⟨b, hqb, hrb⟩
    have hab : a = b := Z.unique hqa hqb
    rw [← hab] at hrb
    exact ⟨a, hpa, hrb, q, hqa⟩
  · rintro ⟨a, hpa, hra, q, hqa⟩
    exact ⟨q, ⟨a, hpa, hqa⟩, ⟨a, hqa, hra⟩⟩

/-- The support condition: every behaviour shared by the endpoints is supported
by the middle language. -/
def SupportCoverage {V : Type} (C Z L : Model V) : Prop :=
  ∀ a : V, Supports C a → Supports L a → Supports Z a

/-- The composite relation equals the direct relation pointwise exactly when
the middle language covers the intersection of the endpoint supports. -/
theorem sameComp_eq_iff_supportCoverage {V : Type} (C Z L : Model V) :
    (∀ (p : C.Prog) (r : L.Prog), SameComp C Z L p r ↔ Same C L p r) ↔
      SupportCoverage C Z L := by
  constructor
  · intro h a hp hr
    rcases hp with ⟨p, hpa⟩
    rcases hr with ⟨r, hra⟩
    have hdirect : Same C L p r := ⟨a, hpa, hra⟩
    have hcomp : SameComp C Z L p r := (h p r).mpr hdirect
    rcases (sameComp_iff C Z L p r).mp hcomp with ⟨b, hpb, _hrb, hZb⟩
    have hba : b = a := C.unique hpb hpa
    rw [hba] at hZb
    exact hZb
  · intro h p r
    constructor
    · intro hcomp
      rcases (sameComp_iff C Z L p r).mp hcomp with ⟨a, hpa, hra, _⟩
      exact ⟨a, hpa, hra⟩
    · intro hdirect
      rcases hdirect with ⟨a, hpa, hra⟩
      have hZa : Supports Z a := h a ⟨p, hpa⟩ ⟨r, hra⟩
      exact (sameComp_iff C Z L p r).mpr ⟨a, hpa, hra, hZa⟩

/-- Support inclusion: the preorder on models at a fixed carrier. -/
def SupportsSubset {V : Type} (L M : Model V) : Prop :=
  ∀ {a : V}, Supports L a → Supports M a

infix:50 " ⪯ " => SupportsSubset

theorem supportsSubset_refl {V : Type} (L : Model V) : L ⪯ L := by
  intro a ha
  exact ha

theorem supportsSubset_trans {V : Type} {L M N : Model V}
    (h₁ : L ⪯ M) (h₂ : M ⪯ N) : L ⪯ N := by
  intro a ha
  exact h₂ (h₁ ha)

/-- Supported programs of a model. -/
def AdmittedProg {V : Type} (L : Model V) : Type :=
  {p : L.Prog // ProgramSupported L p}

/-- A total compiler on admitted programs that preserves realised behaviour. -/
def TotalCompilerPreserves {V : Type} (L M : Model V)
    (comp : AdmittedProg L → M.Prog) : Prop :=
  ∀ (p : AdmittedProg L) (a : V), L.realises p.1 a → M.realises (comp p) a

/-- A total behaviour-preserving compiler constructively gives support inclusion. -/
theorem supportsSubset_of_totalCompiler {V : Type} {L M : Model V}
    {comp : AdmittedProg L → M.Prog} (h : TotalCompilerPreserves L M comp) :
    L ⪯ M := by
  intro a ha
  rcases ha with ⟨p, hp⟩
  let pa : AdmittedProg L := ⟨p, ⟨a, hp⟩⟩
  exact ⟨comp pa, h pa a hp⟩

/-- A partial compiler, as a partial function on source programs. -/
def PartialCompilerPreserves {V : Type} (L M : Model V)
    (comp : L.Prog → Option M.Prog) : Prop :=
  ∀ (p : L.Prog) (q : M.Prog) (a : V),
    comp p = some q → L.realises p a → M.realises q a

/-- Behaviours on which a partial compiler succeeds on some source program. -/
def SuccessfulImage {V : Type} (L M : Model V)
    (comp : L.Prog → Option M.Prog) (a : V) : Prop :=
  ∃ p : L.Prog, L.realises p a ∧ ∃ q : M.Prog, comp p = some q

/-- A partial compiler proves the support inclusion only on its successful
source image. -/
theorem supports_of_partialCompiler {V : Type} {L M : Model V}
    {comp : L.Prog → Option M.Prog} (h : PartialCompilerPreserves L M comp)
    {a : V} (ha : SuccessfulImage L M comp a) :
    Supports M a := by
  rcases ha with ⟨p, hp, q, hq⟩
  exact ⟨q, h p q a hq hp⟩

/-- A sound validator supplies individual witnesses of realised behaviours. -/
def ValidatorSound {V : Type} (L M : Model V)
    (check : L.Prog → M.Prog → Prop) : Prop :=
  ∀ {p : L.Prog} {q : M.Prog} {a : V}, check p q → L.realises p a → M.realises q a

theorem supports_of_validator {V : Type} {L M : Model V}
    {check : L.Prog → M.Prog → Prop} (h : ValidatorSound L M check)
    {p : L.Prog} {q : M.Prog} {a : V} (hc : check p q) (hp : L.realises p a) :
    Supports M a :=
  ⟨q, h hc hp⟩

/-- Equality of support sets, obtained from two directed inclusions. -/
def SupportsEqual {V : Type} (L M : Model V) : Prop := L ⪯ M ∧ M ⪯ L

/- Two behaviours; the middle language implements only `keep`. -/
namespace KeepClear

inductive Behaviour where
  | keep
  | clear

open Behaviour

/-- A model implementing every behaviour of the carrier. -/
def fullModel : Model Behaviour where
  Prog := Behaviour
  realises p a := p = a
  unique h₁ h₂ := h₁.symm.trans h₂

/-- A model implementing only `keep`. -/
def keepOnlyModel : Model Behaviour where
  Prog := Unit
  realises _ a := a = keep
  unique h₁ h₂ := h₁.trans h₂.symm

abbrev cModel : Model Behaviour := fullModel
abbrev zigModel : Model Behaviour := keepOnlyModel
abbrev llvmModel : Model Behaviour := fullModel

theorem supports_full_keep : Supports fullModel keep := ⟨keep, rfl⟩

theorem supports_full_clear : Supports fullModel clear := ⟨clear, rfl⟩

theorem supports_keepOnly_keep : Supports keepOnlyModel keep := ⟨(), rfl⟩

theorem not_supports_keepOnly_clear : ¬ Supports keepOnlyModel clear := by
  rintro ⟨p, hp⟩
  cases hp

theorem clear_endpoints_same : Same cModel llvmModel clear clear :=
  ⟨clear, rfl, rfl⟩

theorem no_zig_witness_for_clear :
    ¬ ∃ q : zigModel.Prog,
        Same cModel zigModel clear q ∧ Same zigModel llvmModel q clear := by
  rintro ⟨q, ⟨a, hca, hza⟩, ⟨b, hzb, _hlb⟩⟩
  have hab : a = b := zigModel.unique hza hzb
  have hclear_keep : clear = keep := hca.trans (hab.trans hzb)
  cases hclear_keep

theorem completed_triangles_commute :
    ∀ (p : cModel.Prog) (q : zigModel.Prog) (r : llvmModel.Prog),
      Same cModel zigModel p q → Same zigModel llvmModel q r →
        Same cModel llvmModel p r := by
  intro p q r hpq hqr
  exact same_trans hpq hqr

theorem zig_factorisation_fails :
    ¬ ∀ (p : cModel.Prog) (r : llvmModel.Prog),
      SameComp cModel zigModel llvmModel p r ↔ Same cModel llvmModel p r := by
  intro h
  have hcomp : SameComp cModel zigModel llvmModel clear clear :=
    (h clear clear).mpr clear_endpoints_same
  exact no_zig_witness_for_clear hcomp

theorem zig_supportCoverage_fails :
    ¬ SupportCoverage cModel zigModel llvmModel := by
  intro h
  exact not_supports_keepOnly_clear (h clear supports_full_clear supports_full_clear)

/-- The three language tags of the counterexample. -/
inductive Tag where
  | c
  | zig
  | llvm

/-- Before extension: `Zig` implements only `keep`. -/
def beforeExtension : Tag → Model Behaviour
  | Tag.c => fullModel
  | Tag.zig => keepOnlyModel
  | Tag.llvm => fullModel

/-- Extending the `Zig` language itself with `clear` keeps the same tag. -/
def zigExtended : Tag → Model Behaviour
  | Tag.c => fullModel
  | Tag.zig => fullModel
  | Tag.llvm => fullModel

theorem zigExtended_supportCoverage :
    SupportCoverage (zigExtended Tag.c) (zigExtended Tag.zig) (zigExtended Tag.llvm) := by
  intro a _ _
  exact ⟨a, rfl⟩

theorem zigExtended_factorisation :
    ∀ (p : (zigExtended Tag.c).Prog) (r : (zigExtended Tag.llvm).Prog),
      SameComp (zigExtended Tag.c) (zigExtended Tag.zig) (zigExtended Tag.llvm) p r ↔
        Same (zigExtended Tag.c) (zigExtended Tag.llvm) p r :=
  (sameComp_eq_iff_supportCoverage
    (zigExtended Tag.c) (zigExtended Tag.zig) (zigExtended Tag.llvm)).mpr
    zigExtended_supportCoverage

theorem zigExtended_supports_clear :
    Supports (zigExtended Tag.zig) clear :=
  ⟨clear, rfl⟩

/-- Adding a fresh language tag with `clear` leaves the old `Zig` tag unchanged. -/
def freshExtension : Tag ⊕ Unit → Model Behaviour
  | Sum.inl Tag.c => fullModel
  | Sum.inl Tag.zig => keepOnlyModel
  | Sum.inl Tag.llvm => fullModel
  | Sum.inr () => fullModel

theorem freshExtension_fresh_supports_clear :
    Supports (freshExtension (Sum.inr ())) clear :=
  ⟨clear, rfl⟩

theorem freshExtension_oldZig_not_supports_clear :
    ¬ Supports (freshExtension (Sum.inl Tag.zig)) clear :=
  not_supports_keepOnly_clear

theorem freshTag_supportCoverage :
    SupportCoverage (freshExtension (Sum.inl Tag.c))
      (freshExtension (Sum.inr ())) (freshExtension (Sum.inl Tag.llvm)) := by
  intro a _ _
  exact ⟨a, rfl⟩

theorem freshExtension_oldZig_factorisation_fails :
    ¬ ∀ (p : (freshExtension (Sum.inl Tag.c)).Prog)
        (r : (freshExtension (Sum.inl Tag.llvm)).Prog),
      SameComp (freshExtension (Sum.inl Tag.c))
        (freshExtension (Sum.inl Tag.zig))
        (freshExtension (Sum.inl Tag.llvm)) p r ↔
        Same (freshExtension (Sum.inl Tag.c))
          (freshExtension (Sum.inl Tag.llvm)) p r := by
  intro h
  have hcomp : SameComp (freshExtension (Sum.inl Tag.c))
      (freshExtension (Sum.inl Tag.zig))
      (freshExtension (Sum.inl Tag.llvm)) clear clear :=
    (h clear clear).mpr clear_endpoints_same
  exact no_zig_witness_for_clear hcomp

end KeepClear

end OpenCTT
