import OpenCTT.Core.Realisation
import ImperativeCTT.Comparison.Factorisation

namespace OpenCTTBridge

open OpenCTT
open ImperativeCTT.Theory
open ImperativeCTT.Comparison

/-- The imperative resource-PER model at a fixed admitted input and output
pair. Its carrier is the type of functions between the quotients of admitted
states and outcomes. -/
def imperativeModel (P : ResourcePER) (Q : OutPER) :
    Model (AdmittedQuot P → AdmittedQuot Q) where
  Prog := Procedure
  realises := Realises P Q
  unique := by
    intro p f g hf hg
    funext a
    exact realises_pointwise_unique hf hg a

/-- `Same` in the imperative model is a common realised function. -/
theorem same_imperative_def {P : ResourcePER} {Q : OutPER}
    {M N : Procedure} :
    Same (imperativeModel P Q) (imperativeModel P Q) M N ↔
      ∃ f : AdmittedQuot P → AdmittedQuot Q,
        Realises P Q M f ∧ Realises P Q N f :=
  Iff.rfl

/-- Agreement with the old procedure equality in both directions. -/
theorem same_imperative_iff_procEq {P : ResourcePER} {Q : OutPER}
    {M N : Procedure} :
    Same (imperativeModel P Q) (imperativeModel P Q) M N ↔ ProcEq P Q M N := by
  constructor
  · rintro ⟨f, hM, hN⟩
    exact procEq_of_common_realises (P := P) (Q := Q) (M := M) (N := N) ⟨hM, hN⟩
  · intro h
    rcases exists_common_realises_of_procEq h with ⟨f, hf⟩
    exact ⟨f, hf.1, hf.2⟩

/-- The old factorisation equivalence recovered through the generic `Same`
and `Model` interface. -/
theorem procEq_iff_exists_common_realises_via_model
    {P : ResourcePER} {Q : OutPER} {M N : Procedure} :
    ProcEq P Q M N ↔
      ∃ f : AdmittedQuot P → AdmittedQuot Q,
        Realises P Q M f ∧ Realises P Q N f := by
  rw [← same_imperative_iff_procEq]
  exact same_imperative_def

/-- Pointwise uniqueness recovered from `Model.unique`. -/
theorem exists_unique_common_realises_of_procEq_via_model
    {P : ResourcePER} {Q : OutPER} {M N : Procedure}
    (h : ProcEq P Q M N) :
    ∃ f : AdmittedQuot P → AdmittedQuot Q,
      CommonRealises P Q M N f ∧
        ∀ g : AdmittedQuot P → AdmittedQuot Q,
          CommonRealises P Q M N g → ∀ a : AdmittedQuot P, g a = f a := by
  have hsame : Same (imperativeModel P Q) (imperativeModel P Q) M N :=
    same_imperative_iff_procEq.mpr h
  rcases hsame with ⟨f, hM, hN⟩
  refine ⟨f, ⟨hM, hN⟩, ?_⟩
  intro g hg a
  have hgf : g = f := (imperativeModel P Q).unique hg.1 hM
  exact congrFun hgf a

/-- On an empty input domain, realisation depends only on well-formedness. -/
theorem realises_imperative_empty_iff {P : ResourcePER} {Q : OutPER}
    (hempty : DomainEmpty P) {M : Procedure}
    (f : AdmittedQuot P → AdmittedQuot Q) :
    Realises P Q M f ↔ WellFormed M := by
  constructor
  · intro h
    exact h.1
  · intro hwf
    refine ⟨hwf, ?_⟩
    intro h hh
    exact False.elim (hempty h hh)

/-- Under an empty domain, all well-formed procedures realise the unique
function out of the empty quotient. Empirical demonstrations therefore require
an inhabited input domain; this case is kept as the vacuous edge case. -/
theorem same_empty_iff_wellFormed {P : ResourcePER} {Q : OutPER}
    (hempty : DomainEmpty P) {M N : Procedure} :
    Same (imperativeModel P Q) (imperativeModel P Q) M N ↔
      WellFormed M ∧ WellFormed N := by
  constructor
  · rintro ⟨f, hM, hN⟩
    exact ⟨(realises_imperative_empty_iff hempty f).mp hM,
      (realises_imperative_empty_iff hempty f).mp hN⟩
  · rintro ⟨hM, hN⟩
    let qempty : AdmittedQuot P → False :=
      admittedQuot_isEmpty_iff_domainEmpty.mpr hempty
    let f : AdmittedQuot P → AdmittedQuot Q := fun a => False.elim (qempty a)
    exact ⟨f, (realises_imperative_empty_iff hempty f).mpr hM,
      (realises_imperative_empty_iff hempty f).mpr hN⟩

/-- Agreement with the old empty-domain equivalence in both directions. -/
theorem procEq_iff_wellFormed_of_empty_domain_via_model
    {P : ResourcePER} {Q : OutPER} {M N : Procedure}
    (hempty : DomainEmpty P) :
    ProcEq P Q M N ↔ WellFormed M ∧ WellFormed N := by
  constructor
  · intro h
    exact (same_empty_iff_wellFormed (P := P) (Q := Q) hempty).mp
      ((same_imperative_iff_procEq (P := P) (Q := Q) (M := M) (N := N)).mpr h)
  · intro h
    exact (same_imperative_iff_procEq (P := P) (Q := Q) (M := M) (N := N)).mp
      ((same_empty_iff_wellFormed (P := P) (Q := Q) hempty).mpr h)

/-- The empty-domain existence result recovered through `Same`. -/
theorem exists_common_realises_of_empty_domain_via_model
    {P : ResourcePER} {Q : OutPER} {M N : Procedure}
    (hempty : DomainEmpty P) (hM : WellFormed M) (hN : WellFormed N) :
    ∃ f : AdmittedQuot P → AdmittedQuot Q, CommonRealises P Q M N f := by
  have hsame : Same (imperativeModel P Q) (imperativeModel P Q) M N :=
    (same_empty_iff_wellFormed (P := P) (Q := Q) hempty).mpr ⟨hM, hN⟩
  rcases hsame with ⟨f, hfM, hfN⟩
  exact ⟨f, ⟨hfM, hfN⟩⟩

end OpenCTTBridge
