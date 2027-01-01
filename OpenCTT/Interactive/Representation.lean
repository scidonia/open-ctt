/-
Representation independence for requests and responses up to PERs.

Requests and responses are quotiented through the admitted domain of a PER.
A quotient-valued behaviour is realised when every finite history of admitted
representatives succeeds and replies in the behaviour's class. Representative
independence is proved for histories and inputs, and coinductive membership is
characterised by response existence together with input/history extensionality.
-/

import OpenCTT.Interactive.Machine
import OpenCTT.Interactive.Behaviour
import OpenCTT.Interactive.Bisimulation
import OpenCTT.Interactive.Model
import OpenCTT.Core.Realisation

namespace OpenCTT
namespace Interactive

variable {I O : Type}

/-- Admitted representatives of a PER on `I`. -/
abbrev PERAdmitted (RI : OpenCTT.PER I) :=
  {i : I // OpenCTT.PER.Mem RI i}

/-- The equivalence relation of admitted representatives. -/
def admittedSetoid (RI : OpenCTT.PER I) : Setoid (PERAdmitted RI) where
  r x y := RI.rel x.1 y.1
  iseqv := ⟨fun x => x.2, fun h => RI.symm h, fun h₁ h₂ => RI.trans h₁ h₂⟩

/-- The admitted quotient carrier of a request/response PER. -/
abbrev PERQuot (R : OpenCTT.PER I) := Quotient (admittedSetoid R)

/-- The quotient class of an admitted element. -/
def perClass (R : OpenCTT.PER I) (x : I) (hx : OpenCTT.PER.Mem R x) : PERQuot R :=
  Quotient.mk (admittedSetoid R) ⟨x, hx⟩

/-- Two admitted representatives have the same quotient class exactly when
they are related by the PER. -/
theorem perClass_eq_iff {R : OpenCTT.PER I} {x y : I}
    {hx : OpenCTT.PER.Mem R x} {hy : OpenCTT.PER.Mem R y} :
    perClass R x hx = perClass R y hy ↔ R.rel x y := by
  constructor
  · intro h
    exact Quotient.exact h
  · intro h
    exact Quotient.sound h

theorem per_rel_mem_left {R : OpenCTT.PER I} {x y : I} (h : R.rel x y) :
    OpenCTT.PER.Mem R x :=
  R.trans h (R.symm h)

theorem per_rel_mem_right {R : OpenCTT.PER I} {x y : I} (h : R.rel x y) :
    OpenCTT.PER.Mem R y :=
  R.trans (R.symm h) h

/-- Two histories are representative-related when their elements are pointwise
related by the request PER. -/
inductive HistoryRelated (RI : OpenCTT.PER I) :
    List (PERAdmitted RI) → List (PERAdmitted RI) → Prop
  | nil : HistoryRelated RI [] []
  | cons {a b : PERAdmitted RI} {h₁ h₂ : List (PERAdmitted RI)}
      : RI.rel a.1 b.1 → HistoryRelated RI h₁ h₂ →
        HistoryRelated RI (a :: h₁) (b :: h₂)

theorem historyRelated_refl (RI : OpenCTT.PER I) (h : List (PERAdmitted RI)) :
    HistoryRelated RI h h := by
  induction h with
  | nil => exact HistoryRelated.nil
  | cons a rest ih => exact HistoryRelated.cons a.2 ih

theorem historyRelated_append {RI : OpenCTT.PER I}
    {h₁ h₂ : List (PERAdmitted RI)} {a b : PERAdmitted RI}
    (hh : HistoryRelated RI h₁ h₂) (hrel : RI.rel a.1 b.1) :
    HistoryRelated RI (h₁ ++ [a]) (h₂ ++ [b]) := by
  induction hh with
  | nil => exact HistoryRelated.cons hrel HistoryRelated.nil
  | cons hhead htail ih => exact HistoryRelated.cons hhead ih

/-- The quotient history of a list of admitted requests. -/
def quotientList (RI : OpenCTT.PER I)
    (h : List (PERAdmitted RI)) : List (PERQuot RI) :=
  h.map (fun x => Quotient.mk (admittedSetoid RI) x)

theorem quotientList_eq_of_historyRelated {RI : OpenCTT.PER I}
    {h₁ h₂ : List (PERAdmitted RI)} (hh : HistoryRelated RI h₁ h₂) :
    quotientList RI h₁ = quotientList RI h₂ := by
  induction hh with
  | nil => rfl
  | cons hrel htail ih =>
      have hq : Quotient.mk (admittedSetoid RI) _ =
          Quotient.mk (admittedSetoid RI) _ :=
        Quotient.sound (s := admittedSetoid RI) hrel
      simp only [quotientList, List.map_cons] at ih ⊢
      rw [hq, ih]

/-- Quotient-valued realisation over all admitted representatives. -/
def RealisesPER (M : Machine I O) (RI : OpenCTT.PER I) (RO : OpenCTT.PER O)
    (s : M.State) (σ : Behaviour (PERQuot RI) (PERQuot RO)) : Prop :=
  ∀ (h : List (PERAdmitted RI)) (i : PERAdmitted RI),
    ∃ (o : O) (ho : OpenCTT.PER.Mem RO o),
      LastReply M s (h.map Subtype.val) i.1 o ∧
        perClass RO o ho = σ (quotientList RI h) (Quotient.mk (admittedSetoid RI) i)

/-- Representative independence: changing history representatives and the last
request to related admitted representatives leaves the response class related by
the response PER. -/
theorem realisesPER_representative_independent {M : Machine I O}
    {RI : OpenCTT.PER I} {RO : OpenCTT.PER O} {s : M.State}
    {σ : Behaviour (PERQuot RI) (PERQuot RO)}
    (hσ : RealisesPER M RI RO s σ)
    {h₁ h₂ : List (PERAdmitted RI)} (hh : HistoryRelated RI h₁ h₂)
    {i₁ i₂ : PERAdmitted RI} (hi : RI.rel i₁.1 i₂.1)
    {o₁ o₂ : O} (ho₁ : OpenCTT.PER.Mem RO o₁) (ho₂ : OpenCTT.PER.Mem RO o₂)
    (hr₁ : LastReply M s (h₁.map Subtype.val) i₁.1 o₁)
    (hr₂ : LastReply M s (h₂.map Subtype.val) i₂.1 o₂) :
    RO.rel o₁ o₂ := by
  rcases hσ h₁ i₁ with ⟨o₁', ho₁', hr₁', hclass₁⟩
  rcases hσ h₂ i₂ with ⟨o₂', ho₂', hr₂', hclass₂⟩
  have he₁ : o₁' = o₁ := lastReply_det hr₁' hr₁
  have he₂ : o₂' = o₂ := lastReply_det hr₂' hr₂
  have hlist : quotientList RI h₁ = quotientList RI h₂ :=
    quotientList_eq_of_historyRelated hh
  have hq : Quotient.mk (admittedSetoid RI) i₁ =
      Quotient.mk (admittedSetoid RI) i₂ :=
    Quotient.sound hi
  have hcl : perClass RO o₁' ho₁' = perClass RO o₂' ho₂' := by
    rw [hclass₁, hclass₂, hlist, hq]
  have hrel : RO.rel o₁' o₂' := (perClass_eq_iff).mp hcl
  rw [he₁, he₂] at hrel
  exact hrel

/-- Special case: same history, equivalent request representatives. -/
theorem realisesPER_input_independent {M : Machine I O}
    {RI : OpenCTT.PER I} {RO : OpenCTT.PER O} {s : M.State}
    {σ : Behaviour (PERQuot RI) (PERQuot RO)}
    (hσ : RealisesPER M RI RO s σ)
    (h : List (PERAdmitted RI)) {i₁ i₂ : PERAdmitted RI}
    (hi : RI.rel i₁.1 i₂.1) {o₁ o₂ : O}
    (ho₁ : OpenCTT.PER.Mem RO o₁) (ho₂ : OpenCTT.PER.Mem RO o₂)
    (hr₁ : LastReply M s (h.map Subtype.val) i₁.1 o₁)
    (hr₂ : LastReply M s (h.map Subtype.val) i₂.1 o₂) :
    RO.rel o₁ o₂ :=
  realisesPER_representative_independent hσ (historyRelated_refl RI h) hi ho₁ ho₂ hr₁ hr₂

/-- Coinductive PER-bisimulation: every pair of equivalent request
representatives in two machines yields response representatives related by the
response PER and bisimilar successors. -/
def PERBisimTransformer (M₁ M₂ : Machine I O)
    (RI : OpenCTT.PER I) (RO : OpenCTT.PER O) :
    ((M₁.State × M₂.State) → Prop) → (M₁.State × M₂.State) → Prop :=
  fun R p => ∀ i₁ i₂ : I, RI.rel i₁ i₂ →
    ∃ o₁ o₂ : O, RO.rel o₁ o₂ ∧
      ∃ s' : M₁.State, ∃ t' : M₂.State,
        M₁.step p.1 i₁ o₁ s' ∧ M₂.step p.2 i₂ o₂ t' ∧ R (s', t')

/-- Coinductive equality modulo request and response PERs. -/
def PERBisim (M₁ M₂ : Machine I O)
    (RI : OpenCTT.PER I) (RO : OpenCTT.PER O)
    (s : M₁.State) (t : M₂.State) : Prop :=
  gfp (PERBisimTransformer M₁ M₂ RI RO) (s, t)

theorem perBisimTransformer_mono (M₁ M₂ : Machine I O)
    (RI : OpenCTT.PER I) (RO : OpenCTT.PER O) :
    PredMono (PERBisimTransformer M₁ M₂ RI RO) := by
  intro R S hRS p hp i₁ i₂ hrel
  rcases hp i₁ i₂ hrel with ⟨o₁, o₂, hRO, s', t', hstep₁, hstep₂, hR⟩
  exact ⟨o₁, o₂, hRO, s', t', hstep₁, hstep₂, hRS (s', t') hR⟩

theorem perBisim_unfold (M₁ M₂ : Machine I O)
    (RI : OpenCTT.PER I) (RO : OpenCTT.PER O)
    (s : M₁.State) (t : M₂.State) :
    PERBisim M₁ M₂ RI RO s t ↔
      ∀ i₁ i₂ : I, RI.rel i₁ i₂ →
        ∃ o₁ o₂ : O, RO.rel o₁ o₂ ∧
          ∃ s' : M₁.State, ∃ t' : M₂.State,
            M₁.step s i₁ o₁ s' ∧ M₂.step t i₂ o₂ t' ∧
              PERBisim M₁ M₂ RI RO s' t' := by
  constructor
  · intro h i₁ i₂ hrel
    exact gfp_postfixed (perBisimTransformer_mono M₁ M₂ RI RO) (s, t) h i₁ i₂ hrel
  · intro h
    exact gfp_prefixed (perBisimTransformer_mono M₁ M₂ RI RO) (s, t) h

theorem perBisim_coind (M₁ M₂ : Machine I O)
    (RI : OpenCTT.PER I) (RO : OpenCTT.PER O)
    {R : M₁.State → M₂.State → Prop}
    (hR : ∀ s t, R s t →
      ∀ i₁ i₂ : I, RI.rel i₁ i₂ →
        ∃ o₁ o₂ : O, RO.rel o₁ o₂ ∧
          ∃ s' : M₁.State, ∃ t' : M₂.State,
            M₁.step s i₁ o₁ s' ∧ M₂.step t i₂ o₂ t' ∧ R s' t')
    {s : M₁.State} {t : M₂.State} (hst : R s t) :
    PERBisim M₁ M₂ RI RO s t :=
  gfp_coind (F := PERBisimTransformer M₁ M₂ RI RO)
    (R := fun p => R p.1 p.2) (fun p hp => hR p.1 p.2 hp) hst

/-- Symmetry modulo PERs. -/
theorem perBisim_symm (M₁ M₂ : Machine I O)
    (RI : OpenCTT.PER I) (RO : OpenCTT.PER O)
    {s : M₁.State} {t : M₂.State} (h : PERBisim M₁ M₂ RI RO s t) :
    PERBisim M₂ M₁ RI RO t s := by
  refine perBisim_coind (M₁ := M₂) (M₂ := M₁) (RI := RI) (RO := RO)
    (R := fun u v => PERBisim M₁ M₂ RI RO v u) ?_ h
  intro u v huv i₁ i₂ hrel
  rcases (perBisim_unfold M₁ M₂ RI RO v u).mp huv i₂ i₁ (RI.symm hrel) with
    ⟨o₂, o₁, hRO, s₂, s₁, hstep₂, hstep₁, hnext⟩
  exact ⟨o₁, o₂, RO.symm hRO, s₁, s₂, hstep₁, hstep₂, hnext⟩

/-- Transitivity modulo PERs, identifying the two middle transitions by
determinism. -/
theorem perBisim_trans {M₁ M₂ M₃ : Machine I O}
    (RI : OpenCTT.PER I) (RO : OpenCTT.PER O)
    {s : M₁.State} {t : M₂.State} {u : M₃.State}
    (h₁ : PERBisim M₁ M₂ RI RO s t) (h₂ : PERBisim M₂ M₃ RI RO t u) :
    PERBisim M₁ M₃ RI RO s u := by
  refine perBisim_coind (M₁ := M₁) (M₂ := M₃) (RI := RI) (RO := RO)
    (R := fun x z => ∃ y : M₂.State,
      PERBisim M₁ M₂ RI RO x y ∧ PERBisim M₂ M₃ RI RO y z) ?_
    (s := s) (t := u) ⟨t, h₁, h₂⟩
  intro x z hrel i₁ i₂ hRI
  rcases hrel with ⟨y, hxy, hyz⟩
  rcases (perBisim_unfold M₁ M₂ RI RO x y).mp hxy i₁ i₂ hRI with
    ⟨o₁, o₂, hRO₁, x', y', hxstep, hystep₁, hxy'⟩
  rcases (perBisim_unfold M₂ M₃ RI RO y z).mp hyz i₂ i₂
      (per_rel_mem_right hRI) with
    ⟨o₂', o₃, hRO₂, y'', z', hystep₂, hzstep, hyz'⟩
  obtain ⟨ho, hyeq⟩ := M₂.deterministic hystep₁ hystep₂
  rw [ho] at hRO₁
  rw [hyeq] at hxy'
  exact ⟨o₁, o₃, RO.trans hRO₁ hRO₂, x', z', hxstep, hzstep, y'', hxy', hyz'⟩

/-- Extend a run by one final step. -/
theorem runTo_snoc {M : Machine I O} :
    ∀ {s x : M.State} {h : List I} {i : I} {o : O} {x' : M.State},
      RunTo M s h x → M.step x i o x' → RunTo M s (h ++ [i]) x'
  | _, _, [], _, _, _, RunTo.nil _, hstep =>
      RunTo.cons hstep (RunTo.nil _)
  | _, _, _ :: _, _, _, _, RunTo.cons hfirst htail, hstep =>
      RunTo.cons hfirst (runTo_snoc htail hstep)

/-- Existence and representative independence of responses. -/
def PERResponds (M : Machine I O) (RI : OpenCTT.PER I) (RO : OpenCTT.PER O)
    (s : M.State) : Prop :=
  ∀ (h : List (PERAdmitted RI)) (i : PERAdmitted RI),
    ∃ (o : O) (ho : OpenCTT.PER.Mem RO o),
      LastReply M s (h.map Subtype.val) i.1 o

/-- Input and history extensionality of replies. -/
def PERExtensional (M : Machine I O) (RI : OpenCTT.PER I) (RO : OpenCTT.PER O)
    (s : M.State) : Prop :=
  ∀ (h₁ h₂ : List (PERAdmitted RI)) (i₁ i₂ : PERAdmitted RI) (o₁ o₂ : O),
    HistoryRelated RI h₁ h₂ → RI.rel i₁.1 i₂.1 →
    OpenCTT.PER.Mem RO o₁ → OpenCTT.PER.Mem RO o₂ →
    LastReply M s (h₁.map Subtype.val) i₁.1 o₁ →
    LastReply M s (h₂.map Subtype.val) i₂.1 o₂ →
    RO.rel o₁ o₂

/-- Membership condition for a PER machine state: every finite admitted history
answers every admitted request, and replies agree across representative-related
histories and inputs. -/
def PERResponsive (M : Machine I O) (RI : OpenCTT.PER I) (RO : OpenCTT.PER O)
    (s : M.State) : Prop :=
  PERResponds M RI RO s ∧ PERExtensional M RI RO s

/-- Along representative-related histories, PER-bisimilar states reach
PER-bisimilar successors. -/
theorem perBisim_runTo_exists (M₁ M₂ : Machine I O)
    (RI : OpenCTT.PER I) (RO : OpenCTT.PER O) :
    ∀ {h₁ h₂ : List (PERAdmitted RI)} {s : M₁.State} {t : M₂.State},
      HistoryRelated RI h₁ h₂ → PERBisim M₁ M₂ RI RO s t →
      ∃ s' t', RunTo M₁ s (h₁.map Subtype.val) s' ∧
        RunTo M₂ t (h₂.map Subtype.val) t' ∧
        PERBisim M₁ M₂ RI RO s' t'
  | [], [], s, t, HistoryRelated.nil, hb =>
      ⟨s, t, RunTo.nil s, RunTo.nil t, hb⟩
  | _ :: _, _ :: _, s, t, HistoryRelated.cons hrel hrest, hb => by
      rcases (perBisim_unfold M₁ M₂ RI RO s t).mp hb _ _ hrel with
        ⟨o₁, o₂, hRO, s', t', hstep₁, hstep₂, hb'⟩
      rcases perBisim_runTo_exists M₁ M₂ RI RO hrest hb' with
        ⟨sf, tf, hr₁, hr₂, hbf⟩
      exact ⟨sf, tf, RunTo.cons hstep₁ hr₁, RunTo.cons hstep₂ hr₂, hbf⟩

/-- PER membership: self-bisimulation modulo PERs is exactly response
existence plus input/history extensionality on every finite admitted history. -/
theorem perBisim_self_iff_perResponsive (M : Machine I O)
    (RI : OpenCTT.PER I) (RO : OpenCTT.PER O) (s : M.State) :
    PERBisim M M RI RO s s ↔ PERResponsive M RI RO s := by
  constructor
  · intro hb
    constructor
    · intro h i
      rcases perBisim_runTo_exists M M RI RO (historyRelated_refl RI h) hb with
        ⟨s', t', hr₁, _, hb'⟩
      rcases (perBisim_unfold M M RI RO s' t').mp hb' i.1 i.1 i.2 with
        ⟨o₁, _, hRO, s'', _, hstep₁, _, _⟩
      refine ⟨o₁, per_rel_mem_left hRO, ?_⟩
      exact ⟨s', s'', hr₁, hstep₁⟩
    · intro h₁ h₂ i₁ i₂ o₁ o₂ hh hrel ho₁ ho₂ hr₁ hr₂
      rcases perBisim_runTo_exists M M RI RO hh hb with
        ⟨s', t', hr₁', hr₂', hb'⟩
      rcases hr₁ with ⟨p₁, p₁', hrun₁, hstep₁⟩
      rcases hr₂ with ⟨p₂, p₂', hrun₂, hstep₂⟩
      have hs' : p₁ = s' := runTo_det hrun₁ hr₁'
      have ht' : p₂ = t' := runTo_det hrun₂ hr₂'
      rw [hs'] at hstep₁
      rw [ht'] at hstep₂
      rcases (perBisim_unfold M M RI RO s' t').mp hb' i₁.1 i₂.1 hrel with
        ⟨o₁', o₂', hRO, s₁', t₁', hstep₁', hstep₂', _⟩
      have he₁ : o₁' = o₁ := (M.deterministic hstep₁' hstep₁).1
      have he₂ : o₂' = o₂ := (M.deterministic hstep₂' hstep₂).1
      rw [he₁, he₂] at hRO
      exact hRO
  · rintro ⟨hrespond, hext⟩
    refine perBisim_coind (M₁ := M) (M₂ := M) (RI := RI) (RO := RO)
      (R := fun x y => ∃ h₁ h₂ : List (PERAdmitted RI),
        HistoryRelated RI h₁ h₂ ∧
          RunTo M s (h₁.map Subtype.val) x ∧
          RunTo M s (h₂.map Subtype.val) y) ?_
      (s := s) (t := s) ⟨[], [], HistoryRelated.nil, RunTo.nil s, RunTo.nil s⟩
    intro x y hrel i₁ i₂ hRI
    rcases hrel with ⟨h₁, h₂, hh, hr₁, hr₂⟩
    let ia : PERAdmitted RI := ⟨i₁, per_rel_mem_left hRI⟩
    let ib : PERAdmitted RI := ⟨i₂, per_rel_mem_right hRI⟩
    rcases hrespond h₁ ia with ⟨o₁, ho₁, hlast₁⟩
    rcases hrespond h₂ ib with ⟨o₂, ho₂, hlast₂⟩
    have hRO : RO.rel o₁ o₂ :=
      hext h₁ h₂ ia ib o₁ o₂ hh hRI ho₁ ho₂ hlast₁ hlast₂
    rcases hlast₁ with ⟨x_pre, x', hxrun, hxstep⟩
    rcases hlast₂ with ⟨y_pre, y', hyrun, hystep⟩
    have hxeq : x_pre = x := runTo_det hxrun hr₁
    have hyeq : y_pre = y := runTo_det hyrun hr₂
    rw [hxeq] at hxstep
    rw [hyeq] at hystep
    refine ⟨o₁, o₂, hRO, x', y', hxstep, hystep, ?_⟩
    have hrun₁' := runTo_snoc hr₁ hxstep
    have hrun₂' := runTo_snoc hr₂ hystep
    refine ⟨h₁ ++ [ia], h₂ ++ [ib], historyRelated_append hh hRI, ?_, ?_⟩
    · simpa [List.map_append] using hrun₁'
    · simpa [List.map_append] using hrun₂'

/-- A realised quotient behaviour satisfies the PER membership condition. -/
theorem realisesPER_implies_perResponsive {M : Machine I O}
    {RI : OpenCTT.PER I} {RO : OpenCTT.PER O} {s : M.State}
    {σ : Behaviour (PERQuot RI) (PERQuot RO)}
    (hσ : RealisesPER M RI RO s σ) :
    PERResponsive M RI RO s := by
  constructor
  · intro h i
    rcases hσ h i with ⟨o, ho, hlast, _⟩
    exact ⟨o, ho, hlast⟩
  · intro h₁ h₂ i₁ i₂ o₁ o₂ hh hrel ho₁ ho₂ hr₁ hr₂
    exact realisesPER_representative_independent hσ hh hrel ho₁ ho₂ hr₁ hr₂

theorem realisesPER_implies_perBisim_self {M : Machine I O}
    {RI : OpenCTT.PER I} {RO : OpenCTT.PER O} {s : M.State}
    {σ : Behaviour (PERQuot RI) (PERQuot RO)}
    (hσ : RealisesPER M RI RO s σ) :
    PERBisim M M RI RO s s :=
  (perBisim_self_iff_perResponsive M RI RO s).mpr
    (realisesPER_implies_perResponsive hσ)

private noncomputable def admittedOut (RI : OpenCTT.PER I) (q : PERQuot RI) :
    PERAdmitted RI :=
  Classical.choose (Quotient.exists_rep q)

private theorem admittedOut_spec (RI : OpenCTT.PER I) (q : PERQuot RI) :
    Quotient.mk (admittedSetoid RI) (admittedOut RI q) = q :=
  Classical.choose_spec (Quotient.exists_rep q)

private theorem quotientList_map_out (RI : OpenCTT.PER I) :
    ∀ (hs : List (PERQuot RI)),
      quotientList RI (hs.map (admittedOut RI)) = hs
  | [] => rfl
  | q :: qs => by
      have hhead : Quotient.mk (admittedSetoid RI) (admittedOut RI q) = q :=
        admittedOut_spec RI q
      change Quotient.mk (admittedSetoid RI) (admittedOut RI q) ::
        quotientList RI (qs.map (admittedOut RI)) = q :: qs
      rw [hhead, quotientList_map_out RI qs]

private theorem historyRelated_of_quotientList_eq {RI : OpenCTT.PER I} :
    ∀ {h₁ h₂ : List (PERAdmitted RI)},
      quotientList RI h₁ = quotientList RI h₂ → HistoryRelated RI h₁ h₂
  | [], [], _ => HistoryRelated.nil
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: rest, b :: rest', h => by
      simp only [quotientList, List.map_cons] at h
      injection h with hhead htail
      exact HistoryRelated.cons (Quotient.exact hhead)
        (historyRelated_of_quotientList_eq htail)

private noncomputable def responsiveBehaviour {M : Machine I O}
    {RI : OpenCTT.PER I} {RO : OpenCTT.PER O} {s : M.State}
    (hrespond : PERResponds M RI RO s) :
    Behaviour (PERQuot RI) (PERQuot RO) :=
  fun qh qi =>
    let h : List (PERAdmitted RI) := qh.map (admittedOut RI)
    let i : PERAdmitted RI := admittedOut RI qi
    let o : O := Classical.choose (hrespond h i)
    let ho : OpenCTT.PER.Mem RO o :=
      Classical.choose (Classical.choose_spec (hrespond h i))
    perClass RO o ho

private theorem responsiveBehaviour_eq_of_lastReply {M : Machine I O}
    {RI : OpenCTT.PER I} {RO : OpenCTT.PER O} {s : M.State}
    (hrespond : PERResponds M RI RO s)
    (hext : PERExtensional M RI RO s)
    (h : List (PERAdmitted RI)) (i : PERAdmitted RI)
    (o : O) (ho : OpenCTT.PER.Mem RO o)
    (hr : LastReply M s (h.map Subtype.val) i.1 o) :
    perClass RO o ho =
      responsiveBehaviour hrespond (quotientList RI h)
        (Quotient.mk (admittedSetoid RI) i) := by
  let h' : List (PERAdmitted RI) :=
    (quotientList RI h).map (admittedOut RI)
  let i' : PERAdmitted RI :=
    admittedOut RI (Quotient.mk (admittedSetoid RI) i)
  let o' : O := Classical.choose (hrespond h' i')
  have ho' : OpenCTT.PER.Mem RO o' :=
    Classical.choose (Classical.choose_spec (hrespond h' i'))
  have hr' : LastReply M s (h'.map Subtype.val) i'.1 o' :=
    Classical.choose_spec (Classical.choose_spec (hrespond h' i'))
  have hhist : HistoryRelated RI h h' :=
    historyRelated_of_quotientList_eq
      (quotientList_map_out RI (quotientList RI h)).symm
  have hirel : RI.rel i.1 i'.1 := by
    have hq : Quotient.mk (admittedSetoid RI) i' =
        Quotient.mk (admittedSetoid RI) i :=
      admittedOut_spec RI (Quotient.mk (admittedSetoid RI) i)
    exact RI.symm (Quotient.exact hq)
  have hRO : RO.rel o o' :=
    hext h h' i i' o o' hhist hirel ho ho' hr hr'
  have hclass : perClass RO o ho = perClass RO o' ho' :=
    perClass_eq_iff.mpr hRO
  have hsigma : responsiveBehaviour hrespond (quotientList RI h)
      (Quotient.mk (admittedSetoid RI) i) = perClass RO o' ho' := by
    unfold responsiveBehaviour
    rfl
  exact hclass.trans hsigma.symm

/-- PER responsiveness is equivalent to the existence of a realised
quotient-valued behaviour. -/
theorem perResponsive_iff_exists_realisesPER {M : Machine I O}
    {RI : OpenCTT.PER I} {RO : OpenCTT.PER O} (s : M.State) :
    PERResponsive M RI RO s ↔
      ∃ σ : Behaviour (PERQuot RI) (PERQuot RO),
        RealisesPER M RI RO s σ := by
  constructor
  · rintro ⟨hrespond, hext⟩
    refine ⟨responsiveBehaviour hrespond, ?_⟩
    intro h i
    rcases hrespond h i with ⟨o, ho, hr⟩
    exact ⟨o, ho, hr,
      responsiveBehaviour_eq_of_lastReply hrespond hext h i o ho hr⟩
  · rintro ⟨σ, hσ⟩
    exact realisesPER_implies_perResponsive hσ

/-- PER self-bisimilarity is equivalent to the existence of a realised
quotient-valued behaviour. -/
theorem perBisim_self_iff_exists_realisesPER (M : Machine I O)
    (RI : OpenCTT.PER I) (RO : OpenCTT.PER O) (s : M.State) :
    PERBisim M M RI RO s s ↔
      ∃ σ : Behaviour (PERQuot RI) (PERQuot RO),
        RealisesPER M RI RO s σ :=
  (perBisim_self_iff_perResponsive M RI RO s).trans
    (perResponsive_iff_exists_realisesPER (M := M) (RI := RI) (RO := RO) s)

end Interactive
end OpenCTT
