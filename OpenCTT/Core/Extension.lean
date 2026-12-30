import OpenCTT.Core.Realisation

namespace OpenCTT

/-- Extend a family of languages by fresh tags, leaving every old model unchanged. -/
def extendFamily {V : Type} {Lang Extra : Type}
    (L : Lang → Model V) (E : Extra → Model V) :
    (Lang ⊕ Extra) → Model V
  | Sum.inl ℓ => L ℓ
  | Sum.inr e => E e

/-- Canonical inclusion of old tagged programs into the extended family. -/
def taggedInclusion {V : Type} {Lang Extra : Type}
    {L : Lang → Model V} {E : Extra → Model V}
    (x : Tagged L) : Tagged (extendFamily L E) :=
  ⟨Sum.inl x.1, x.2⟩

/-- Old tagged-program relation is preserved and reflected by extension. -/
theorem taggedRel_extend_iff {V : Type} {Lang Extra : Type}
    {L : Lang → Model V} {E : Extra → Model V}
    (x y : Tagged L) :
    taggedRel (extendFamily L E) (taggedInclusion (E := E) x)
      (taggedInclusion (E := E) y) ↔
      taggedRel L x y :=
  Iff.rfl

/-- Old membership in the tagged PER is preserved and reflected by extension. -/
theorem taggedPER_mem_inclusion_iff {V : Type} {Lang Extra : Type}
    {L : Lang → Model V} {E : Extra → Model V}
    (x : Tagged L) :
    PER.Mem (taggedPER (extendFamily L E)) (taggedInclusion (E := E) x) ↔
      PER.Mem (taggedPER L) x :=
  taggedRel_extend_iff (L := L) (E := E) x x

/-- Support of an old language is unchanged by adding fresh languages. -/
theorem supports_extend_inl_iff {V : Type} {Lang Extra : Type}
    {L : Lang → Model V} {E : Extra → Model V}
    (ℓ : Lang) (a : V) :
    Supports (extendFamily L E (Sum.inl ℓ)) a ↔ Supports (L ℓ) a :=
  Iff.rfl

/-- Support of an old program is unchanged by adding fresh languages. -/
theorem programSupported_extend_inl_iff {V : Type} {Lang Extra : Type}
    {L : Lang → Model V} {E : Extra → Model V}
    (ℓ : Lang) (p : (L ℓ).Prog) :
    ProgramSupported (extendFamily L E (Sum.inl ℓ)) p ↔
      ProgramSupported (L ℓ) p :=
  Iff.rfl

/-- A behaviour is realised by some tagged program in a language family. -/
def TaggedSupport {V : Type} {Lang : Type} (L : Lang → Model V) (a : V) : Prop :=
  ∃ x : Tagged L, (L x.1).realises x.2 a

/-- Old supported behaviours remain supported after extension. -/
theorem taggedSupport_extend_old {V : Type} {Lang Extra : Type}
    {L : Lang → Model V} {E : Extra → Model V} {a : V}
    (h : TaggedSupport L a) :
    TaggedSupport (extendFamily L E) a := by
  rcases h with ⟨⟨ℓ, p⟩, hp⟩
  exact ⟨⟨Sum.inl ℓ, p⟩, hp⟩

/-- Fresh languages may add behaviours to the global support. -/
theorem taggedSupport_extend_new {V : Type} {Lang Extra : Type}
    {L : Lang → Model V} {E : Extra → Model V}
    {e : Extra} {a : V} (h : Supports (E e) a) :
    TaggedSupport (extendFamily L E) a := by
  rcases h with ⟨p, hp⟩
  exact ⟨⟨Sum.inr e, p⟩, hp⟩

end OpenCTT
