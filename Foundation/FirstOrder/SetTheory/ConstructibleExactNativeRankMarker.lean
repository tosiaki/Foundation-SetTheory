module

public import Foundation.FirstOrder.SetTheory.ConstructibleRankMarkerCertificate
public import Foundation.FirstOrder.SetTheory.ConstructibleRankMarkerRecurrence
public import Foundation.FirstOrder.SetTheory.InternalSetRankMarkerName

@[expose] public section
namespace LO.FirstOrder.SetTheory
local notation "L" => Language.setWithRelations RankMarkerSlots

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The old and new marker slots coincide in a completed certificate.
Quantifying the typing proofs here allows ordinary rewriting of the numeral
code without rewriting a dependent derivation. -/
private def ExactMarkerNames (M N : V) : Prop :=
  ∃ (hm : IsInternalSetFormula (∅ : V) (2 : V) M) (hn : IsInternalSetFormula (∅ : V) (1 : V) N),
    InternalSetZFProvable ((nativeSetExpansion (rankMarkerBodies M M N) (rankMarkerBodies_typed hm hm hn)).value
      (rankMarkerAgree rankMarkerPrevious rankMarkerNumeral : SyntacticFormula L))

private theorem certificate_iff_names {R k : V} (hr : IsInternalSetFormula (∅ : V) (4 : V) R) :
    HasRankMarkerCertificate R k ↔ ExactMarkerNames (schematicPredicateStep rankTaggedRank R) (internalSetCodeName k) := by
  have hm := schematicPredicateStep_typed rankTaggedRank hr
  have h := hasRankMarkerCertificate_iff (k := k) hr hm
  exact ⟨fun hc ↦ ⟨hm,internalSetCodeName_formula k,h.mp hc⟩,fun ⟨_,_,hc⟩ ↦ h.mpr hc⟩

theorem hasRankMarkerCertificate_seed {p : V} (hp : IsInternalSetFormula (∅ : V) (4 : V) p) :
    HasRankMarkerCertificate (schematicPredicateStep constructibleRankTaggedSeed p) 0 :=
  (hasRankMarkerCertificate_iff (schematicPredicateStep_typed constructibleRankTaggedSeed hp)
    (schematicPredicateStep_typed rankTaggedRank hp)).mpr
    (nativeRankMarkerAgree_seed hp (schematicPredicateStep_typed rankTaggedRank hp))

theorem HasRankMarkerCertificate.advance {R k : V}
    (h : HasRankMarkerCertificate R k) (hr : IsInternalSetFormula (∅ : V) (4 : V) R) (hk : k ∈ (ω : V)) :
    HasRankMarkerCertificate (schematicPredicateStep constructibleRankTaggedStep R) (succ k) := by
  have hp := schematicPredicateStep_typed rankTaggedRank hr
  have hs := schematicPredicateStep_typed constructibleRankTaggedStep hr
  have hq := schematicPredicateStep_typed rankTaggedRank hs
  have hn := internalSetCodeName_formula k
  have prev := (hasRankMarkerCertificate_iff hr hq).mp h
  have next := nativeRankMarkerCongruence hp hq hn (nativeRankMarkerRecursion_of_step hr hn) prev
  have out := nativeRankMarkerCanonicalSucc hp hq hn next
  rw [certificate_iff_names hs,internalSetCodeName_succ hk]
  exact ⟨hq,hn.succName,out⟩

/-- The canonical name of k and the rank predicate of row k are provably
equivalent, including at nonstandard indices of a model's natural numbers. -/
theorem constructibleRankMarkerIteration_exact {p : V}
    (hp : IsInternalSetFormula (∅ : V) (4 : V) p) :
    ∀ k ∈ (ω : V), HasRankMarkerCertificate (value
      (schematicPredicateIteration constructibleRankTaggedStep (schematicPredicateStep constructibleRankTaggedSeed p)) k) k := by
  let s := schematicPredicateStep constructibleRankTaggedSeed p
  let g := schematicPredicateIteration constructibleRankTaggedStep s
  have hs := schematicPredicateStep_typed constructibleRankTaggedSeed hp
  have hg := schematicPredicateIteration_spec constructibleRankTaggedStep s
  apply naturalNumber_induction (P := fun k : V ↦ HasRankMarkerCertificate (value g k) k)
    (Language.DefinableRel.comp (P := HasRankMarkerCertificate)
      (Language.DefinableFunction₂.comp (F := value) (.const g) (.projection 0)) (.projection 0))
  · simpa only [g,hg.2.2.1] using hasRankMarkerCertificate_seed hp
  · intro k hk ih
    change HasRankMarkerCertificate (value (schematicPredicateIteration constructibleRankTaggedStep s) (succ k)) (succ k)
    rw [hg.2.2.2 k hk]
    exact ih.advance (schematicPredicateIteration_typed _ hs k hk) hk

def constructibleExactNativeRankMarkerSentence : Sentence ℒₛₑₜ :=
  f“∀ p, !IsInternalSetFormula.dfn (!isEmpty) (!((SetCodeExpr.nat 4).name)) p →
    ∀ k ∈ !isω, !rankMarkerCertificateFormula
      (!value.dfn (!(schematicPredicateIteration.dfn constructibleRankTaggedStep)
        (!(schematicPredicateStep.dfn constructibleRankTaggedSeed) p)) k) k”

theorem zf_proves_constructibleExactNativeRankMarker : 𝗭𝗙 ⊢ constructibleExactNativeRankMarkerSentence := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  simp [constructibleExactNativeRankMarkerSentence,models_iff,isEmpty_iff_eq_empty]
  exact fun _ hp ↦ constructibleRankMarkerIteration_exact hp

end LO.FirstOrder.SetTheory
