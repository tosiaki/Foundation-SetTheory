module

public import Foundation.FirstOrder.SetTheory.ConstructibleDiamond

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- External relative consistency: from a model obtained by completeness for
ZF, its constructible class supplies a model of ZFC + ◇. -/
theorem consistent_zfcDiamond_of_consistent_zf (hZF : Entailment.Consistent 𝗭𝗙) :
    Entailment.Consistent ZermeloFraenkelChoiceDiamond := by
  apply consistent_of_native_set_model_transfer hZF
  intro V _ _ hV
  letI : V ⊧ₘ* 𝗭 := models_of_subtheory hV
  letI : (Constructible V) ⊧ₘ* ZermeloFraenkelChoiceDiamond := constructible_modelsZFCDiamond
  exact consistent_of_model ZermeloFraenkelChoiceDiamond (Constructible V)

theorem consistent_zf_iff_zfcDiamond :
    Entailment.Consistent 𝗭𝗙 ↔ Entailment.Consistent ZermeloFraenkelChoiceDiamond :=
  ⟨consistent_zfcDiamond_of_consistent_zf, fun h ↦
    (h.of_le (inferInstanceAs (𝗭𝗙𝗖 ⪯ ZermeloFraenkelChoiceDiamond))).of_le inferInstance⟩

theorem zfDiamond_subset_zfcDiamond :
    ZermeloFraenkelDiamond ⊆ ZermeloFraenkelChoiceDiamond :=
  Set.union_subset_union_left _ Set.subset_union_left

/-- ◇ can be adjoined to ZF without adjoining Choice as an axiom. -/
theorem consistent_zf_iff_zfDiamond :
    Entailment.Consistent 𝗭𝗙 ↔ Entailment.Consistent ZermeloFraenkelDiamond :=
  ⟨fun h ↦ (consistent_zfcDiamond_of_consistent_zf h).of_le
    (Entailment.WeakerThan.ofSubset zfDiamond_subset_zfcDiamond), fun h ↦ h.of_le inferInstance⟩

/-- Relative consistency in the usual ZFC formulation. -/
theorem consistent_zfc_iff_zfcDiamond :
    Entailment.Consistent 𝗭𝗙𝗖 ↔ Entailment.Consistent ZermeloFraenkelChoiceDiamond :=
  consistent_zf_iff_zfc.symm.trans consistent_zf_iff_zfcDiamond

end LO.FirstOrder.SetTheory
