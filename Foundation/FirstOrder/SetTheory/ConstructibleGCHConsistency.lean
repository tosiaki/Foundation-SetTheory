module

public import Foundation.FirstOrder.SetTheory.ConstructibleGCH

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- External relative consistency: from a model obtained by completeness for
ZF, its constructible class supplies a model of ZFC and GCH simultaneously. -/
theorem consistent_zfcgch_of_consistent_zf (hZF : Entailment.Consistent 𝗭𝗙) :
    Entailment.Consistent 𝗭𝗙𝗖𝗚𝗖𝗛 := by
  apply consistent_of_native_set_model_transfer hZF
  intro V _ _ hV
  letI : V ⊧ₘ* 𝗭 := models_of_subtheory hV
  letI : (Constructible V) ⊧ₘ* 𝗭𝗙𝗖𝗚𝗖𝗛 := constructible_modelsZFCGCH
  exact consistent_of_model 𝗭𝗙𝗖𝗚𝗖𝗛 (Constructible V)

theorem consistent_zf_iff_zfcgch :
    Entailment.Consistent 𝗭𝗙 ↔ Entailment.Consistent 𝗭𝗙𝗖𝗚𝗖𝗛 :=
  ⟨consistent_zfcgch_of_consistent_zf, fun h ↦
    (h.of_le (inferInstanceAs (𝗭𝗙𝗖 ⪯ 𝗭𝗙𝗖𝗚𝗖𝗛))).of_le inferInstance⟩

theorem zfgch_subset_zfcgch : 𝗭𝗙𝗚𝗖𝗛 ⊆ 𝗭𝗙𝗖𝗚𝗖𝗛 :=
  Set.union_subset_union_left _ Set.subset_union_left

/-- GCH can be adjoined to ZF without adjoining Choice as an axiom. -/
theorem consistent_zf_iff_zfgch :
    Entailment.Consistent 𝗭𝗙 ↔ Entailment.Consistent 𝗭𝗙𝗚𝗖𝗛 :=
  ⟨fun h ↦ (consistent_zfcgch_of_consistent_zf h).of_le
    (Entailment.WeakerThan.ofSubset zfgch_subset_zfcgch), fun h ↦ h.of_le inferInstance⟩

/-- Relative consistency in the usual ZFC formulation. -/
theorem consistent_zfc_iff_zfcgch :
    Entailment.Consistent 𝗭𝗙𝗖 ↔ Entailment.Consistent 𝗭𝗙𝗖𝗚𝗖𝗛 :=
  consistent_zf_iff_zfc.symm.trans consistent_zf_iff_zfcgch

end LO.FirstOrder.SetTheory
