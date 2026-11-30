module

public import Foundation.FirstOrder.SetTheory.ConstructibleWellOrderChoice
public import Foundation.FirstOrder.SetTheory.ConstructibleChoiceConsistency

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Every native ZF model gives an induced constructible ZFC model,
hence external consistency of ZFC. No ambient object-level AC is assumed. -/
theorem consistent_zfc_of_zf_model (V : Type*) [SetStructure V] [Nonempty V]
    [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] : Entailment.Consistent 𝗭𝗙𝗖 :=
  consistent_zfc_of_constructible_modelsZFC V constructible_modelsZFC

/-- External relative consistency of ZFC with ZF, by completeness,
equality normalization, and the canonical constructible class model.
This is not an assertion about an internal arithmetized Con sentence. -/
theorem consistent_zfc_of_consistent_zf (hZF : Entailment.Consistent 𝗭𝗙) :
    Entailment.Consistent 𝗭𝗙𝗖 := by
  apply consistent_zfc_of_consistent_zf_of_constructibleModelsZFC hZF
  intro V _ _ _ _
  exact constructible_modelsZFC

/-- External equiconsistency; the reverse implication is simply passage
to the ZF subtheory. No stronger internal formalizability is claimed. -/
theorem consistent_zf_iff_zfc :
    Entailment.Consistent 𝗭𝗙 ↔ Entailment.Consistent 𝗭𝗙𝗖 :=
  ⟨consistent_zfc_of_consistent_zf,fun h ↦ h.of_le inferInstance⟩

end LO.FirstOrder.SetTheory
