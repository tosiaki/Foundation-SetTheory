module

public import Foundation.FirstOrder.SetTheory.InternalSetNativeModelConsistency
public import Foundation.FirstOrder.SetTheory.InternalSetSeparationReflection
public import Foundation.FirstOrder.SetTheory.InternalSetReplacementReflection

@[expose] public section
namespace LO.FirstOrder.SetTheory

section Native
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Uniform native ZF reflection in an inaccessible stage. This includes
every native separation/replacement code and internally finite universal
closure, without an external standardness hypothesis. -/
theorem IsInaccessible.internalSetModelsZF_cumulativeHierarchy {κ : V}
    (hκ : IsInaccessible κ) :
    internalSetModelsTheory (cumulativeHierarchy κ) (internalSetZFAxioms : V) :=
  hκ.internalSetModelsZF_of_nativeSchemas
    (fun _ hq ↦ hκ.internalSetSatisfies_cumulativeHierarchy_of_separationAxiom hq)
    (fun _ hq ↦ hκ.internalSetSatisfies_cumulativeHierarchy_of_replacementAxiom hq)

/-- Native ZFC reflection uses ambient choice only for the single
choice axiom. Both full native schemas already hold in base ZF. -/
theorem IsInaccessible.internalSetModelsZFC_cumulativeHierarchy {κ : V}
    (hκ : IsInaccessible κ) (hAC : HasChoice V) :
    internalSetModelsTheory (cumulativeHierarchy κ) (internalSetZFCAxioms : V) :=
  hκ.internalSetModelsZFC_of_nativeSchemas hAC
    (fun _ hq ↦ hκ.internalSetSatisfies_cumulativeHierarchy_of_separationAxiom hq)
    (fun _ hq ↦ hκ.internalSetSatisfies_cumulativeHierarchy_of_replacementAxiom hq)

/-- Native Tait soundness now excludes all internally finite ZF
contradictions, including internally nonstandard proofs. -/
theorem IsInaccessible.internalSetTaitConsistentZF {κ : V} (hκ : IsInaccessible κ) :
    InternalSetTaitConsistent (internalSetZFAxioms : V) :=
  internalSetTaitConsistent_of_sentence_model hκ.isLimitOrdinal.nonempty_cumulativeHierarchy
    hκ.internalSetModelsZF_cumulativeHierarchy

theorem IsInaccessible.internalSetTaitConsistentZFC {κ : V}
    (hκ : IsInaccessible κ) (hAC : HasChoice V) :
    InternalSetTaitConsistent (internalSetZFCAxioms : V) :=
  internalSetTaitConsistent_of_sentence_model hκ.isLimitOrdinal.nonempty_cumulativeHierarchy
    (hκ.internalSetModelsZFC_cumulativeHierarchy hAC)

end Native

/-- The inaccessible extension proves the original, explicit native ZF
consistency sentence. Completeness is applied uniformly to arbitrary
models of the extension, after full native schema soundness is proved. -/
theorem zfi_provable_setZFConsistency :
    ZermeloFraenkelInaccessible ⊢ setZFConsistency := by
  apply setZFConsistency_provable_of_nativeModels
  intro M _ _ _ _ hM
  obtain ⟨_hZF,κ,hκ⟩ := models_zf_inaccessible_iff.mp hM
  exact ⟨cumulativeHierarchy κ,hκ.isLimitOrdinal.nonempty_cumulativeHierarchy,
    hκ.internalSetModelsZF_cumulativeHierarchy⟩

theorem zfci_provable_setZFCConsistency :
    ZermeloFraenkelChoiceInaccessible ⊢ setZFCConsistency := by
  apply setZFCConsistency_provable_of_nativeModels
  intro M _ _ _ _ hM
  obtain ⟨hZFC,κ,hκ⟩ := models_zfc_inaccessible_iff.mp hM
  have hAC : HasChoice M := models_AC_iff.mp (models_of_subtheory hZFC)
  exact ⟨cumulativeHierarchy κ,hκ.isLimitOrdinal.nonempty_cumulativeHierarchy,
    hκ.internalSetModelsZFC_cumulativeHierarchy hAC⟩

/-- The approved conclusion is unprovability of the relative-consistency
implication, assuming consistency of the stronger theory. It is not a
refutation of the corresponding external implication. -/
theorem zf_inaccessible_relative_consistency_unprovable
    [Entailment.Consistent ZermeloFraenkelInaccessible] :
    𝗭𝗙 ⊬ setZFConsistency ➝ setZFIConsistency :=
  zf_inaccessible_relative_consistency_unprovable_of_reflection zfi_provable_setZFConsistency

theorem zfc_inaccessible_relative_consistency_unprovable
    [Entailment.Consistent ZermeloFraenkelChoiceInaccessible] :
    𝗭𝗙𝗖 ⊬ setZFCConsistency ➝ setZFCIConsistency :=
  zfc_inaccessible_relative_consistency_unprovable_of_reflection zfci_provable_setZFCConsistency

end LO.FirstOrder.SetTheory
