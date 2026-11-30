module

public import Foundation.FirstOrder.SetTheory.ConstructibleChoiceConsistencyTheorem
public import Foundation.FirstOrder.SetTheory.ConstructibleGCH
public import Foundation.FirstOrder.SetTheory.InternalSetGCHConsistency

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation

/-- Interpret ZFC with one additional axiom in L. The schema translation covers
all native ZFC axiom codes; only the new fixed sentence uses quotation. -/
theorem models_setZFCAdjoinedConsistency_of_constructibleRelativization
    {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]
    {σ : Sentence ℒₛₑₜ} (hσ : 𝗭𝗙 ⊢ relativizeToPredicate isConstructibleFormula σ)
    (hC : V ⊧ₘ setZFConsistency) : V ⊧ₘ setZFCAdjoinedConsistency σ := by
  apply (models_setZFCAdjoinedConsistency_iff σ).mpr
  apply (models_setZFConsistency_iff.mp hC).of_relativization
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) isConstructibleFormula)
    internalSetZFProvable_constructibleGuard_nonempty
  intro p hp _
  rcases mem_internalSetTheoryExtension.mp hp with rfl | hp
  · unfold quoteSetSentence
    rw [internalSetRelativize_quoteSetSemisentence]
    exact internalSetZFProvable_of_provable hσ
  · exact (models_constructibleSchemaTranslations_iff.mp (models_of_provable
      (inferInstanceAs (V ⊧ₘ* 𝗭𝗙)) zf_proves_constructibleSchemaTranslations)) p hp

/-- If ZF proves σ in L, ZF proves the equivalence of its own native
consistency sentence with that for ZFC+σ. -/
theorem zf_proves_zfConsistency_iff_zfcAdjoinedConsistency_of_constructibleRelativization
    {σ : Sentence ℒₛₑₜ} (hσ : 𝗭𝗙 ⊢ relativizeToPredicate isConstructibleFormula σ) :
    𝗭𝗙 ⊢ setZFConsistency ⭤ setZFCAdjoinedConsistency σ := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  exact (Semantics.models_iff ..).mpr
    ⟨models_setZFCAdjoinedConsistency_of_constructibleRelativization hσ,
      fun h ↦ models_setZFConsistency_of_models_setZFCConsistency
        (models_setZFCConsistency_of_models_setZFCAdjoinedConsistency σ h)⟩

/-- The internal equiconsistency of ZF and ZFC+GCH. -/
theorem zf_proves_zfConsistency_iff_zfcgchConsistency :
    𝗭𝗙 ⊢ setZFConsistency ⭤ setZFCGCHConsistency :=
  zf_proves_zfConsistency_iff_zfcAdjoinedConsistency_of_constructibleRelativization
    zf_proves_constructible_gch

/-- ZF proves Con(ZF) → Con(ZFC+GCH), not either consistency assertion alone. -/
theorem zf_proves_gchConsistencyImplication :
    𝗭𝗙 ⊢ setZFConsistency ➝ setZFCGCHConsistency :=
  Entailment.C_of_E_mp! zf_proves_zfConsistency_iff_zfcgchConsistency

/-- Adding GCH alone to ZF likewise preserves consistency. -/
theorem zf_proves_zfConsistency_iff_zfgchConsistency :
    𝗭𝗙 ⊢ setZFConsistency ⭤ setZFGCHConsistency := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  exact (Semantics.models_iff ..).mpr
    ⟨fun h ↦ models_setZFGCHConsistency_of_models_setZFCGCHConsistency
        (models_setZFCAdjoinedConsistency_of_constructibleRelativization zf_proves_constructible_gch h),
      models_setZFConsistency_of_models_setZFAdjoinedConsistency _⟩

/-- In particular, GCH adds no consistency strength over ZFC. -/
theorem zf_proves_zfcConsistency_iff_zfcgchConsistency :
    𝗭𝗙 ⊢ setZFCConsistency ⭤ setZFCGCHConsistency :=
  Entailment.E!_trans (Entailment.E!_symm zf_proves_zfConsistency_iff_zfcConsistency)
    zf_proves_zfConsistency_iff_zfcgchConsistency

end LO.FirstOrder.SetTheory
