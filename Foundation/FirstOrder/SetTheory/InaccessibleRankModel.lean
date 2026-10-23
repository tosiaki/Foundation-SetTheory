module

public import Foundation.FirstOrder.SetTheory.InaccessibleRankBounds
public import Foundation.FirstOrder.SetTheory.RankStageReplacement
public import Foundation.FirstOrder.SetTheory.TransitiveSetChoice
public import Foundation.FirstOrder.SetTheory.InternalSetStructure
public import Foundation.FirstOrder.SetTheory.InternalEvaluationQuotation

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- An inaccessible rank stage models ZF. Ambient choice is not assumed:
the required native image bound comes from regularity and the explicit
choice-free cardinal bounds for members of the stage. -/
theorem IsInaccessible.setModelsZF_cumulativeHierarchy {κ : V} (hκ : IsInaccessible κ) :
    setModelsTheory (cumulativeHierarchy κ) 𝗭𝗙 := by
  apply hκ.isLimitOrdinal.setModelsZF_cumulativeHierarchy_of_regular_small_members
    hκ.omega_mem hκ.2.1
  exact fun X hX ↦ hκ.mem_cumulativeHierarchy_cardLT hX

/-- Ambient choice transfers separately to the rank stage. Together with
its ZF model theorem this gives ZFC, with choice still an explicit input. -/
theorem IsInaccessible.setModelsZFC_cumulativeHierarchy {κ : V}
    (hκ : IsInaccessible κ) (hAC : HasChoice V) :
    setModelsTheory (cumulativeHierarchy κ) 𝗭𝗙𝗖 := by
  have hZF := hκ.setModelsZF_cumulativeHierarchy
  have hChoice := hκ.isLimitOrdinal.1.setModelsAC_cumulativeHierarchy hAC
  intro σ hσ
  rcases hσ with hσ | hσ
  · exact hZF σ hσ
  · exact hChoice σ hσ

/-- The same carrier has a checked native membership-language structure.
This is set-coded structure data, not just an external subtype model. -/
theorem IsInaccessible.internalSetStructure_cumulativeHierarchy {κ : V}
    (hκ : IsInaccessible κ) :
    IsInternalStructure internalSetLanguage (internalSetStructure (cumulativeHierarchy κ)) :=
  internalSetStructure_isInternalStructure hκ.isLimitOrdinal.nonempty_cumulativeHierarchy

/-- Each fixed ZF axiom instance has a native quoted sentence code which
the inaccessible stage satisfies. This does not postulate an internal set
of quotations of the externally indexed infinite axiom schemas. -/
theorem IsInaccessible.internalSetSatisfies_cumulativeHierarchy_of_mem_ZF {κ : V}
    (hκ : IsInaccessible κ) {σ : Sentence ℒₛₑₜ} (hσ : σ ∈ 𝗭𝗙) :
    internalSetSatisfies (cumulativeHierarchy κ)
      (SetSyntaxQuotation.quoteSetSentence (V := V) σ) :=
  (internalSetSatisfies_quoteSetSentence_iff (cumulativeHierarchy κ) σ).mpr
    (hκ.setModelsZF_cumulativeHierarchy σ hσ)

/-- Fixed-sentence native satisfaction for ZFC, under explicit ambient
choice. No internal coding of the whole external theory is asserted. -/
theorem IsInaccessible.internalSetSatisfies_cumulativeHierarchy_of_mem_ZFC {κ : V}
    (hκ : IsInaccessible κ) (hAC : HasChoice V) {σ : Sentence ℒₛₑₜ} (hσ : σ ∈ 𝗭𝗙𝗖) :
    internalSetSatisfies (cumulativeHierarchy κ)
      (SetSyntaxQuotation.quoteSetSentence (V := V) σ) :=
  (internalSetSatisfies_quoteSetSentence_iff (cumulativeHierarchy κ) σ).mpr
    (hκ.setModelsZFC_cumulativeHierarchy hAC σ hσ)

end LO.FirstOrder.SetTheory
