module

public import Foundation.FirstOrder.SetTheory.ConstructibleCondensationCapture
public import Foundation.FirstOrder.SetTheory.ConstructibleStageCardinality
public import Foundation.FirstOrder.SetTheory.ConstructibleFormulaInterpretation
public import Foundation.FirstOrder.SetTheory.GCH

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Under V=L, the successor stage contains every subset of an infinite cardinal.
Here the stage is indexed by the *successor cardinal*, not the successor ordinal. -/
theorem power_subset_constructibleHierarchy_hartogs_of_constructibility
    (hVL : ∀ x : V, IsConstructible x) {κ : V} (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ) :
    ℘ κ ⊆ constructibleHierarchy (hartogs κ) :=
  fun x hx ↦ (hasChoice_of_constructibility hVL).constructibleSubset_mem_hartogsStage
    hκ hω (mem_power_iff.mp hx) (hVL x)

/-- Gödel's GCH theorem. Choice is obtained from V=L, not assumed. -/
theorem hasGCH_of_constructibility (hVL : ∀ x : V, IsConstructible x) : HasGCH V := by
  let hAC := hasChoice_of_constructibility hVL
  intro κ hκ hω
  have hH := hartogs_least_cardinal_above_of_isCardinal hκ
  have hωH := subset_trans hω (hH.1.1.transitive _ hH.2.1)
  have hStage := hAC.constructibleHierarchy_cardEQ hH.1 hωH
  have hPower := hAC.card_spec (℘ κ)
  refine ⟨(cardLE_of_subset
    (power_subset_constructibleHierarchy_hartogs_of_constructibility hVL hκ hω)).trans hStage.le,
    (cardLE_of_subset (hartogs_least κ (card (℘ κ)) hPower.1.1 ?_)).trans hPower.2.le⟩
  exact fun h ↦ (cardLT_power κ).2 (hPower.2.ge.trans h)

section ConstructibleModel
attribute [local instance] constructible_modelsZermelo constructible_modelsZF

/-- Both the power set and Hartogs are computed in L. No ambient choice or
agreement between the cardinals of L and the ambient universe is needed. -/
theorem constructible_hasGCH : HasGCH (Constructible V) :=
  hasGCH_of_constructibility constructible_isInternallyConstructible

/-- In cardinal notation internal to L, |𝒫(κ)| = κ⁺. -/
theorem constructible_card_power_eq_hartogs {κ : Constructible V}
    (hκ : IsCardinal κ) (hω : (ω : Constructible V) ⊆ κ) : card (℘ κ) = hartogs κ :=
  card_eq_of_cardinal_equinumerous (hartogs_isCardinal κ) (constructible_hasGCH κ hκ hω)

theorem constructible_modelsZFCGCH : (Constructible V) ⊧ₘ* 𝗭𝗙𝗖𝗚𝗖𝗛 :=
  models_zfcgch_iff.mpr ⟨constructible_modelsZFC, constructible_hasGCH⟩

end ConstructibleModel

/-- The unrelativized first-order implication over ZF. -/
theorem zf_proves_constructibility_implies_gch :
    𝗭𝗙 ⊢ axiomOfConstructibility ➝ Axiom.generalizedContinuumHypothesis := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  exact (Semantics.Imp.models_imply ..).mpr fun hVL ↦
    models_generalizedContinuumHypothesis_iff.mpr
      (hasGCH_of_constructibility (eval_axiomOfConstructibility.mp hVL))

/-- The first-order assertion of GCH with all its quantifiers relativized to L. -/
theorem zf_proves_constructible_gch :
    𝗭𝗙 ⊢ relativizeToPredicate isConstructibleFormula Axiom.generalizedContinuumHypothesis := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  letI : (Constructible M) ⊧ₘ* 𝗭 := constructible_modelsZermelo
  letI : (Constructible M) ⊧ₘ* 𝗭𝗙 := constructible_modelsZF
  exact (models_constructibleRelativization_iff _).mpr
    (models_generalizedContinuumHypothesis_iff.mpr constructible_hasGCH)

end LO.FirstOrder.SetTheory
