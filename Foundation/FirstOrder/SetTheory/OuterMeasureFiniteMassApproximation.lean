module

public import Foundation.FirstOrder.SetTheory.OuterMeasureCoverApproximation
public import Foundation.FirstOrder.SetTheory.OuterMeasureSigmaAlgebra
public import Foundation.FirstOrder.SetTheory.GeneratedSigmaAlgebra

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Any carrier-contained set with finite outer mass admits a countable
source cover whose measurable generated-sigma union has mass strictly below
the set's mass plus any prescribed positive error. The set need not be
measurable. Only one near-optimal cover is selected, so no countable choice
is required; in particular, no null or small-excess conclusion is asserted
for a nonmeasurable set. -/
theorem IsOuterMeasureOn.exists_countable_source_cover_mass_lt_add {ν μ B X A ε : V}
    (hν : IsOuterMeasureOn ν X)
    (hVal : ∀ E ⊆ X, ν ‘ E = coverOuterMeasureValue μ B E)
    (hBX : ∀ D ∈ B, D ⊆ X)
    (hMeas : ∀ D ∈ B, IsOuterMeasureMeasurable ν X D)
    (hAX : A ⊆ X) (hFinite : ν ‘ A ∈ (reals : V))
    (hε : realLT realZero ε) :
    ∃ H, H ⊆ B ∧ H ≤# (ω : V) ∧ A ⊆ ⋃ˢ H ∧
      ⋃ˢ H ∈ generatedSigmaAlgebra B X ∧ IsOuterMeasureMeasurable ν X (⋃ˢ H) ∧
      realLT (ν ‘ (⋃ˢ H)) (realAdd (ν ‘ A) ε) := by
  have hCandidateFinite : coverOuterMeasureValue μ B A ∈ (reals : V) := by
    rw [← hVal A hAX]
    exact hFinite
  obtain ⟨s, hCost, hSmall⟩ := exists_countableCoverCost_lt_add hCandidateFinite hε
  rw [← hVal A hAX] at hSmall
  obtain ⟨f, hf, hCover, a, ha, hTerms, hSum⟩ := hCost
  let H := range f
  have hHB : H ⊆ B := range_subset_of_mem_function hf
  have hCount : H ≤# (ω : V) :=
    range_cardLE_omega_of_mem_function_of_cardLE_omega (CardLE.refl _) hf
  have hCX : ⋃ˢ H ⊆ X := by
    intro x hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
    exact hBX D (hHB D hD) x hxD
  have hUnionCost : IsCountableCoverCost μ B (⋃ˢ H) s :=
    ⟨f, hf, subset_refl _, a, ha, hTerms, hSum⟩
  have hCostBound := coverOuterMeasureValue_le_cost hUnionCost
  rw [← hVal (⋃ˢ H) hCX] at hCostBound
  have hUnionSmall : realLT (ν ‘ (⋃ˢ H)) (realAdd (ν ‘ A) ε) :=
    realLT_of_realLE_of_realLT (hCostBound.to_realLE hSmall.1) hSmall
  have hSourceGen : B ⊆ generatedSigmaAlgebra B X :=
    subset_generatedSigmaAlgebra (fun D hD ↦ mem_power_iff.mpr (hBX D hD))
  have hGenerated : ⋃ˢ H ∈ generatedSigmaAlgebra B X :=
    (generatedSigmaAlgebra_isSigmaAlgebra B X).2 H
      (subset_trans hHB hSourceGen) hCount
  have hUnionMeas : IsOuterMeasureMeasurable ν X (⋃ˢ H) := by
    apply mem_outerMeasureMeasurableSets.mp
    exact hν.measurableSets_isSigmaAlgebra.2 H
      (fun D hD ↦ mem_outerMeasureMeasurableSets.mpr (hMeas D (hHB D hD))) hCount
  exact ⟨H, hHB, hCount, hCover, hGenerated, hUnionMeas, hUnionSmall⟩

end LO.FirstOrder.SetTheory
