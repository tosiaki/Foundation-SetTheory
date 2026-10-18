module

public import Foundation.FirstOrder.SetTheory.SemiringSourceSplitting
public import Foundation.FirstOrder.SetTheory.ExtendedMeasureRestriction
public import Foundation.FirstOrder.SetTheory.GeneratedSigmaAlgebra

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Measurable source members generate only measurable sets. -/
theorem IsOuterMeasureOn.generatedSigmaAlgebra_subset_measurable {ν X B : V}
    (hν : IsOuterMeasureOn ν X)
    (hB : ∀ A ∈ B, IsOuterMeasureMeasurable ν X A) :
    generatedSigmaAlgebra B X ⊆ outerMeasureMeasurableSets ν X :=
  generatedSigmaAlgebra_least hν.measurableSets_isSigmaAlgebra
    (fun A hA ↦ mem_outerMeasureMeasurableSets.mpr (hB A hA))

/-- The semiring source extends to a countably additive measure on its
generated sigma algebra under countable choice. Sigma-finiteness is not
needed for existence; all generated-set values are cover infima. -/
theorem exists_semiringGeneratedMeasureExtension (hCC : HasCountableChoice V)
    {μ B X : V} (hB : IsSemiringOfSubsetsOn B X)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B)
    (hAdd : IsExtendedFinitePartitionAdditiveOn μ B)
    (hSub : IsExtendedCoverSubadditiveOn μ B) :
    ∃ ρ, IsExtendedMeasureOn ρ (generatedSigmaAlgebra B X) X ∧
      (∀ A ∈ B, ρ ‘ A = μ ‘ A) ∧
      ∀ A ∈ generatedSigmaAlgebra B X, ρ ‘ A = coverOuterMeasureValue μ B A := by
  obtain ⟨ν, hν, hVal, hAgree, hMeas⟩ :=
    exists_coverOuterMeasure_sourceMeasurable hCC hB hμ hAdd hSub
  have hGen := generatedSigmaAlgebra_isSigmaAlgebra B X
  have hInside := hν.generatedSigmaAlgebra_subset_measurable hMeas
  have hSource : B ⊆ generatedSigmaAlgebra B X :=
    subset_generatedSigmaAlgebra (fun A hA ↦ mem_power_iff.mpr (hB.1 A hA))
  obtain ⟨η, hη, _, hηVal⟩ := hν.exists_inducedExtendedMeasure
  obtain ⟨ρ, hρ, hρVal⟩ := hη.exists_restriction hGen hInside
  refine ⟨ρ, hρ, ?_, ?_⟩
  · intro A hA
    exact (hρVal A (hSource A hA)).trans
      ((hηVal A (hInside A (hSource A hA))).trans (hAgree A hA))
  · intro A hA
    exact (hρVal A hA).trans
      ((hηVal A (hInside A hA)).trans (hVal A (hGen.1.subset_space A hA)))

/-- Sigma-finite source data give a sigma-finite extension on the
generated sigma algebra. -/
theorem exists_sigmaFiniteSemiringGeneratedMeasureExtension (hCC : HasCountableChoice V)
    {μ B X : V} (hB : IsSemiringOfSubsetsOn B X)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B)
    (hAdd : IsExtendedFinitePartitionAdditiveOn μ B)
    (hSub : IsExtendedCoverSubadditiveOn μ B) (hSigma : IsSigmaFiniteOn μ B X) :
    ∃ ρ, IsExtendedMeasureOn ρ (generatedSigmaAlgebra B X) X ∧
      IsSigmaFiniteOn ρ (generatedSigmaAlgebra B X) X ∧
      (∀ A ∈ B, ρ ‘ A = μ ‘ A) ∧
      ∀ A ∈ generatedSigmaAlgebra B X, ρ ‘ A = coverOuterMeasureValue μ B A := by
  obtain ⟨ρ, hρ, hAgree, hVal⟩ := exists_semiringGeneratedMeasureExtension hCC hB hμ hAdd hSub
  have hSource : B ⊆ generatedSigmaAlgebra B X :=
    subset_generatedSigmaAlgebra (fun A hA ↦ mem_power_iff.mpr (hB.1 A hA))
  exact ⟨ρ, hρ, hSigma.mono_of_agreement hSource hAgree, hAgree, hVal⟩

end LO.FirstOrder.SetTheory
