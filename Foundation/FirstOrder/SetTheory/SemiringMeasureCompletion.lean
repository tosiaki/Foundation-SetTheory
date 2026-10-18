module

public import Foundation.FirstOrder.SetTheory.SemiringSigmaFiniteApproximation

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Sigma-finite semiring source data give a cover-infimum outer measure
whose measurable sets admit disjoint source covers with arbitrarily small
excess and generated-sigma-algebra null sandwiches. All conclusions refer
to the same extension of the supplied source function. Countable choice is
the only internal choice assumption. -/
theorem exists_semiringCoverOuterMeasure_withCompletion
    (hCC : HasCountableChoice V) {μ B X : V}
    (hB : IsSemiringOfSubsetsOn B X)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B)
    (hAdd : IsExtendedFinitePartitionAdditiveOn μ B)
    (hSub : IsExtendedCoverSubadditiveOn μ B)
    (hSigmaμ : IsSigmaFiniteOn μ B X) :
    ∃ ν, IsOuterMeasureOn ν X ∧
      (∀ E ⊆ X, ν ‘ E = coverOuterMeasureValue μ B E) ∧
      (∀ E ∈ B, ν ‘ E = μ ‘ E) ∧
      (∀ E ∈ B, IsOuterMeasureMeasurable ν X E) ∧
      IsSigmaFiniteOn ν B X ∧
      (∀ A, IsOuterMeasureMeasurable ν X A →
        ∀ ε, realLT realZero ε →
          ∃ D, D ⊆ B ∧ D ≤# (ω : V) ∧ A ⊆ ⋃ˢ D ∧
            (∀ E ∈ D, ∀ F ∈ D, E ≠ F → E ∩ F = ∅) ∧
            ⋃ˢ D ∈ generatedSigmaAlgebra B X ∧
            IsOuterMeasureMeasurable ν X (⋃ˢ D) ∧
            extendedNonnegativeRealLE (ν ‘ ((⋃ˢ D) \ A)) ε) ∧
      ∀ A, IsOuterMeasureMeasurable ν X A →
        ∃ L ∈ generatedSigmaAlgebra B X, ∃ U ∈ generatedSigmaAlgebra B X,
          L ⊆ A ∧ A ⊆ U ∧ ν ‘ (U \ L) = realZero := by
  obtain ⟨ν, hν, hVal, hAgree, hMeas⟩ :=
    exists_coverOuterMeasure_sourceMeasurable hCC hB hμ hAdd hSub
  have hSigma : IsSigmaFiniteOn ν B X :=
    hSigmaμ.mono_of_agreement (subset_refl _) hAgree
  refine ⟨ν, hν, hVal, hAgree, hMeas, hSigma, ?_, ?_⟩
  · intro A hA ε hε
    exact hν.exists_sigmaFinite_semiring_disjoint_cover_excess_le
      hCC hVal hB hMeas hSigma hA hε
  · intro A hA
    exact hν.exists_semiringGeneratedSigmaNullSandwich hCC hVal hB hMeas hSigma hA

end LO.FirstOrder.SetTheory
