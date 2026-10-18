module

public import Foundation.FirstOrder.SetTheory.SemiringSigmaFiniteApproximation
public import Foundation.FirstOrder.SetTheory.SemiringCountableDisjointization
public import Foundation.FirstOrder.SetTheory.OuterMeasureSigmaHull
public import Foundation.FirstOrder.SetTheory.OuterMeasureNullCompletion
public import Foundation.FirstOrder.SetTheory.RealBoxBorelMeasure

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Source agreement transfers the explicit finite-box exhaustion to the
outer measure. No additional selection or additivity is needed here. -/
theorem realBox_outerMeasure_sigmaFinite_of_source_agreement {n μ ν : V}
    (hn : n ∈ (ω : V)) (hμ : μ ∈ (reals : V) ^ realHalfOpenBoxes n)
    (hAgree : ∀ C ∈ realHalfOpenBoxes n, ν ‘ C = μ ‘ C) :
    IsSigmaFiniteOn ν (realHalfOpenBoxes n) (realCoordinateSpace n) :=
  (realHalfOpenBoxes_sigmaFinite hn hμ).mono_of_agreement (subset_refl _) hAgree

/-- A measurable set in finite native real coordinate space has a countable
half-open box cover with arbitrarily small excess. Its union is native Borel. -/
theorem IsOuterMeasureOn.exists_realBox_countable_cover_excess_le {n μ ν A ε : V}
    (hν : IsOuterMeasureOn ν (realCoordinateSpace n))
    (hCC : HasCountableChoice V) (hn : n ∈ (ω : V))
    (hVal : ∀ C ⊆ realCoordinateSpace n,
      ν ‘ C = coverOuterMeasureValue μ (realHalfOpenBoxes n) C)
    (hMeas : ∀ C ∈ realHalfOpenBoxes n, IsOuterMeasureMeasurable ν (realCoordinateSpace n) C)
    (hSigma : IsSigmaFiniteOn ν (realHalfOpenBoxes n) (realCoordinateSpace n))
    (hA : IsOuterMeasureMeasurable ν (realCoordinateSpace n) A)
    (hε : realLT realZero ε) :
    ∃ H, H ⊆ realHalfOpenBoxes n ∧ H ≤# (ω : V) ∧ A ⊆ ⋃ˢ H ∧
      ⋃ˢ H ∈ borelSets (topologicalPower realMetricTopologicalSpace n) ∧
      IsOuterMeasureMeasurable ν (realCoordinateSpace n) (⋃ˢ H) ∧
      extendedNonnegativeRealLE (ν ‘ (⋃ˢ H \ A)) ε := by
  simpa only [realHalfOpenBoxes_generatedSigmaAlgebra_eq_borelSets hn] using
    hν.exists_sigmaFinite_semiring_cover_excess_le hCC hVal
      (realHalfOpenBoxes_isSemiring hn) hMeas hSigma hA hε

/-- The excess cover can be chosen pairwise disjoint without changing its
union. The construction applies uniformly in every finite dimension. -/
theorem IsOuterMeasureOn.exists_realBox_disjoint_cover_excess_le {n μ ν A ε : V}
    (hν : IsOuterMeasureOn ν (realCoordinateSpace n))
    (hCC : HasCountableChoice V) (hn : n ∈ (ω : V))
    (hVal : ∀ C ⊆ realCoordinateSpace n,
      ν ‘ C = coverOuterMeasureValue μ (realHalfOpenBoxes n) C)
    (hMeas : ∀ C ∈ realHalfOpenBoxes n, IsOuterMeasureMeasurable ν (realCoordinateSpace n) C)
    (hSigma : IsSigmaFiniteOn ν (realHalfOpenBoxes n) (realCoordinateSpace n))
    (hA : IsOuterMeasureMeasurable ν (realCoordinateSpace n) A)
    (hε : realLT realZero ε) :
    ∃ D, D ⊆ realHalfOpenBoxes n ∧ D ≤# (ω : V) ∧ A ⊆ ⋃ˢ D ∧
      (∀ E ∈ D, ∀ F ∈ D, E ≠ F → E ∩ F = ∅) ∧
      ⋃ˢ D ∈ borelSets (topologicalPower realMetricTopologicalSpace n) ∧
      IsOuterMeasureMeasurable ν (realCoordinateSpace n) (⋃ˢ D) ∧
      extendedNonnegativeRealLE (ν ‘ (⋃ˢ D \ A)) ε := by
  simpa only [realHalfOpenBoxes_generatedSigmaAlgebra_eq_borelSets hn] using
    hν.exists_sigmaFinite_semiring_disjoint_cover_excess_le hCC hVal
      (realHalfOpenBoxes_isSemiring hn) hMeas hSigma hA hε

/-- Every Caratheodory-measurable set lies between native Borel sets with
outer-null gap: the box-cover outer measure is the Borel measure's completion. -/
theorem IsOuterMeasureOn.exists_realBox_borelNullSandwich {n μ ν A : V}
    (hν : IsOuterMeasureOn ν (realCoordinateSpace n))
    (hCC : HasCountableChoice V) (hn : n ∈ (ω : V))
    (hVal : ∀ C ⊆ realCoordinateSpace n,
      ν ‘ C = coverOuterMeasureValue μ (realHalfOpenBoxes n) C)
    (hMeas : ∀ C ∈ realHalfOpenBoxes n, IsOuterMeasureMeasurable ν (realCoordinateSpace n) C)
    (hSigma : IsSigmaFiniteOn ν (realHalfOpenBoxes n) (realCoordinateSpace n))
    (hA : IsOuterMeasureMeasurable ν (realCoordinateSpace n) A) :
    ∃ L ∈ borelSets (topologicalPower realMetricTopologicalSpace n),
      ∃ U ∈ borelSets (topologicalPower realMetricTopologicalSpace n),
        L ⊆ A ∧ A ⊆ U ∧ ν ‘ (U \ L) = realZero := by
  simpa only [realHalfOpenBoxes_generatedSigmaAlgebra_eq_borelSets hn] using
    hν.exists_semiringGeneratedSigmaNullSandwich hCC hVal
      (realHalfOpenBoxes_isSemiring hn) hMeas hSigma hA

/-- The exact-volume box-cover outer measure exists with sigma-finite source
exhaustion. Every measurable set has a native Borel null sandwich and, for
every positive error, a countable pairwise-disjoint box cover with that excess.
Only the finite dimension and internal countable choice are premises. -/
theorem exists_realBox_coverOuterMeasure_withCompletion
    (hCC : HasCountableChoice V) {n : V} (hn : n ∈ (ω : V)) :
    ∃ μ ν,
      μ ∈ (reals : V) ^ realHalfOpenBoxes n ∧
      μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n ∧
      (∀ a ∈ realCoordinateSpace n, ∀ b ∈ realCoordinateSpace n,
        μ ‘ (realHalfOpenBox n a b) = realBoxVolume n a b) ∧
      IsOuterMeasureOn ν (realCoordinateSpace n) ∧
      (∀ C ⊆ realCoordinateSpace n,
        ν ‘ C = coverOuterMeasureValue μ (realHalfOpenBoxes n) C) ∧
      (∀ C ∈ realHalfOpenBoxes n, IsOuterMeasureMeasurable ν (realCoordinateSpace n) C) ∧
      IsSigmaFiniteOn ν (realHalfOpenBoxes n) (realCoordinateSpace n) ∧
      (∀ a ∈ realCoordinateSpace n, ∀ b ∈ realCoordinateSpace n,
        ν ‘ (realHalfOpenBox n a b) = realBoxVolume n a b) ∧
      ∀ A, IsOuterMeasureMeasurable ν (realCoordinateSpace n) A →
        (∃ L ∈ borelSets (topologicalPower realMetricTopologicalSpace n),
          ∃ U ∈ borelSets (topologicalPower realMetricTopologicalSpace n),
            L ⊆ A ∧ A ⊆ U ∧ ν ‘ (U \ L) = realZero) ∧
        ∀ ε, realLT realZero ε →
          ∃ D, D ⊆ realHalfOpenBoxes n ∧ D ≤# (ω : V) ∧ A ⊆ ⋃ˢ D ∧
            (∀ E ∈ D, ∀ F ∈ D, E ≠ F → E ∩ F = ∅) ∧
            ⋃ˢ D ∈ borelSets (topologicalPower realMetricTopologicalSpace n) ∧
            IsOuterMeasureMeasurable ν (realCoordinateSpace n) (⋃ˢ D) ∧
            extendedNonnegativeRealLE (ν ‘ (⋃ˢ D \ A)) ε := by
  obtain ⟨μ, hμReal, hμ, hMass, hAdd⟩ := exists_finitelyAdditive_realHalfOpenBoxVolumeFunction hn
  have hB := realHalfOpenBoxes_isSemiring hn
  have hSub := realBox_volume_isExtendedCoverSubadditiveOn hCC hn hμ hAdd.1 hMass
  obtain ⟨ν, hν, hVal, hAgree, hMeas⟩ :=
    exists_coverOuterMeasure_sourceMeasurable hCC hB hμ hAdd hSub
  have hSigma := realBox_outerMeasure_sigmaFinite_of_source_agreement hn hμReal hAgree
  refine ⟨μ, ν, hμReal, hμ, hMass, hν, hVal, hMeas, hSigma, ?_, ?_⟩
  · intro a ha b hb
    exact (hAgree _ (mem_realHalfOpenBoxes.mpr (Or.inr ⟨a, ha, b, hb, rfl⟩))).trans
      (hMass a ha b hb)
  · intro A hA
    exact ⟨hν.exists_realBox_borelNullSandwich hCC hn hVal hMeas hSigma hA,
      fun ε hε ↦ hν.exists_realBox_disjoint_cover_excess_le hCC hn hVal hMeas hSigma hA hε⟩

/-- A set is Caratheodory measurable exactly when it has a native Borel
null sandwich. The reverse implication also covers non-Borel subsets of
the null gap, making the completion characterization explicit. -/
theorem IsOuterMeasureOn.measurable_iff_realBox_borelNullSandwich {n μ ν A : V}
    (hν : IsOuterMeasureOn ν (realCoordinateSpace n))
    (hCC : HasCountableChoice V) (hn : n ∈ (ω : V))
    (hVal : ∀ C ⊆ realCoordinateSpace n,
      ν ‘ C = coverOuterMeasureValue μ (realHalfOpenBoxes n) C)
    (hMeas : ∀ C ∈ realHalfOpenBoxes n, IsOuterMeasureMeasurable ν (realCoordinateSpace n) C)
    (hSigma : IsSigmaFiniteOn ν (realHalfOpenBoxes n) (realCoordinateSpace n)) :
    IsOuterMeasureMeasurable ν (realCoordinateSpace n) A ↔
      ∃ L ∈ borelSets (topologicalPower realMetricTopologicalSpace n),
        ∃ U ∈ borelSets (topologicalPower realMetricTopologicalSpace n),
          L ⊆ A ∧ A ⊆ U ∧ ν ‘ (U \ L) = realZero := by
  have hBorel : IsSigmaAlgebraOfSubsetsOn
      (borelSets (topologicalPower realMetricTopologicalSpace n)) (realCoordinateSpace n) := by
    rw [← realHalfOpenBoxes_generatedSigmaAlgebra_eq_borelSets hn]
    exact generatedSigmaAlgebra_isSigmaAlgebra _ _
  exact hν.measurable_iff_sigma_null_sandwich hBorel
    (hν.realBox_borelSets_subset_measurable hn hMeas)
    (fun D hD ↦ hν.exists_realBox_borelNullSandwich hCC hn hVal hMeas hSigma hD)

/-- The full Caratheodory sigma algebra of the box-cover outer measure is
literally the outer-null completion of the native finite-power Borel algebra. -/
theorem IsOuterMeasureOn.realBox_borelNullCompletion_eq_measurableSets {n μ ν : V}
    (hν : IsOuterMeasureOn ν (realCoordinateSpace n))
    (hCC : HasCountableChoice V) (hn : n ∈ (ω : V))
    (hVal : ∀ C ⊆ realCoordinateSpace n,
      ν ‘ C = coverOuterMeasureValue μ (realHalfOpenBoxes n) C)
    (hMeas : ∀ C ∈ realHalfOpenBoxes n, IsOuterMeasureMeasurable ν (realCoordinateSpace n) C)
    (hSigma : IsSigmaFiniteOn ν (realHalfOpenBoxes n) (realCoordinateSpace n)) :
    sigmaNullCompletion ν (borelSets (topologicalPower realMetricTopologicalSpace n))
      (realCoordinateSpace n) = outerMeasureMeasurableSets ν (realCoordinateSpace n) := by
  have hBorel : IsSigmaAlgebraOfSubsetsOn
      (borelSets (topologicalPower realMetricTopologicalSpace n)) (realCoordinateSpace n) := by
    rw [← realHalfOpenBoxes_generatedSigmaAlgebra_eq_borelSets hn]
    exact generatedSigmaAlgebra_isSigmaAlgebra _ _
  exact hν.sigmaNullCompletion_eq_measurableSets hBorel
    (hν.realBox_borelSets_subset_measurable hn hMeas)
    (fun A hA ↦ hν.exists_realBox_borelNullSandwich hCC hn hVal hMeas hSigma hA)

end LO.FirstOrder.SetTheory
