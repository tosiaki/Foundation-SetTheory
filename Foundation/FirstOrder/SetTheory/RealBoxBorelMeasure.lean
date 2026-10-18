module

public import Foundation.FirstOrder.SetTheory.RealBoxBorel
public import Foundation.FirstOrder.SetTheory.RealBoxMeasureExtension

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Every native Borel set is Caratheodory measurable for an outer measure
whose bounded half-open boxes are measurable. This implication needs no
choice: the boxes generate exactly the native finite-power Borel algebra. -/
theorem IsOuterMeasureOn.realBox_borelSets_subset_measurable {n ν : V}
    (hν : IsOuterMeasureOn ν (realCoordinateSpace n)) (hn : n ∈ (ω : V))
    (hMeas : ∀ A ∈ realHalfOpenBoxes n,
      IsOuterMeasureMeasurable ν (realCoordinateSpace n) A) :
    borelSets (topologicalPower realMetricTopologicalSpace n) ⊆
      outerMeasureMeasurableSets ν (realCoordinateSpace n) := by
  rw [← realHalfOpenBoxes_generatedSigmaAlgebra_eq_borelSets hn]
  exact hν.generatedSigmaAlgebra_subset_measurable hMeas

/-- Membership form of the native Borel measurability consequence. -/
theorem IsOuterMeasureOn.realBox_borelSets_measurable {n ν A : V}
    (hν : IsOuterMeasureOn ν (realCoordinateSpace n)) (hn : n ∈ (ω : V))
    (hMeas : ∀ D ∈ realHalfOpenBoxes n,
      IsOuterMeasureMeasurable ν (realCoordinateSpace n) D)
    (hA : A ∈ borelSets (topologicalPower realMetricTopologicalSpace n)) :
    IsOuterMeasureMeasurable ν (realCoordinateSpace n) A :=
  mem_outerMeasureMeasurableSets.mp
    (hν.realBox_borelSets_subset_measurable hn hMeas A hA)

/-- Restricting an arbitrary box-measurable outer measure to the native
Borel algebra gives an extended measure with the same values. -/
theorem IsOuterMeasureOn.exists_realBox_borelRestriction {n ν : V}
    (hν : IsOuterMeasureOn ν (realCoordinateSpace n)) (hn : n ∈ (ω : V))
    (hMeas : ∀ A ∈ realHalfOpenBoxes n,
      IsOuterMeasureMeasurable ν (realCoordinateSpace n) A) :
    ∃ ρ, IsExtendedMeasureOn ρ
      (borelSets (topologicalPower realMetricTopologicalSpace n)) (realCoordinateSpace n) ∧
      ∀ A ∈ borelSets (topologicalPower realMetricTopologicalSpace n), ρ ‘ A = ν ‘ A := by
  have hBorel : IsSigmaAlgebraOfSubsetsOn
      (borelSets (topologicalPower realMetricTopologicalSpace n)) (realCoordinateSpace n) := by
    rw [← realHalfOpenBoxes_generatedSigmaAlgebra_eq_borelSets hn]
    exact generatedSigmaAlgebra_isSigmaAlgebra _ _
  have hInside := hν.realBox_borelSets_subset_measurable hn hMeas
  obtain ⟨η, hη, _, hηVal⟩ := hν.exists_inducedExtendedMeasure
  obtain ⟨ρ, hρ, hρVal⟩ := hη.exists_restriction hBorel hInside
  exact ⟨ρ, hρ, fun A hA ↦ (hρVal A hA).trans (hηVal A (hInside A hA))⟩

/-- Under internal countable choice, every finite native real coordinate
power carries a sigma-finite Borel measure with exact half-open box volumes.
All Borel values equal the infimum of the costs of countable box covers.
Both the source volume assignment and the measure are constructed internally. -/
theorem exists_sigmaFinite_realBox_borelMeasure
    (hCC : HasCountableChoice V) {n : V} (hn : n ∈ (ω : V)) :
    ∃ μ ρ,
      μ ∈ (reals : V) ^ realHalfOpenBoxes n ∧
      μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n ∧
      IsExtendedMeasureOn ρ
        (borelSets (topologicalPower realMetricTopologicalSpace n)) (realCoordinateSpace n) ∧
      IsSigmaFiniteOn ρ
        (borelSets (topologicalPower realMetricTopologicalSpace n)) (realCoordinateSpace n) ∧
      (∀ a ∈ realCoordinateSpace n, ∀ b ∈ realCoordinateSpace n,
        ρ ‘ (realHalfOpenBox n a b) = realBoxVolume n a b) ∧
      ∀ A ∈ borelSets (topologicalPower realMetricTopologicalSpace n),
        ρ ‘ A = coverOuterMeasureValue μ (realHalfOpenBoxes n) A := by
  simpa only [realHalfOpenBoxes_generatedSigmaAlgebra_eq_borelSets hn] using
    exists_sigmaFinite_realBox_generatedMeasure hCC hn

end LO.FirstOrder.SetTheory
