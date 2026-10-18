module

public import Foundation.FirstOrder.SetTheory.SemiringMeasurableEnvelope
public import Foundation.FirstOrder.SetTheory.RealBoxMeasureCompletion

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Every arbitrary subset of a finite native real coordinate space has a
Borel envelope for the sigma-finite box-cover outer measure. Every completed-
measurable subset of the excess is outer-null; the excess itself need not be
measurable or outer-null. No measurability of the original set is assumed. -/
theorem IsOuterMeasureOn.exists_realBox_borel_measurable_envelope {n μ ν A : V}
    (hν : IsOuterMeasureOn ν (realCoordinateSpace n))
    (hCC : HasCountableChoice V) (hn : n ∈ (ω : V))
    (hVal : ∀ E ⊆ realCoordinateSpace n,
      ν ‘ E = coverOuterMeasureValue μ (realHalfOpenBoxes n) E)
    (hMeas : ∀ D ∈ realHalfOpenBoxes n,
      IsOuterMeasureMeasurable ν (realCoordinateSpace n) D)
    (hSigma : IsSigmaFiniteOn ν (realHalfOpenBoxes n) (realCoordinateSpace n))
    (hA : A ⊆ realCoordinateSpace n) :
    ∃ U ∈ borelSets (topologicalPower (realMetricTopologicalSpace : V) n),
      A ⊆ U ∧ IsOuterMeasureMeasurable ν (realCoordinateSpace n) U ∧
        ∀ D, IsOuterMeasureMeasurable ν (realCoordinateSpace n) D →
          D ⊆ U \ A → ν ‘ D = realZero := by
  simpa only [realHalfOpenBoxes_generatedSigmaAlgebra_eq_borelSets hn] using
    hν.exists_sigmaFinite_source_measurable_envelope hCC hVal
      (realHalfOpenBoxes_isSemiring hn).1 hMeas hSigma hA

/-- The actual calibrated Lebesgue box-cover outer measure exists together
with a Borel measurable envelope for every subset of its carrier. The only
internal choice premise is countable choice. This includes subsets of R^n
with infinite outer measure, via the explicit sigma-finite box cover. -/
theorem exists_realBox_LebesgueOuterMeasure_withBorelEnvelopes
    (hCC : HasCountableChoice V) {n : V} (hn : n ∈ (ω : V)) :
    ∃ ν, IsOuterMeasureOn ν (realCoordinateSpace n) ∧
      (∀ a ∈ realCoordinateSpace n, ∀ b ∈ realCoordinateSpace n,
        ν ‘ (realHalfOpenBox n a b) = realBoxVolume n a b) ∧
      borelSets (topologicalPower (realMetricTopologicalSpace : V) n) ⊆
        outerMeasureMeasurableSets ν (realCoordinateSpace n) ∧
      ∀ A ⊆ realCoordinateSpace n,
        ∃ U ∈ borelSets (topologicalPower (realMetricTopologicalSpace : V) n),
          A ⊆ U ∧ IsOuterMeasureMeasurable ν (realCoordinateSpace n) U ∧
            ∀ D, IsOuterMeasureMeasurable ν (realCoordinateSpace n) D →
              D ⊆ U \ A → ν ‘ D = realZero := by
  obtain ⟨μ, ν, _, _, _, hν, hVal, hMeas, hSigma, hVolume, _⟩ :=
    exists_realBox_coverOuterMeasure_withCompletion hCC hn
  exact ⟨ν, hν, hVolume, hν.realBox_borelSets_subset_measurable hn hMeas,
    fun A hA ↦ hν.exists_realBox_borel_measurable_envelope hCC hn hVal hMeas hSigma hA⟩

end LO.FirstOrder.SetTheory
