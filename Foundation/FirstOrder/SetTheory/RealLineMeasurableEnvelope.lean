module

public import Foundation.FirstOrder.SetTheory.RealLineMeasure
public import Foundation.FirstOrder.SetTheory.RealBoxMeasurableEnvelope
public import Foundation.FirstOrder.SetTheory.OuterMeasureEnvelopeTransport

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Scalar Lebesgue outer measure has measurable envelopes for arbitrary
subsets of the real line, including sets of infinite outer measure. Every
measurable subset of an envelope's excess is null; the excess itself is not
asserted measurable. The sole internal choice premise is countable choice. -/
theorem exists_realLine_LebesgueOuterMeasure_withMeasurableEnvelopes
    (hCC : HasCountableChoice V) :
    ∃ ρ, IsOuterMeasureOn ρ (reals : V) ∧
      (∀ a ∈ (reals : V), ∀ b ∈ (reals : V),
        ρ ‘ (realHalfOpenInterval a b) = realHalfOpenSideLength a b) ∧
      (∀ a ∈ (reals : V), ∀ b ∈ (reals : V),
        IsOuterMeasureMeasurable ρ reals (realHalfOpenInterval a b)) ∧
      borelSets (realMetricTopologicalSpace : V) ⊆ outerMeasureMeasurableSets ρ reals ∧
      ∀ A ⊆ (reals : V), ∃ U, A ⊆ U ∧ IsOuterMeasureMeasurable ρ reals U ∧
        ∀ D, IsOuterMeasureMeasurable ρ reals D → D ⊆ U \ A → ρ ‘ D = realZero := by
  have hOne : (1 : V) ∈ (ω : V) := ω_succ_closed zero_mem_ω
  obtain ⟨μ, ν, _, _, _, hν, hValBox, hMeas, hSigma, hMass, _⟩ :=
    exists_realBox_coverOuterMeasure_withCompletion hCC hOne
  obtain ⟨ρ, hρ, hVal, hLength, hIntervals, hBorel⟩ := hν.exists_realLinePullback hMeas hMass
  refine ⟨ρ, hρ, hLength, hIntervals, hBorel, ?_⟩
  intro A hA
  apply hρ.exists_measurableEnvelope_of_bijective_image realLineEmbedding_bijective hVal ?_ hA
  intro C hC
  obtain ⟨U, _, hCU, hUMeas, hGap⟩ :=
    hν.exists_realBox_borel_measurable_envelope hCC hOne hValBox hMeas hSigma hC
  exact ⟨U, hCU, hUMeas, hGap⟩

end LO.FirstOrder.SetTheory
