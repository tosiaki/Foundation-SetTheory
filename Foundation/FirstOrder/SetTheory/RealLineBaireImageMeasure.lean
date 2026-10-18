module

public import Foundation.FirstOrder.SetTheory.RealLineMeasurableEnvelope
public import Foundation.FirstOrder.SetTheory.BaireImageMeasurability

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A continuous Baire image in the scalar real line is measurable for any
outer measure with measurable Borel sets and arbitrary-set measurable
envelopes. The envelopes are the only regularity input about the measure. -/
theorem IsContinuousMap.realLine_measurable_range_of_envelopes {f ρ : V}
    (hf : IsContinuousMap f (baireSpace : V) (realMetricTopologicalSpace : V))
    (hρ : IsOuterMeasureOn ρ (reals : V)) (hCC : HasCountableChoice V)
    (hBorel : borelSets (realMetricTopologicalSpace : V) ⊆ outerMeasureMeasurableSets ρ reals)
    (hEnvelope : ∀ A ⊆ (reals : V), ∃ U, A ⊆ U ∧ IsOuterMeasureMeasurable ρ reals U ∧
      ∀ D, IsOuterMeasureMeasurable ρ reals D → D ⊆ U \ A → ρ ‘ D = realZero) :
    IsOuterMeasureMeasurable ρ reals (range f) := by
  have hT := realMetricTopologicalSpace_isTopologicalSpace (V := V)
  have hHaus : IsHausdorff (realMetricTopologicalSpace : V) :=
    Metric.topologicalSpace_isHausdorff realMetricSpace_isMetricSpace
  have hMeasure : IsOuterMeasureOn ρ (Topology.space (realMetricTopologicalSpace : V)) := by
    simpa only [space_realMetricTopologicalSpace] using hρ
  have hClosed : ∀ C, IsClosed (realMetricTopologicalSpace : V) C →
      IsOuterMeasureMeasurable ρ (Topology.space (realMetricTopologicalSpace : V)) C := by
    intro C hC
    simpa only [space_realMetricTopologicalSpace] using
      mem_outerMeasureMeasurableSets.mp (hBorel C (hT.closed_mem_borelSets hC))
  have hEnvelopes : ∀ A ⊆ Topology.space (realMetricTopologicalSpace : V),
      ∃ U, A ⊆ U ∧ IsOuterMeasureMeasurable ρ (Topology.space (realMetricTopologicalSpace : V)) U ∧
        ∀ D, IsOuterMeasureMeasurable ρ (Topology.space (realMetricTopologicalSpace : V)) D →
          D ⊆ U \ A → ρ ‘ D = realZero := by
    simpa only [space_realMetricTopologicalSpace] using hEnvelope
  simpa only [space_realMetricTopologicalSpace] using
    hf.measurable_range_of_measurable_envelopes hT hHaus hMeasure hCC hClosed hEnvelopes

/-- The calibrated scalar Lebesgue outer measure admits every continuous
Baire image as a Caratheodory-measurable set. The interval normalization
and Borel measurability of the previously constructed measure are retained. -/
theorem exists_realLine_LebesgueOuterMeasure_measurable_baireImages
    (hCC : HasCountableChoice V) :
    ∃ ρ, IsOuterMeasureOn ρ (reals : V) ∧
      (∀ a ∈ (reals : V), ∀ b ∈ (reals : V),
        ρ ‘ (realHalfOpenInterval a b) = realHalfOpenSideLength a b) ∧
      (∀ a ∈ (reals : V), ∀ b ∈ (reals : V),
        IsOuterMeasureMeasurable ρ reals (realHalfOpenInterval a b)) ∧
      borelSets (realMetricTopologicalSpace : V) ⊆ outerMeasureMeasurableSets ρ reals ∧
      ∀ A, (∃ f, IsContinuousMap f (baireSpace : V) (realMetricTopologicalSpace : V) ∧ range f = A) →
        IsOuterMeasureMeasurable ρ reals A := by
  obtain ⟨ρ, hρ, hLength, hIntervals, hBorel, hEnvelope⟩ :=
    exists_realLine_LebesgueOuterMeasure_withMeasurableEnvelopes hCC
  refine ⟨ρ, hρ, hLength, hIntervals, hBorel, ?_⟩
  rintro A ⟨f, hf, rfl⟩
  exact hf.realLine_measurable_range_of_envelopes hρ hCC hBorel hEnvelope

/-- The corresponding complete extended-valued Lebesgue measure has every
continuous image of Baire space in its measurable domain. This includes
unbounded images and images of infinite measure. Only countable choice is
assumed in the internal set theory, not full or dependent choice. -/
theorem exists_realLine_LebesgueMeasure_measurable_baireImages
    (hCC : HasCountableChoice V) :
    ∃ ρ μ, IsOuterMeasureOn ρ (reals : V) ∧
      IsExtendedMeasureOn μ (outerMeasureMeasurableSets ρ reals) reals ∧
      (∀ A ∈ outerMeasureMeasurableSets ρ reals, μ ‘ A = ρ ‘ A) ∧
      (∀ a ∈ (reals : V), ∀ b ∈ (reals : V),
        μ ‘ (realHalfOpenInterval a b) = realHalfOpenSideLength a b) ∧
      borelSets (realMetricTopologicalSpace : V) ⊆ outerMeasureMeasurableSets ρ reals ∧
      ∀ A, (∃ f, IsContinuousMap f (baireSpace : V) (realMetricTopologicalSpace : V) ∧ range f = A) →
        A ∈ outerMeasureMeasurableSets ρ reals := by
  obtain ⟨ρ, hρ, hLength, hIntervals, hBorel, hImages⟩ :=
    exists_realLine_LebesgueOuterMeasure_measurable_baireImages hCC
  obtain ⟨μ, hμ, _, hValue⟩ := hρ.exists_inducedExtendedMeasure
  refine ⟨ρ, μ, hρ, hμ, hValue, ?_, hBorel,
    fun A hA ↦ mem_outerMeasureMeasurableSets.mpr (hImages A hA)⟩
  intro a ha b hb
  exact (hValue _ (mem_outerMeasureMeasurableSets.mpr (hIntervals a ha b hb))).trans
    (hLength a ha b hb)

end LO.FirstOrder.SetTheory
