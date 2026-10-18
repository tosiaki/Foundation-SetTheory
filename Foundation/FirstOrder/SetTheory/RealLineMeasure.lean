module

public import Foundation.FirstOrder.SetTheory.RealLineIntervals
public import Foundation.FirstOrder.SetTheory.OuterMeasureImageTransport
public import Foundation.FirstOrder.SetTheory.RealBoxMeasureCompletion

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- On the scalar real line, measurability of all bounded half-open intervals
already implies Borel measurability. The rational network uses no choice. -/
theorem IsOuterMeasureOn.realBorel_subset_measurable_of_halfOpenIntervals {ρ : V}
    (hρ : IsOuterMeasureOn ρ (reals : V))
    (hIntervals : ∀ a ∈ (reals : V), ∀ b ∈ (reals : V),
      IsOuterMeasureMeasurable ρ reals (realHalfOpenInterval a b)) :
    borelSets (realMetricTopologicalSpace : V) ⊆ outerMeasureMeasurableSets ρ reals := by
  apply borelSets_least
  · simpa only [space_realMetricTopologicalSpace] using hρ.measurableSets_isSigmaAlgebra
  · intro U hU
    let H := {J ∈ (rationalRealHalfOpenIntervals : V); J ⊆ U}
    have hH : H ⊆ (rationalRealHalfOpenIntervals : V) := sep_subset
    have hCount : H ≤# (ω : V) :=
      (cardLE_of_subset hH).trans rationalRealHalfOpenIntervals_cardLE_omega
    have hUnion : ⋃ˢ H = U := by
      ext x
      constructor
      · intro hx
        obtain ⟨J, hJ, hxJ⟩ := mem_sUnion_iff.mp hx
        exact (mem_sep_iff.mp hJ).2 x hxJ
      · intro hx
        obtain ⟨J, hJ, hxJ, hJU⟩ := realMetricTopology_refines_rationalRealHalfOpenIntervals hU hx
        exact mem_sUnion_iff.mpr ⟨J, mem_sep_iff.mpr ⟨hJ, hJU⟩, hxJ⟩
    have hHM : H ⊆ outerMeasureMeasurableSets ρ reals := by
      intro J hJ
      obtain ⟨p, hp, q, hq, rfl⟩ := mem_rationalRealHalfOpenIntervals.mp (hH J hJ)
      exact mem_outerMeasureMeasurableSets.mpr
        (hIntervals _ (realOfRational_mem_reals hp) _ (realOfRational_mem_reals hq))
    exact hUnion ▸ hρ.measurableSets_isSigmaAlgebra.2 H hHM hCount

/-- Transport any exact-length native R^1 outer measure to the scalar line.
The transport and Borel bridge are internal ZF and need no countable choice. -/
theorem IsOuterMeasureOn.exists_realLinePullback {ν : V}
    (hν : IsOuterMeasureOn ν (realCoordinateSpace (1 : V)))
    (hMeas : ∀ C ∈ realHalfOpenBoxes (1 : V),
      IsOuterMeasureMeasurable ν (realCoordinateSpace (1 : V)) C)
    (hMass : ∀ a ∈ realCoordinateSpace (1 : V), ∀ b ∈ realCoordinateSpace (1 : V),
      ν ‘ (realHalfOpenBox (1 : V) a b) = realBoxVolume (1 : V) a b) :
    ∃ ρ, IsOuterMeasureOn ρ (reals : V) ∧
      (∀ A ⊆ (reals : V), ρ ‘ A = ν ‘ ((realLineEmbedding : V) “ A)) ∧
      (∀ a ∈ (reals : V), ∀ b ∈ (reals : V),
        ρ ‘ (realHalfOpenInterval a b) = realHalfOpenSideLength a b) ∧
      (∀ a ∈ (reals : V), ∀ b ∈ (reals : V),
        IsOuterMeasureMeasurable ρ reals (realHalfOpenInterval a b)) ∧
      borelSets (realMetricTopologicalSpace : V) ⊆ outerMeasureMeasurableSets ρ reals := by
  obtain ⟨ρ, hρ, hVal⟩ := hν.exists_imagePullback realLineEmbedding_mem
  have hIntervals : ∀ a ∈ (reals : V), ∀ b ∈ (reals : V),
      IsOuterMeasureMeasurable ρ reals (realHalfOpenInterval a b) := by
    intro a ha b hb
    apply hρ.measurable_of_injective_image realLineEmbedding_mem realLineEmbedding_injective
      hVal (fun x hx ↦ (mem_realHalfOpenInterval.mp hx).1)
    rw [realLineEmbedding_image_halfOpenInterval ha hb]
    exact hMeas _ (mem_realHalfOpenBoxes.mpr (Or.inr
      ⟨realLinePoint a, realLinePoint_mem ha, realLinePoint b, realLinePoint_mem hb, rfl⟩))
  refine ⟨ρ, hρ, hVal, ?_, hIntervals,
    hρ.realBorel_subset_measurable_of_halfOpenIntervals hIntervals⟩
  intro a ha b hb
  rw [hVal _ (fun x hx ↦ (mem_realHalfOpenInterval.mp hx).1),
    realLineEmbedding_image_halfOpenInterval ha hb,
    hMass _ (realLinePoint_mem ha) _ (realLinePoint_mem hb), realLineBoxVolume ha hb]

/-- Scalar Lebesgue outer measure exists, with exact bounded interval lengths
and every scalar Borel set measurable. Only internal countable choice is used. -/
theorem exists_realLine_LebesgueOuterMeasure (hCC : HasCountableChoice V) :
    ∃ ρ, IsOuterMeasureOn ρ (reals : V) ∧
      (∀ a ∈ (reals : V), ∀ b ∈ (reals : V),
        ρ ‘ (realHalfOpenInterval a b) = realHalfOpenSideLength a b) ∧
      (∀ a ∈ (reals : V), ∀ b ∈ (reals : V),
        IsOuterMeasureMeasurable ρ reals (realHalfOpenInterval a b)) ∧
      borelSets (realMetricTopologicalSpace : V) ⊆ outerMeasureMeasurableSets ρ reals := by
  obtain ⟨μ, ν, _, _, _, hν, _, hMeas, _, hMass, _⟩ :=
    exists_realBox_coverOuterMeasure_withCompletion hCC (ω_succ_closed zero_mem_ω)
  obtain ⟨ρ, hρ, _, hLength, hIntervals, hBorel⟩ := hν.exists_realLinePullback hMeas hMass
  exact ⟨ρ, hρ, hLength, hIntervals, hBorel⟩

/-- The corresponding genuine measure on the complete Caratheodory sigma
algebra agrees with the scalar outer measure, in particular on intervals. -/
theorem exists_realLine_LebesgueMeasure (hCC : HasCountableChoice V) :
    ∃ ρ μ, IsOuterMeasureOn ρ (reals : V) ∧
      IsExtendedMeasureOn μ (outerMeasureMeasurableSets ρ reals) reals ∧
      (∀ A ∈ outerMeasureMeasurableSets ρ reals, μ ‘ A = ρ ‘ A) ∧
      (∀ a ∈ (reals : V), ∀ b ∈ (reals : V),
        μ ‘ (realHalfOpenInterval a b) = realHalfOpenSideLength a b) ∧
      borelSets (realMetricTopologicalSpace : V) ⊆ outerMeasureMeasurableSets ρ reals := by
  obtain ⟨ρ, hρ, hLength, hIntervals, hBorel⟩ := exists_realLine_LebesgueOuterMeasure hCC
  obtain ⟨μ, hμ, _, hVal⟩ := hρ.exists_inducedExtendedMeasure
  refine ⟨ρ, μ, hρ, hμ, hVal, ?_, hBorel⟩
  intro a ha b hb
  exact (hVal _ (mem_outerMeasureMeasurableSets.mpr (hIntervals a ha b hb))).trans
    (hLength a ha b hb)

end LO.FirstOrder.SetTheory
