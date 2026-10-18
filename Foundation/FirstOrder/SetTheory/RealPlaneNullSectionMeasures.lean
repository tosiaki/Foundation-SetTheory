module

public import Foundation.FirstOrder.SetTheory.RealLineMeasure
public import Foundation.FirstOrder.SetTheory.RealBoxMeasureCompletion
public import Foundation.FirstOrder.SetTheory.RealPlaneRectangleNullSections

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Actual calibrated scalar and plane Lebesgue outer measures satisfy the
null-section criterion for rectangles and countable unions of source boxes.
The conclusion is deliberately restricted to this checked source-union class,
not to all Borel or completed-measurable plane sets. -/
theorem exists_realPlane_sourceUnion_nullSection_measures
    (hCC : HasCountableChoice V) :
    ∃ ρ ν,
      IsOuterMeasureOn ρ (reals : V) ∧
      IsOuterMeasureOn ν (realCoordinateSpace (2 : V)) ∧
      (∀ a ∈ (reals : V), ∀ b ∈ (reals : V),
        ρ ‘ (realHalfOpenInterval a b) = realHalfOpenSideLength a b) ∧
      (∀ a ∈ realCoordinateSpace (2 : V), ∀ b ∈ realCoordinateSpace (2 : V),
        ν ‘ (realHalfOpenBox (2 : V) a b) = realBoxVolume (2 : V) a b) ∧
      borelSets (realMetricTopologicalSpace : V) ⊆ outerMeasureMeasurableSets ρ reals ∧
      borelSets (topologicalPower (realMetricTopologicalSpace : V) (2 : V)) ⊆
        outerMeasureMeasurableSets ν (realCoordinateSpace (2 : V)) ∧
      (∀ A, IsOuterMeasureMeasurable ν (realCoordinateSpace (2 : V)) A →
        ∃ L ∈ borelSets (topologicalPower (realMetricTopologicalSpace : V) (2 : V)),
          ∃ U ∈ borelSets (topologicalPower (realMetricTopologicalSpace : V) (2 : V)),
            L ⊆ A ∧ A ⊆ U ∧ ν ‘ (U \ L) = realZero) ∧
      (∀ A ∈ realHalfOpenBoxes (2 : V),
        ν ‘ A = realZero ↔ ρ ‘ (realPlanePositiveSectionCoordinates ρ A) = realZero) ∧
      ∀ H, H ⊆ realHalfOpenBoxes (2 : V) → H ≤# (ω : V) →
        (ν ‘ (⋃ˢ H) = realZero ↔
          ρ ‘ (realPlanePositiveSectionCoordinates ρ (⋃ˢ H)) = realZero) := by
  obtain ⟨ρ, hρ, hInterval, _, hRealBorel⟩ := exists_realLine_LebesgueOuterMeasure hCC
  obtain ⟨μ, ν, _, _, _, hν, _, hMeas, _, hBoxMass, hCompletion⟩ :=
    exists_realBox_coverOuterMeasure_withCompletion hCC (by simp : (2 : V) ∈ (ω : V))
  refine ⟨ρ, ν, hρ, hν, hInterval, hBoxMass, hRealBorel,
    hν.realBox_borelSets_subset_measurable (by simp : (2 : V) ∈ (ω : V)) hMeas,
    (fun A hA ↦ (hCompletion A hA).1), ?_, ?_⟩
  · intro A hA
    exact hν.realHalfOpenBoxes_null_iff_positiveSectionCoordinates_null hρ hInterval hBoxMass hA
  · intro H hHB hCount
    exact hν.realHalfOpenBoxes_countable_union_null_iff_positiveSectionCoordinates_null
      hρ hInterval hBoxMass hHB hCount

end LO.FirstOrder.SetTheory
