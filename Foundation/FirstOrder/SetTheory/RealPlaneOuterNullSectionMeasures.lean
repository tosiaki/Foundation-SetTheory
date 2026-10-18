module

public import Foundation.FirstOrder.SetTheory.RealPlaneOuterNullSections
public import Foundation.FirstOrder.SetTheory.RealPlaneNullSectionCompletion
public import Foundation.FirstOrder.SetTheory.RealPlaneNullSectionMeasures
public import Foundation.FirstOrder.SetTheory.RealPlaneBorelSections

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Actual scalar and native-plane Lebesgue outer measures have the forward
null-section property for every outer-null plane set, and almost-everywhere
measurable sections for every completed-measurable plane set. Internal
countable choice is used only to obtain the underlying measures and their
Borel null sandwiches. The reverse null-section implication is not asserted. -/
theorem exists_realPlane_outerNullSection_measures (hCC : HasCountableChoice V) :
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
      (∀ A ⊆ realCoordinateSpace (2 : V), ν ‘ A = realZero →
        ρ ‘ (realPlanePositiveSectionCoordinates ρ A) = realZero) ∧
      ∀ A, IsOuterMeasureMeasurable ν (realCoordinateSpace (2 : V)) A →
        ∃ N ⊆ (reals : V), ρ ‘ N = realZero ∧
          IsOuterMeasureMeasurable ρ reals N ∧
          ∀ x ∈ (reals : V), x ∉ N →
            IsOuterMeasureMeasurable ρ reals (realPlaneVerticalSection A x) := by
  obtain ⟨ρ, hρ, hInterval, hIntervalMeas, hRealBorel⟩ :=
    exists_realLine_LebesgueOuterMeasure hCC
  have hIntervals : ∀ I ∈ (realHalfOpenIntervals : V),
      IsOuterMeasureMeasurable ρ reals I := by
    intro I hI
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_realHalfOpenIntervals.mp hI
    exact hIntervalMeas a ha b hb
  have hTwo : (2 : V) ∈ (ω : V) := by simp
  obtain ⟨v, ν, hv, _, hVolume, hν, hVal, hBoxMeas, _, hBoxMass, hCompletion⟩ :=
    exists_realBox_coverOuterMeasure_withCompletion hCC hTwo
  have hForward : ∀ A ⊆ realCoordinateSpace (2 : V), ν ‘ A = realZero →
      ρ ‘ (realPlanePositiveSectionCoordinates ρ A) = realZero := by
    intro A hA hNull
    exact hρ.realPlane_positiveSections_null_of_cover_value_zero
      hIntervals hInterval hv hVolume hVal hA hNull
  have hS : IsSigmaAlgebraOfSubsetsOn
      (borelSets (topologicalPower (realMetricTopologicalSpace : V) (2 : V)))
      (realCoordinateSpace (2 : V)) := by
    rw [← realHalfOpenBoxes_generatedSigmaAlgebra_eq_borelSets hTwo]
    exact generatedSigmaAlgebra_isSigmaAlgebra _ _
  refine ⟨ρ, ν, hρ, hν, hInterval, hBoxMass, hRealBorel,
    hν.realBox_borelSets_subset_measurable hTwo hBoxMeas, hForward, ?_⟩
  intro A hA
  exact realPlane_sections_measurable_ae_of_source_null_sandwich hρ hS
    (fun B hB x hx ↦ hρ.realPlane_borelSection_measurable hIntervals hB hx)
    (fun B hB hNull ↦ hForward B (hS.1.subset_space B hB) hNull)
    (fun B hB ↦ (hCompletion B hB).1) hA

end LO.FirstOrder.SetTheory
