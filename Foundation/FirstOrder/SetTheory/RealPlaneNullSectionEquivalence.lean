module

public import Foundation.FirstOrder.SetTheory.RealPlaneReverseNullSections
public import Foundation.FirstOrder.SetTheory.RealPlaneOuterNullSectionMeasures

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Scalar and native-plane Lebesgue outer measures exist with the full
null-section equivalence for every Caratheodory-measurable plane set, and
with almost-everywhere measurable vertical sections. Nonzero section mass
includes infinite mass. The equivalent positive-threshold formulation is
also retained. Internal countable choice is used for the measures and
their disjoint-cover completion theorem, not for structural localization
or for the section-level estimates. -/
theorem exists_realPlane_nullSection_equivalence_measures (hCC : HasCountableChoice V) :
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
        (ν ‘ A = realZero ↔ ρ ‘ (realPlanePositiveSectionCoordinates ρ A) = realZero) ∧
        (ν ‘ A = realZero ↔ ∀ r, realLT realZero r →
          ρ ‘ (realPlaneSectionLevelCoordinates ρ A r) = realZero) ∧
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
  have hApprox : ∀ B, IsOuterMeasureMeasurable ν (realCoordinateSpace (2 : V)) B →
      ∀ δ, realLT realZero δ →
        ∃ D, D ⊆ realHalfOpenBoxes (2 : V) ∧ D ≤# (ω : V) ∧ B ⊆ ⋃ˢ D ∧
          (∀ E ∈ D, ∀ F ∈ D, E ≠ F → E ∩ F = ∅) ∧
          extendedNonnegativeRealLE (ν ‘ (⋃ˢ D \ B)) δ := by
    intro B hB δ hδ
    obtain ⟨D, hD, hCount, hCover, hDisjoint, _, _, hExcess⟩ :=
      (hCompletion B hB).2 δ hδ
    exact ⟨D, hD, hCount, hCover, hDisjoint, hExcess⟩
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
  have hIff : ν ‘ A = realZero ↔ ρ ‘ (realPlanePositiveSectionCoordinates ρ A) = realZero :=
    ⟨hForward A hA.1,
      hν.realPlane_value_zero_of_measurable_positiveSections_null hρ
        hBoxMeas hBoxMass hIntervals hInterval hv hVolume hVal hApprox hA⟩
  refine ⟨hIff, hIff.trans (realPlane_positiveSections_null_iff_levels_null hρ hρ), ?_⟩
  exact realPlane_sections_measurable_ae_of_source_null_sandwich hρ hS
    (fun B hB x hx ↦ hρ.realPlane_borelSection_measurable hIntervals hB hx)
    (fun B hB hNull ↦ hForward B (hS.1.subset_space B hB) hNull)
    (fun B hB ↦ (hCompletion B hB).1) hA

end LO.FirstOrder.SetTheory
