module

public import Foundation.FirstOrder.SetTheory.RealPlaneNullSections
public import Foundation.FirstOrder.SetTheory.MeasureFiniteAdditivity

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Binary unions of outer-null sets are outer-null. The pieces need not
be measurable, and no internal choice principle is needed. -/
theorem IsOuterMeasureOn.null_union {ν X A B : V}
    (hν : IsOuterMeasureOn ν X) (hA : A ⊆ X) (hB : B ⊆ X)
    (hNullA : ν ‘ A = realZero) (hNullB : ν ‘ B = realZero) :
    ν ‘ (A ∪ B) = realZero := by
  have hUnion : A ∪ B ⊆ X := fun x hx ↦
    (mem_union_iff.mp hx).elim (hA x) (hB x)
  have hSub := hν.2.2.2.1 A hA B hB
  rw [hNullA, hNullB,
    extendedNonnegativeRealAdd_zero_right zero_mem_extendedNonnegativeReals] at hSub
  exact extendedNonnegativeRealLE_antisymm hSub
    (zero_extendedNonnegativeRealLE (hν.value_mem hUnion))

/-- A section between a measurable lower section and an upper section is
measurable whenever their gap has zero scalar outer measure. The exceptional
coordinates are defined using outer measure, so no measurability of the gap
section is assumed. -/
theorem IsOuterMeasureOn.realPlane_section_measurable_off_null_sandwich_gap
    {μ A L U x : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hL : IsOuterMeasureMeasurable μ reals (realPlaneVerticalSection L x))
    (hLA : L ⊆ A) (hAU : A ⊆ U) (hx : x ∈ (reals : V))
    (hxNot : x ∉ realPlanePositiveSectionCoordinates μ (U \ L)) :
    IsOuterMeasureMeasurable μ reals (realPlaneVerticalSection A x) := by
  have hNull : μ ‘ (realPlaneVerticalSection (U \ L) x) = realZero := by
    by_contra hNe
    exact hxNot (mem_realPlanePositiveSectionCoordinates.mpr ⟨hx, hNe⟩)
  apply hμ.measurable_of_null_sandwich hL
    (realPlaneVerticalSection_subset_reals U x)
    (realPlaneVerticalSection_mono hLA) (realPlaneVerticalSection_mono hAU)
  simpa only [realPlaneVerticalSection_diff] using hNull

/-- Conditional completion transfer of the null-section criterion.
The criterion must already hold for every member of the source sigma
algebra, not merely for rectangles or countable unions of rectangles.
This theorem does not establish the missing arbitrary-Borel criterion. -/
theorem IsOuterMeasureOn.realPlane_null_iff_positiveSectionCoordinates_null_of_source_null_sandwich
    {ν μ S A : V} (hν : IsOuterMeasureOn ν (realCoordinateSpace (2 : V)))
    (hμ : IsOuterMeasureOn μ (reals : V))
    (hS : IsSigmaAlgebraOfSubsetsOn S (realCoordinateSpace (2 : V)))
    (hCriterion : ∀ B ∈ S,
      ν ‘ B = realZero ↔ μ ‘ (realPlanePositiveSectionCoordinates μ B) = realZero)
    (hSandwich : ∀ B, IsOuterMeasureMeasurable ν (realCoordinateSpace (2 : V)) B →
      ∃ L ∈ S, ∃ U ∈ S, L ⊆ B ∧ B ⊆ U ∧ ν ‘ (U \ L) = realZero)
    (hA : IsOuterMeasureMeasurable ν (realCoordinateSpace (2 : V)) A) :
    ν ‘ A = realZero ↔ μ ‘ (realPlanePositiveSectionCoordinates μ A) = realZero := by
  obtain ⟨L, hL, U, hU, hLA, hAU, hGapNull⟩ := hSandwich A hA
  have hLX := hS.1.subset_space L hL
  have hUX := hS.1.subset_space U hU
  have hGapX : U \ L ⊆ realCoordinateSpace (2 : V) :=
    fun x hx ↦ hUX x (mem_sdiff_iff.mp hx).1
  have hDecomposition : L ∪ (U \ L) = U := by
    have hLU := subset_trans hLA hAU
    ext x
    simp only [mem_union_iff, mem_sdiff_iff]
    constructor
    · exact fun hx ↦ hx.elim (hLU x) (fun hh ↦ hh.1)
    · intro hx
      by_cases hxL : x ∈ L
      · exact Or.inl hxL
      · exact Or.inr ⟨hx, hxL⟩
  have hLift : ν ‘ L = realZero → ν ‘ U = realZero := by
    intro hNullL
    simpa only [hDecomposition] using hν.null_union hLX hGapX hNullL hGapNull
  constructor
  · intro hNullA
    have hNullU := hLift (hν.value_zero_of_subset_null hA.1 hLA hNullA)
    exact hμ.value_zero_of_subset_null
      (show realPlanePositiveSectionCoordinates μ U ⊆ (reals : V) from sep_subset)
      (realPlanePositiveSectionCoordinates_mono hμ hAU)
      ((hCriterion U hU).mp hNullU)
  · intro hNullSections
    have hNullLSections := hμ.value_zero_of_subset_null
      (show realPlanePositiveSectionCoordinates μ A ⊆ (reals : V) from sep_subset)
      (realPlanePositiveSectionCoordinates_mono hμ hLA) hNullSections
    exact hν.value_zero_of_subset_null hUX hAU (hLift ((hCriterion L hL).mpr hNullLSections))

/-- Positive-threshold formulation of the conditional completion criterion.
The source-sigma-algebra criterion is still an explicit hypothesis. -/
theorem IsOuterMeasureOn.realPlane_null_iff_section_levels_null_of_source_null_sandwich
    {ν μ S A : V} (hν : IsOuterMeasureOn ν (realCoordinateSpace (2 : V)))
    (hμ : IsOuterMeasureOn μ (reals : V))
    (hS : IsSigmaAlgebraOfSubsetsOn S (realCoordinateSpace (2 : V)))
    (hCriterion : ∀ B ∈ S,
      ν ‘ B = realZero ↔ μ ‘ (realPlanePositiveSectionCoordinates μ B) = realZero)
    (hSandwich : ∀ B, IsOuterMeasureMeasurable ν (realCoordinateSpace (2 : V)) B →
      ∃ L ∈ S, ∃ U ∈ S, L ⊆ B ∧ B ⊆ U ∧ ν ‘ (U \ L) = realZero)
    (hA : IsOuterMeasureMeasurable ν (realCoordinateSpace (2 : V)) A) :
    ν ‘ A = realZero ↔ ∀ r, realLT realZero r →
      μ ‘ (realPlaneSectionLevelCoordinates μ A r) = realZero :=
  (hν.realPlane_null_iff_positiveSectionCoordinates_null_of_source_null_sandwich
    hμ hS hCriterion hSandwich hA).trans (realPlane_positiveSections_null_iff_levels_null hμ hμ)

/-- Conditional almost-everywhere section measurability for completed
plane sets. Source sections must be scalar-measurable, and source plane-null
sets must have almost-everywhere-null sections. The exceptional set is the
positive-section-coordinate set of the source null gap supplied by a sandwich.
No new choice assumption is used; the sandwich hypothesis remains explicit. -/
theorem realPlane_sections_measurable_ae_of_source_null_sandwich {ν μ S A : V}
    (hμ : IsOuterMeasureOn μ (reals : V))
    (hS : IsSigmaAlgebraOfSubsetsOn S (realCoordinateSpace (2 : V)))
    (hSections : ∀ B ∈ S, ∀ x ∈ (reals : V),
      IsOuterMeasureMeasurable μ reals (realPlaneVerticalSection B x))
    (hForward : ∀ B ∈ S, ν ‘ B = realZero →
      μ ‘ (realPlanePositiveSectionCoordinates μ B) = realZero)
    (hSandwich : ∀ B, IsOuterMeasureMeasurable ν (realCoordinateSpace (2 : V)) B →
      ∃ L ∈ S, ∃ U ∈ S, L ⊆ B ∧ B ⊆ U ∧ ν ‘ (U \ L) = realZero)
    (hA : IsOuterMeasureMeasurable ν (realCoordinateSpace (2 : V)) A) :
    ∃ N ⊆ (reals : V), μ ‘ N = realZero ∧
      IsOuterMeasureMeasurable μ reals N ∧
      ∀ x ∈ (reals : V), x ∉ N →
        IsOuterMeasureMeasurable μ reals (realPlaneVerticalSection A x) := by
  obtain ⟨L, hL, U, hU, hLA, hAU, hGapNull⟩ := hSandwich A hA
  have hGap : U \ L ∈ S := hS.1.diff_mem hU hL
  have hNull := hForward _ hGap hGapNull
  refine ⟨realPlanePositiveSectionCoordinates μ (U \ L), sep_subset,
    hNull, hμ.measurable_of_value_zero sep_subset hNull, ?_⟩
  intro x hx hxNot
  exact hμ.realPlane_section_measurable_off_null_sandwich_gap
    (hSections L hL x hx) hLA hAU hx hxNot

end LO.FirstOrder.SetTheory
