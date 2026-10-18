module

public import Foundation.FirstOrder.SetTheory.RealPlaneNullSections

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Outside the coordinates where A has nonzero outer-length sections,
containment in A union B bounds each section of D by the section of B.
Consequently every D level coordinate lies in the positive support of A
or in the same level of B. This holds at every internal threshold, including
infinite thresholds, without section measurability assumptions. -/
theorem IsOuterMeasureOn.realPlane_section_level_subset_positive_union_level
    {μ D A B r : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hDAB : D ⊆ A ∪ B) :
    realPlaneSectionLevelCoordinates μ D r ⊆
      realPlanePositiveSectionCoordinates μ A ∪ realPlaneSectionLevelCoordinates μ B r := by
  classical
  intro x hx
  obtain ⟨hxR, hLevel⟩ := mem_realPlaneSectionLevelCoordinates.mp hx
  apply mem_union_iff.mpr
  by_cases hxPositive : x ∈ realPlanePositiveSectionCoordinates μ A
  · exact Or.inl hxPositive
  · have hZero : μ ‘ (realPlaneVerticalSection A x) = realZero := by
      by_contra hNe
      exact hxPositive (mem_realPlanePositiveSectionCoordinates.mpr ⟨hxR, hNe⟩)
    have hSectionSub : realPlaneVerticalSection D x ⊆
        realPlaneVerticalSection A x ∪ realPlaneVerticalSection B x := by
      rw [← realPlaneVerticalSection_union]
      exact realPlaneVerticalSection_mono hDAB
    have hUnionSub : realPlaneVerticalSection A x ∪ realPlaneVerticalSection B x ⊆
        (reals : V) := fun y hy ↦ (mem_union_iff.mp hy).elim
      (realPlaneVerticalSection_subset_reals A x y) (realPlaneVerticalSection_subset_reals B x y)
    have hMono := hμ.2.2.1 _ (realPlaneVerticalSection_subset_reals D x) _ hUnionSub hSectionSub
    have hSub := hμ.2.2.2.1 _ (realPlaneVerticalSection_subset_reals A x)
      _ (realPlaneVerticalSection_subset_reals B x)
    have hBMass := hμ.value_mem (realPlaneVerticalSection_subset_reals B x)
    rw [hZero, extendedNonnegativeRealAdd_comm zero_mem_extendedNonnegativeReals hBMass,
      extendedNonnegativeRealAdd_zero_right hBMass] at hSub
    exact Or.inr (mem_realPlaneSectionLevelCoordinates.mpr
      ⟨hxR, extendedNonnegativeRealLE_trans hLevel (extendedNonnegativeRealLE_trans hMono hSub)⟩)

/-- A null positive-section support may be discarded in a section-level
outer-mass comparison. Neither level set is assumed measurable, and all
outer masses and thresholds may be infinite. -/
theorem IsOuterMeasureOn.realPlane_section_level_outerMass_le_of_null_positive
    {μ D A B r : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hDAB : D ⊆ A ∪ B)
    (hNull : μ ‘ (realPlanePositiveSectionCoordinates μ A) = realZero) :
    extendedNonnegativeRealLE (μ ‘ (realPlaneSectionLevelCoordinates μ D r))
      (μ ‘ (realPlaneSectionLevelCoordinates μ B r)) := by
  have hASub : realPlanePositiveSectionCoordinates μ A ⊆ (reals : V) := sep_subset
  have hBSub : realPlaneSectionLevelCoordinates μ B r ⊆ (reals : V) := sep_subset
  have hUnionSub : realPlanePositiveSectionCoordinates μ A ∪
      realPlaneSectionLevelCoordinates μ B r ⊆ (reals : V) :=
    fun x hx ↦ (mem_union_iff.mp hx).elim (hASub x) (hBSub x)
  have hMono := hμ.2.2.1 _ (show realPlaneSectionLevelCoordinates μ D r ⊆ (reals : V) from sep_subset)
    _ hUnionSub (hμ.realPlane_section_level_subset_positive_union_level hDAB)
  have hSub := hμ.2.2.2.1 _ hASub _ hBSub
  have hBMass := hμ.value_mem hBSub
  rw [hNull, extendedNonnegativeRealAdd_comm zero_mem_extendedNonnegativeReals hBMass,
    extendedNonnegativeRealAdd_zero_right hBMass] at hSub
  exact extendedNonnegativeRealLE_trans hMono hSub

end LO.FirstOrder.SetTheory
