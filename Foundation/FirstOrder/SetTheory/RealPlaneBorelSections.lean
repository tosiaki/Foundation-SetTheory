module

public import Foundation.FirstOrder.SetTheory.RealPlaneSections
public import Foundation.FirstOrder.SetTheory.RealBoxBorel
public import Foundation.FirstOrder.SetTheory.RealBoxSemiring
public import Foundation.FirstOrder.SetTheory.OuterMeasureSigmaAlgebra

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Scalar half-open intervals are differences of open lower rays. -/
theorem realHalfOpenInterval_mem_borelSets {a b : V} (ha : a ∈ (reals : V)) :
    realHalfOpenInterval a b ∈ borelSets (realMetricTopologicalSpace : V) := by
  have hS : IsSigmaAlgebraOfSubsetsOn (borelSets (realMetricTopologicalSpace : V)) reals := by
    simpa only [space_realMetricTopologicalSpace] using borelSets_isSigmaAlgebra (realMetricTopologicalSpace : V)
  have hLo := realMetricTopologicalSpace_isTopologicalSpace.open_mem_borelSets
    (realLowerOpenRay_mem_topology (V := V) b)
  have hHi := realMetricTopologicalSpace_isTopologicalSpace.open_mem_borelSets
    (realLowerOpenRay_mem_topology (V := V) a)
  have he : realHalfOpenInterval a b =
      realLowerOpenRay b ∩ ((reals : V) \ realLowerOpenRay a) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxR, hax, hxb⟩ := mem_realHalfOpenInterval.mp hx
      exact mem_inter_iff.mpr ⟨mem_realLowerOpenRay.mpr ⟨hxR, hxb⟩,
        mem_sdiff_iff.mpr ⟨hxR, fun hh ↦
          realLT_not_reverse_realLE (mem_realLowerOpenRay.mp hh).2 hax⟩⟩
    · intro hx
      obtain ⟨hxB, hxNot⟩ := mem_inter_iff.mp hx
      obtain ⟨hxR, hxb⟩ := mem_realLowerOpenRay.mp hxB
      have hNot : ¬ realLT x a := fun hxa ↦ (mem_sdiff_iff.mp hxNot).2
        (mem_realLowerOpenRay.mpr ⟨hxR, hxa⟩)
      exact mem_realHalfOpenInterval.mpr ⟨hxR, realLE_of_not_reverse_realLT ha hxR hNot, hxb⟩
  rw [he]
  exact hS.1.inter_mem _ hLo _ (hS.1.compl_mem _ hHi)

theorem realHalfOpenIntervals_subset_borelSets :
    (realHalfOpenIntervals : V) ⊆ borelSets (realMetricTopologicalSpace : V) := by
  intro I hI
  obtain ⟨a, ha, b, _, rfl⟩ := mem_realHalfOpenIntervals.mp hI
  exact realHalfOpenInterval_mem_borelSets ha

/-- Plane sets whose section at a fixed real coordinate belongs to a given
scalar sigma algebra themselves form a sigma algebra. This is choice-free. -/
theorem realPlane_sectionSigmaAlgebra {S x : V}
    (hS : IsSigmaAlgebraOfSubsetsOn S (reals : V)) (hx : x ∈ (reals : V)) :
    IsSigmaAlgebraOfSubsetsOn
      {A ∈ ℘ (realCoordinateSpace (2 : V)); realPlaneVerticalSection A x ∈ S}
      (realCoordinateSpace (2 : V)) := by
  let D : V := {A ∈ ℘ (realCoordinateSpace (2 : V)); realPlaneVerticalSection A x ∈ S}
  have hD (A : V) : A ∈ D ↔ A ⊆ realCoordinateSpace (2 : V) ∧
      realPlaneVerticalSection A x ∈ S := by simp only [D, mem_sep_iff, mem_power_iff]
  change IsSigmaAlgebraOfSubsetsOn D (realCoordinateSpace (2 : V))
  refine ⟨⟨fun A hA ↦ ((hD A).mp hA).1, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · apply (hD ∅).mpr
    exact ⟨empty_subset _, (realPlaneVerticalSection_empty x).symm ▸ hS.1.empty_mem⟩
  · apply (hD _).mpr
    exact ⟨subset_refl _, (realPlaneVerticalSection_space hx).symm ▸ hS.1.space_mem⟩
  · intro A hA B hB
    obtain ⟨hAX, hAS⟩ := (hD A).mp hA
    obtain ⟨hBX, hBS⟩ := (hD B).mp hB
    apply (hD _).mpr
    refine ⟨fun y hy ↦ (mem_union_iff.mp hy).elim (hAX y) (hBX y), ?_⟩
    rw [realPlaneVerticalSection_union]
    exact hS.1.union_mem _ hAS _ hBS
  · intro A hA B hB
    obtain ⟨hAX, hAS⟩ := (hD A).mp hA
    obtain ⟨_, hBS⟩ := (hD B).mp hB
    apply (hD _).mpr
    refine ⟨fun y hy ↦ hAX y (mem_inter_iff.mp hy).1, ?_⟩
    rw [realPlaneVerticalSection_inter]
    exact hS.1.inter_mem _ hAS _ hBS
  · intro A hA
    obtain ⟨_, hAS⟩ := (hD A).mp hA
    apply (hD _).mpr
    refine ⟨fun y hy ↦ (mem_sdiff_iff.mp hy).1, ?_⟩
    rw [realPlaneVerticalSection_complement hx]
    exact hS.1.compl_mem _ hAS
  · intro H hHD hCount
    apply (hD _).mpr
    refine ⟨?_, ?_⟩
    · intro y hy
      obtain ⟨A, hA, hyA⟩ := mem_sUnion_iff.mp hy
      exact ((hD A).mp (hHD A hA)).1 y hyA
    · rw [realPlaneVerticalSection_sUnion]
      apply hS.2 _ ?_ (realPlaneSectionFamily_cardLE_omega hCount x)
      intro C hC
      obtain ⟨A, hA, rfl⟩ := mem_realPlaneSectionFamily.mp hC
      exact ((hD A).mp (hHD A hA)).2

/-- Scalar sigma-algebra closure of source sections lifts to every set in
the plane-box-generated sigma algebra. No countable choice is used. -/
theorem realPlaneVerticalSection_mem_of_generatedSigma {S A x : V}
    (hS : IsSigmaAlgebraOfSubsetsOn S (reals : V))
    (hIntervals : (realHalfOpenIntervals : V) ⊆ S) (hx : x ∈ (reals : V))
    (hA : A ∈ generatedSigmaAlgebra (realHalfOpenBoxes (2 : V)) (realCoordinateSpace (2 : V))) :
    realPlaneVerticalSection A x ∈ S := by
  have hInside := generatedSigmaAlgebra_least (realPlane_sectionSigmaAlgebra hS hx) (by
    intro C hC
    exact mem_sep_iff.mpr ⟨mem_power_iff.mpr ((realHalfOpenBoxes_isSemiring
      (by simp : (2 : V) ∈ (ω : V))).1 C hC),
      hIntervals _ (realPlaneVerticalSection_mem_realHalfOpenIntervals hC x)⟩)
  exact (mem_sep_iff.mp (hInside A hA)).2

/-- Every vertical section of a native Borel plane set is a scalar Borel set.
The stronger all-coordinate statement is appropriate for Borel sets, not
for arbitrary sets in the completed plane measure. -/
theorem realPlaneVerticalSection_mem_borelSets {A x : V}
    (hA : A ∈ borelSets (topologicalPower (realMetricTopologicalSpace : V) (2 : V)))
    (hx : x ∈ (reals : V)) :
    realPlaneVerticalSection A x ∈ borelSets (realMetricTopologicalSpace : V) := by
  have hS : IsSigmaAlgebraOfSubsetsOn (borelSets (realMetricTopologicalSpace : V)) reals := by
    simpa only [space_realMetricTopologicalSpace] using borelSets_isSigmaAlgebra (realMetricTopologicalSpace : V)
  apply realPlaneVerticalSection_mem_of_generatedSigma hS realHalfOpenIntervals_subset_borelSets hx
  simpa only [realHalfOpenBoxes_generatedSigmaAlgebra_eq_borelSets (by simp : (2 : V) ∈ (ω : V))] using hA

/-- Borel plane sections are measurable for every scalar outer measure
that measures all source intervals. -/
theorem IsOuterMeasureOn.realPlane_borelSection_measurable {ν A x : V}
    (hν : IsOuterMeasureOn ν (reals : V))
    (hIntervals : ∀ I ∈ (realHalfOpenIntervals : V), IsOuterMeasureMeasurable ν reals I)
    (hA : A ∈ borelSets (topologicalPower (realMetricTopologicalSpace : V) (2 : V)))
    (hx : x ∈ (reals : V)) :
    IsOuterMeasureMeasurable ν reals (realPlaneVerticalSection A x) := by
  apply mem_outerMeasureMeasurableSets.mp
  apply realPlaneVerticalSection_mem_of_generatedSigma hν.measurableSets_isSigmaAlgebra
    (fun I hI ↦ mem_outerMeasureMeasurableSets.mpr (hIntervals I hI)) hx
  simpa only [realHalfOpenBoxes_generatedSigmaAlgebra_eq_borelSets (by simp : (2 : V) ∈ (ω : V))] using hA

end LO.FirstOrder.SetTheory
