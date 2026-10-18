module

public import Foundation.FirstOrder.SetTheory.RealLineIntervals
public import Foundation.FirstOrder.SetTheory.RealPlaneNullSections

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Two-dimensional native box volume factors into the two clipped scalar
interval lengths. Successor factorization includes every degenerate case. -/
theorem realBoxVolume_two_dimension {a b : V}
    (ha : a ∈ realCoordinateSpace (2 : V)) (hb : b ∈ realCoordinateSpace (2 : V)) :
    realBoxVolume (2 : V) a b =
      realMul (realHalfOpenSideLength (a ‘ (0 : V)) (b ‘ (0 : V)))
        (realHalfOpenSideLength (a ‘ (1 : V)) (b ‘ (1 : V))) := by
  have ha0 : a ‘ (0 : V) ∈ (reals : V) :=
    range_subset_of_mem_function ha _ (value_mem_range ha (by simp))
  have hb0 : b ‘ (0 : V) ∈ (reals : V) :=
    range_subset_of_mem_function hb _ (value_mem_range hb (by simp))
  have h := realBoxVolume_successor_of_prefix (n := (1 : V))
    (c := realLinePoint (a ‘ (0 : V))) (d := realLinePoint (b ‘ (0 : V)))
    one_mem_ω ha hb (realLinePoint_mem ha0) (by
      intro i hi
      have hi0 : i = (0 : V) := by simpa only [one_def, mem_singleton_iff] using hi
      subst i
      exact realLinePoint_value ha0) (by
      intro i hi
      have hi0 : i = (0 : V) := by simpa only [one_def, mem_singleton_iff] using hi
      subst i
      exact realLinePoint_value hb0)
  rw [realLineBoxVolume ha0 hb0] at h
  exact h

/-- Exact interval and native-box values determine the rectangle product
formula, without requiring an additional product-measure assumption. -/
theorem realPlaneRectangle_mass_eq_product {μ ν a b : V}
    (hInterval : ∀ l ∈ (reals : V), ∀ u ∈ (reals : V),
      μ ‘ (realHalfOpenInterval l u) = realHalfOpenSideLength l u)
    (hBoxMass : ∀ l ∈ realCoordinateSpace (2 : V), ∀ u ∈ realCoordinateSpace (2 : V),
      ν ‘ (realHalfOpenBox (2 : V) l u) = realBoxVolume (2 : V) l u)
    (ha : a ∈ realCoordinateSpace (2 : V)) (hb : b ∈ realCoordinateSpace (2 : V)) :
    ν ‘ (realHalfOpenBox (2 : V) a b) =
      realMul (μ ‘ (realHalfOpenInterval (a ‘ (0 : V)) (b ‘ (0 : V))))
        (μ ‘ (realHalfOpenInterval (a ‘ (1 : V)) (b ‘ (1 : V)))) := by
  rw [hBoxMass a ha b hb, realBoxVolume_two_dimension ha hb,
    hInterval _ (range_subset_of_mem_function ha _ (value_mem_range ha (by simp)))
      _ (range_subset_of_mem_function hb _ (value_mem_range hb (by simp))),
    hInterval _ (range_subset_of_mem_function ha _ (value_mem_range ha (by simp)))
      _ (range_subset_of_mem_function hb _ (value_mem_range hb (by simp)))]

/-- If a rectangle's vertical interval has zero outer length, every
vertical section has zero outer length, including sections outside its base. -/
theorem IsOuterMeasureOn.realPlaneRectangle_positiveSectionCoordinates_of_vertical_mass_zero
    {μ a b : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hZero : μ ‘ (realHalfOpenInterval (a ‘ (1 : V)) (b ‘ (1 : V))) = realZero) :
    realPlanePositiveSectionCoordinates μ (realHalfOpenBox (2 : V) a b) = ∅ := by
  classical
  ext x
  constructor
  · intro hx
    have hNe := (mem_realPlanePositiveSectionCoordinates.mp hx).2
    by_cases hxBase : x ∈ realHalfOpenInterval (a ‘ (0 : V)) (b ‘ (0 : V))
    · rw [realPlaneVerticalSection_realHalfOpenBox_of_mem hxBase, hZero] at hNe
      exact (hNe rfl).elim
    · rw [realPlaneVerticalSection_realHalfOpenBox_of_not_mem hxBase, hμ.2.1] at hNe
      exact (hNe rfl).elim
  · intro hx; exact (not_mem_empty hx).elim

/-- Otherwise the non-null-section coordinates are exactly the base interval. -/
theorem IsOuterMeasureOn.realPlaneRectangle_positiveSectionCoordinates_of_vertical_mass_ne_zero
    {μ a b : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hNe : μ ‘ (realHalfOpenInterval (a ‘ (1 : V)) (b ‘ (1 : V))) ≠ realZero) :
    realPlanePositiveSectionCoordinates μ (realHalfOpenBox (2 : V) a b) =
      realHalfOpenInterval (a ‘ (0 : V)) (b ‘ (0 : V)) := by
  classical
  ext x
  constructor
  · intro hx
    by_contra hxBase
    have hMassNe := (mem_realPlanePositiveSectionCoordinates.mp hx).2
    rw [realPlaneVerticalSection_realHalfOpenBox_of_not_mem hxBase, hμ.2.1] at hMassNe
    exact hMassNe rfl
  · intro hx
    refine mem_realPlanePositiveSectionCoordinates.mpr ⟨(mem_realHalfOpenInterval.mp hx).1, ?_⟩
    rw [realPlaneVerticalSection_realHalfOpenBox_of_mem hx]
    exact hNe

/-- The source rectangle null criterion is derived from the exact product
formula and the section identities, uniformly for all typed endpoints. -/
theorem IsOuterMeasureOn.realPlaneRectangle_null_iff_positiveSectionCoordinates_null
    {μ ν a b : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hInterval : ∀ l ∈ (reals : V), ∀ u ∈ (reals : V),
      μ ‘ (realHalfOpenInterval l u) = realHalfOpenSideLength l u)
    (hBoxMass : ∀ l ∈ realCoordinateSpace (2 : V), ∀ u ∈ realCoordinateSpace (2 : V),
      ν ‘ (realHalfOpenBox (2 : V) l u) = realBoxVolume (2 : V) l u)
    (ha : a ∈ realCoordinateSpace (2 : V)) (hb : b ∈ realCoordinateSpace (2 : V)) :
    ν ‘ (realHalfOpenBox (2 : V) a b) = realZero ↔
      μ ‘ (realPlanePositiveSectionCoordinates μ (realHalfOpenBox (2 : V) a b)) = realZero := by
  classical
  have hBaseReal : μ ‘ (realHalfOpenInterval (a ‘ (0 : V)) (b ‘ (0 : V))) ∈ (reals : V) := by
    rw [hInterval _ (range_subset_of_mem_function ha _ (value_mem_range ha (by simp)))
      _ (range_subset_of_mem_function hb _ (value_mem_range hb (by simp)))]
    exact realHalfOpenSideLength_mem_reals
      (range_subset_of_mem_function ha _ (value_mem_range ha (by simp)))
      (range_subset_of_mem_function hb _ (value_mem_range hb (by simp)))
  have hVerticalReal : μ ‘ (realHalfOpenInterval (a ‘ (1 : V)) (b ‘ (1 : V))) ∈ (reals : V) := by
    rw [hInterval _ (range_subset_of_mem_function ha _ (value_mem_range ha (by simp)))
      _ (range_subset_of_mem_function hb _ (value_mem_range hb (by simp)))]
    exact realHalfOpenSideLength_mem_reals
      (range_subset_of_mem_function ha _ (value_mem_range ha (by simp)))
      (range_subset_of_mem_function hb _ (value_mem_range hb (by simp)))
  rw [realPlaneRectangle_mass_eq_product hInterval hBoxMass ha hb]
  by_cases hZero : μ ‘ (realHalfOpenInterval (a ‘ (1 : V)) (b ‘ (1 : V))) = realZero
  · rw [hμ.realPlaneRectangle_positiveSectionCoordinates_of_vertical_mass_zero hZero,
      hμ.2.1, hZero, realMul_zero_right]
  · rw [hμ.realPlaneRectangle_positiveSectionCoordinates_of_vertical_mass_ne_zero hZero]
    constructor
    · intro hProduct
      have hInv := realInv_mem_reals hVerticalReal hZero
      have hCancel := congrArg
        (fun z ↦ realMul z (realInv (μ ‘ (realHalfOpenInterval (a ‘ (1 : V)) (b ‘ (1 : V)))))) hProduct
      dsimp only at hCancel
      rw [realMul_assoc hBaseReal hVerticalReal hInv,
        realMul_inv_right hVerticalReal hZero, realMul_one_right hBaseReal,
        realMul_zero_left hInv] at hCancel
      exact hCancel
    · intro hBaseZero
      rw [hBaseZero, realMul_zero_left hVerticalReal]

/-- The rectangle criterion holds for every member of the source semiring,
including its explicit empty member. -/
theorem IsOuterMeasureOn.realHalfOpenBoxes_null_iff_positiveSectionCoordinates_null
    {μ ν A : V} (hν : IsOuterMeasureOn ν (realCoordinateSpace (2 : V)))
    (hμ : IsOuterMeasureOn μ (reals : V))
    (hInterval : ∀ l ∈ (reals : V), ∀ u ∈ (reals : V),
      μ ‘ (realHalfOpenInterval l u) = realHalfOpenSideLength l u)
    (hBoxMass : ∀ l ∈ realCoordinateSpace (2 : V), ∀ u ∈ realCoordinateSpace (2 : V),
      ν ‘ (realHalfOpenBox (2 : V) l u) = realBoxVolume (2 : V) l u)
    (hA : A ∈ realHalfOpenBoxes (2 : V)) :
    ν ‘ A = realZero ↔ μ ‘ (realPlanePositiveSectionCoordinates μ A) = realZero := by
  rcases mem_realHalfOpenBoxes.mp hA with rfl | ⟨a, ha, b, hb, rfl⟩
  · have hCoordinates : realPlanePositiveSectionCoordinates μ (∅ : V) = ∅ := by
      ext x
      simp only [mem_realPlanePositiveSectionCoordinates, realPlaneVerticalSection_empty,
        hμ.2.1, ne_self_iff_false, and_false, not_mem_empty]
    rw [hCoordinates, hν.2.1, hμ.2.1]
  · exact hμ.realPlaneRectangle_null_iff_positiveSectionCoordinates_null hInterval hBoxMass ha hb

/-- The area-null/section-null criterion extends from source rectangles to
every countable union of source rectangles. Neither disjointness nor an
additional internal choice assumption is needed. -/
theorem IsOuterMeasureOn.realHalfOpenBoxes_countable_union_null_iff_positiveSectionCoordinates_null
    {μ ν H : V} (hν : IsOuterMeasureOn ν (realCoordinateSpace (2 : V)))
    (hμ : IsOuterMeasureOn μ (reals : V))
    (hInterval : ∀ l ∈ (reals : V), ∀ u ∈ (reals : V),
      μ ‘ (realHalfOpenInterval l u) = realHalfOpenSideLength l u)
    (hBoxMass : ∀ l ∈ realCoordinateSpace (2 : V), ∀ u ∈ realCoordinateSpace (2 : V),
      ν ‘ (realHalfOpenBox (2 : V) l u) = realBoxVolume (2 : V) l u)
    (hHB : H ⊆ realHalfOpenBoxes (2 : V)) (hCount : H ≤# (ω : V)) :
    ν ‘ (⋃ˢ H) = realZero ↔
      μ ‘ (realPlanePositiveSectionCoordinates μ (⋃ˢ H)) = realZero := by
  have hFamilySpace : H ⊆ ℘ (realCoordinateSpace (2 : V)) := by
    intro A hA
    exact mem_power_iff.mpr
      ((realHalfOpenBoxes_isSemiring (by simp : (2 : V) ∈ (ω : V))).1 A (hHB A hA))
  have hUnionSpace : ⋃ˢ H ⊆ realCoordinateSpace (2 : V) := by
    intro p hp
    obtain ⟨A, hA, hpA⟩ := mem_sUnion_iff.mp hp
    exact mem_power_iff.mp (hFamilySpace A hA) p hpA
  constructor
  · intro hNull
    apply realPlane_countable_union_null_sections hμ hμ hCount
    intro A hA
    apply (hν.realHalfOpenBoxes_null_iff_positiveSectionCoordinates_null
      hμ hInterval hBoxMass (hHB A hA)).mp
    exact hν.value_zero_of_subset_null hUnionSpace (subset_sUnion_of_mem hA) hNull
  · intro hNull
    apply hν.null_countable_sUnion hFamilySpace hCount
    intro A hA
    apply (hν.realHalfOpenBoxes_null_iff_positiveSectionCoordinates_null
      hμ hInterval hBoxMass (hHB A hA)).mpr
    exact hμ.value_zero_of_subset_null
      (show realPlanePositiveSectionCoordinates μ (⋃ˢ H) ⊆ (reals : V) from sep_subset)
      (realPlanePositiveSectionCoordinates_mono hμ (subset_sUnion_of_mem hA)) hNull

end LO.FirstOrder.SetTheory
