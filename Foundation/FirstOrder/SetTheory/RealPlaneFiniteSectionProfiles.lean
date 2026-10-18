module

public import Foundation.FirstOrder.SetTheory.RealPlaneBoundedBaseGrid
public import Foundation.FirstOrder.SetTheory.RealPlaneDisjointCoverColumns
public import Foundation.FirstOrder.SetTheory.ExtendedFiniteProfileBounds
public import Foundation.FirstOrder.SetTheory.RealPlaneFiniteRectangleMass
public import Foundation.FirstOrder.SetTheory.ExtendedNonnegativeOrder

@[expose] public section
namespace LO.FirstOrder.SetTheory
open Classical
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem coefficient_definable (P N : V) :
    ℒₛₑₜ-function₁[V] (fun i ↦ (P ‘ i) ‘ N) :=
  Language.DefinableFunction₂.comp (F := value)
    (Language.DefinableFunction₂.comp (F := value) (.const P) (.projection 0)) (.const N)

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem incidence_definable (R j : V) :
    ℒₛₑₜ-predicate[V] (fun i ↦ ⟨i, j⟩ₖ ∈ R) :=
  Language.DefinableRel.comp (P := Membership.mem) (.const R)
    (Language.DefinableFunction₂.comp (F := kpair) (.projection 0) (.const j))

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem threshold_definable (α r : V) :
    ℒₛₑₜ-predicate[V] (fun i ↦ realLE r (α ‘ i)) :=
  Language.DefinableRel.comp (P := realLE) (.const r)
    (Language.DefinableFunction₂.comp (F := value) (.const α) (.projection 0))

/-- The total volume of finitely many disjoint rectangles bounded by scalar
intervals C and J is at most r times the width plus the height times the mass
of coordinates whose actual section length reaches r. Empty rectangles and
empty grid cells are allowed. The estimate follows from exact grid accounting
and disjoint column additivity, not from a supplied integration identity. -/
theorem IsOuterMeasureOn.realPlane_finiteRectangle_volume_le_section_profile
    {μ a b N c p C J r : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hIntervals : ∀ I ∈ (realHalfOpenIntervals : V), IsOuterMeasureMeasurable μ reals I)
    (hMass : ∀ l ∈ (reals : V), ∀ u ∈ (reals : V),
      μ ‘ (realHalfOpenInterval l u) = realHalfOpenSideLength l u)
    (hN : N ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace (2 : V) ^ N)
    (hb : b ∈ realCoordinateSpace (2 : V) ^ N)
    (hC : C ∈ (realHalfOpenIntervals : V)) (hJ : J ∈ (realHalfOpenIntervals : V))
    (hBases : ∀ j ∈ N, realHalfOpenInterval ((a ‘ j) ‘ (0 : V)) ((b ‘ j) ‘ (0 : V)) ⊆ C)
    (hVerticals : ∀ j ∈ N, realHalfOpenInterval ((a ‘ j) ‘ (1 : V)) ((b ‘ j) ‘ (1 : V)) ⊆ J)
    (hSourceDisjoint : ∀ i ∈ N, ∀ j ∈ N, i ≠ j →
      realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i) ∩ realHalfOpenBox (2 : V) (a ‘ j) (b ‘ j) = ∅)
    (hp : IsRealPartialSumSequence c p)
    (hCosts : ∀ j ∈ N, c ‘ j = realBoxVolume (2 : V) (a ‘ j) (b ‘ j))
    (hr : realLT realZero r) :
    realLE (p ‘ N) (realAdd (realMul r (μ ‘ C))
      (realMul (μ ‘ J) (μ ‘ (realPlaneSectionLevelCoordinates μ
        (realPlaneFiniteRectangleUnion a b N) r)))) := by
  obtain ⟨K, hK, f, hf, hCells, hCellSub, hDisjoint, hBaseSupports, hConstant, _⟩ :=
    exists_realPlaneFiniteRectangle_indexed_base_grid_in hN ha hb hC hBases
  obtain ⟨g, _, w, _, hBaseVal, hWeightVal, hWeightNonneg⟩ :=
    exists_realPlane_rectangle_base_height_data hμ hMass ha hb
  obtain ⟨T, _, P, _, hHeightRows⟩ :=
    hμ.exists_realPlaneFiniteRectangle_height_rows hMass hN ha hb (IsFinite.of_mem_ω hK) f
  obtain ⟨α, hα, hGraph⟩ := graph_exists_mem_function_of_definableFunction K reals
    (fun i ↦ (P ‘ i) ‘ N) (coefficient_definable P N) (fun i hi ↦
      range_subset_of_mem_function (hHeightRows i hi).1.2.1 _
        (value_mem_range (hHeightRows i hi).1.2.1 hN))
  have hTotals : ∀ i ∈ K, α ‘ i = (P ‘ i) ‘ N :=
    fun i hi ↦ value_eq_of_kpair_mem hα ((hGraph i hi _).mpr rfl)
  let R : V := realPlaneFiniteRectangleIncidence a b N K f
  have hEntries : ∀ i ∈ K, ∀ j ∈ N,
      (T ‘ i) ‘ j = if ⟨i, j⟩ₖ ∈ R then w ‘ j else realZero := by
    intro i hi j hj
    rw [(hHeightRows i hi).2.1 j (IsOrdinal.ω.transitive _ hN _ hj)]
    by_cases hIn : f ‘ i ⊆ realHalfOpenInterval ((a ‘ j) ‘ (0 : V)) ((b ‘ j) ‘ (0 : V))
    · have hR : ⟨i, j⟩ₖ ∈ R := mem_realPlaneFiniteRectangleIncidence.mpr ⟨hi, hj, hIn⟩
      rw [if_pos ⟨hj, hIn⟩, if_pos hR, hWeightVal j hj]
    · have hR : ⟨i, j⟩ₖ ∉ R := fun hh ↦ hIn (mem_realPlaneFiniteRectangleIncidence.mp hh).2.2
      rw [if_neg (fun hh ↦ hIn hh.2), if_neg hR]
  have hSupports : ∀ j ∈ N, g ‘ j =
      ⋃ˢ (f “ (sep K (fun i ↦ ⟨i, j⟩ₖ ∈ R) (incidence_definable R j))) := by
    intro j hj
    rw [hBaseVal j hj, hBaseSupports j hj]
    congr 2
    ext i
    simp only [mem_sep_iff]
    exact ⟨fun hi ↦ ⟨hi.1, mem_realPlaneFiniteRectangleIncidence.mpr ⟨hi.1, hj, hi.2⟩⟩,
      fun hi ↦ ⟨hi.1, (mem_realPlaneFiniteRectangleIncidence.mp hi.2).2.2⟩⟩
  have hWeightedCosts : ∀ j ∈ N, c ‘ j = realMul (w ‘ j) (μ ‘ (g ‘ j)) := by
    intro j hj
    rw [hCosts j hj, hWeightVal j hj, hBaseVal j hj]
    exact realPlaneRectangle_volume_eq_height_mul_base_mass hMass
      (range_subset_of_mem_function ha _ (value_mem_range ha hj))
      (range_subset_of_mem_function hb _ (value_mem_range hb hj))
  have hCellMeas : ∀ i ∈ K, IsOuterMeasureMeasurable μ reals (f ‘ i) :=
    fun i hi ↦ hIntervals _ (hCells i hi)
  have hCellReal : ∀ i ∈ K, μ ‘ (f ‘ i) ∈ (reals : V) :=
    fun i hi ↦ realHalfOpenInterval_mass_mem_reals hMass (hCells i hi)
  obtain ⟨d, q, hq, hCellCosts, hTotal⟩ := hμ.exists_finite_grid_cost_accounting
    hf hp hK hN hCellMeas hDisjoint hCellReal hWeightNonneg
    (fun i hi ↦ (hHeightRows i hi).1) hEntries hTotals hSupports hWeightedCosts
  have hCoeffNonneg : ∀ i ∈ K, realLE realZero (α ‘ i) := by
    intro i hi
    rw [hTotals i hi]
    apply (hHeightRows i hi).1.prefix_nonnegative_sum hN
    intro j hj
    rw [hEntries i hi j hj]
    split
    · exact hWeightNonneg j hj
    · exact realLE_refl realZero_mem_reals
  have hColumnExact : ∀ i ∈ K, IsNonempty (f ‘ i) →
      μ ‘ (realPlaneFiniteRectangleColumn a b N (f ‘ i)) = α ‘ i := by
    intro i hi hNe
    rw [hTotals i hi]
    exact hμ.realPlaneFiniteRectangle_column_eq_height_partialSum hIntervals hN ha hb
      hSourceDisjoint hNe (hHeightRows i hi).1 (hHeightRows i hi).2.1
  have hCap : ∀ i ∈ K, IsNonempty (f ‘ i) → realLE (α ‘ i) (μ ‘ J) := by
    intro i hi hNe
    rw [hTotals i hi]
    exact hμ.realPlaneFiniteRectangle_height_total_le_interval_mass hMass hJ
      ((hColumnExact i hi hNe).trans (hTotals i hi)) (by
        intro y hy
        obtain ⟨j, hj, _, hy⟩ := mem_realPlaneFiniteRectangleColumn.mp hy
        exact hVerticals j hj y hy)
  have hCR := realHalfOpenInterval_mass_mem_reals hMass hC
  have hJR := realHalfOpenInterval_mass_mem_reals hMass hJ
  have hJ0 := (zero_extendedNonnegativeRealLE (hμ.value_mem
    (realHalfOpenIntervals_isSemiring.1 J hJ))).to_realLE hJR
  have hProfile := hμ.finite_weighted_profile_upperBound hf hq hK hCellMeas hDisjoint hCellReal
    hCoeffNonneg hCellCosts hr hJ0 hCap
  rw [hTotal] at hProfile
  let S : V := ⋃ˢ (f “ (sep K (fun i ↦ realLE r (α ‘ i)) (threshold_definable α r)))
  have hAllSub : ⋃ˢ (f “ K) ⊆ C := by
    intro x hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
    obtain ⟨i, hi, hiD⟩ := mem_image_iff.mp hD
    exact hCellSub i hi x ((value_eq_of_kpair_mem hf hiD).symm ▸ hxD)
  have hSelectedSub : S ⊆ realPlaneSectionLevelCoordinates μ (realPlaneFiniteRectangleUnion a b N) r := by
    intro x hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
    obtain ⟨i, hi, hiD⟩ := mem_image_iff.mp hD
    obtain ⟨hiK, hThreshold⟩ := mem_sep_iff.mp hi
    have hxCell : x ∈ f ‘ i := (value_eq_of_kpair_mem hf hiD).symm ▸ hxD
    apply mem_realPlaneSectionLevelCoordinates.mpr
    refine ⟨(hCellMeas i hiK).1 x hxCell, ?_⟩
    rw [hConstant i hiK x hxCell, hColumnExact i hiK ⟨x, hxCell⟩]
    exact realLE.to_extendedNonnegativeRealLE hThreshold (realLE_of_realLT hr)
  have hCX := realHalfOpenIntervals_isSemiring.1 C hC
  have hAllReal := hμ.value_real_of_subset_finite hCX hAllSub hCR
  have hLevelReal := hμ.realPlane_finiteRectangle_section_level_value_real hMass hN ha hb hr
  have hSX : S ⊆ (reals : V) := fun x hx ↦ sep_subset x (hSelectedSub x hx)
  have hSReal := hμ.value_real_of_subset_finite
    (show realPlaneSectionLevelCoordinates μ (realPlaneFiniteRectangleUnion a b N) r ⊆ (reals : V) from sep_subset)
    hSelectedSub hLevelReal
  have hAllBound := (hμ.2.2.1 _ (subset_trans hAllSub hCX) C hCX hAllSub).to_realLE hCR
  have hSelectedBound : realLE (μ ‘ S)
      (μ ‘ (realPlaneSectionLevelCoordinates μ (realPlaneFiniteRectangleUnion a b N) r)) :=
    (hμ.2.2.1 S hSX _ sep_subset hSelectedSub).to_realLE hLevelReal
  have hAllScaled := realLE_mul_right_of_nonneg hAllBound (realLE_of_realLT hr)
  rw [realMul_comm hAllReal hr.2.1, realMul_comm hCR hr.2.1] at hAllScaled
  have hSelectedScaled := realLE_mul_right_of_nonneg hSelectedBound hJ0
  rw [realMul_comm hSReal hJR, realMul_comm hLevelReal hJR] at hSelectedScaled
  exact realLE_trans hProfile (realLE_trans
    (realLE_add_right hAllScaled (realMul_mem_reals hJR hSReal))
    (realLE_add_left (realMul_mem_reals hr.2.1 hCR) hSelectedScaled))

/-- Area version of the bounded disjoint rectangle profile estimate,
for a plane outer measure that measures source boxes by their volumes. -/
theorem IsOuterMeasureOn.realPlane_finiteRectangle_mass_le_section_profile
    {ν μ a b N c p C J r : V} (hν : IsOuterMeasureOn ν (realCoordinateSpace (2 : V)))
    (hμ : IsOuterMeasureOn μ (reals : V))
    (hBoxes : ∀ A ∈ realHalfOpenBoxes (2 : V), IsOuterMeasureMeasurable ν (realCoordinateSpace (2 : V)) A)
    (hVolume : ∀ l ∈ realCoordinateSpace (2 : V), ∀ u ∈ realCoordinateSpace (2 : V),
      ν ‘ (realHalfOpenBox (2 : V) l u) = realBoxVolume (2 : V) l u)
    (hIntervals : ∀ I ∈ (realHalfOpenIntervals : V), IsOuterMeasureMeasurable μ reals I)
    (hMass : ∀ l ∈ (reals : V), ∀ u ∈ (reals : V),
      μ ‘ (realHalfOpenInterval l u) = realHalfOpenSideLength l u)
    (hN : N ∈ (ω : V)) (ha : a ∈ realCoordinateSpace (2 : V) ^ N)
    (hb : b ∈ realCoordinateSpace (2 : V) ^ N)
    (hC : C ∈ (realHalfOpenIntervals : V)) (hJ : J ∈ (realHalfOpenIntervals : V))
    (hBases : ∀ j ∈ N, realHalfOpenInterval ((a ‘ j) ‘ (0 : V)) ((b ‘ j) ‘ (0 : V)) ⊆ C)
    (hVerticals : ∀ j ∈ N, realHalfOpenInterval ((a ‘ j) ‘ (1 : V)) ((b ‘ j) ‘ (1 : V)) ⊆ J)
    (hDisjoint : ∀ i ∈ N, ∀ j ∈ N, i ≠ j →
      realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i) ∩ realHalfOpenBox (2 : V) (a ‘ j) (b ‘ j) = ∅)
    (hp : IsRealPartialSumSequence c p)
    (hCosts : ∀ j ∈ N, c ‘ j = realBoxVolume (2 : V) (a ‘ j) (b ‘ j))
    (hr : realLT realZero r) :
    realLE (ν ‘ (realPlaneFiniteRectangleUnion a b N))
      (realAdd (realMul r (μ ‘ C)) (realMul (μ ‘ J)
        (μ ‘ (realPlaneSectionLevelCoordinates μ (realPlaneFiniteRectangleUnion a b N) r)))) := by
  rw [hν.realPlane_finiteRectangle_union_value_eq_volume_partialSum hBoxes hVolume hN ha hb hDisjoint hp hCosts]
  exact hμ.realPlane_finiteRectangle_volume_le_section_profile
    hIntervals hMass hN ha hb hC hJ hBases hVerticals hDisjoint hp hCosts hr

end LO.FirstOrder.SetTheory
