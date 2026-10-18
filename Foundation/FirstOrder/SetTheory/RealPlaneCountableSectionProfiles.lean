module

public import Foundation.FirstOrder.SetTheory.RealPlaneFiniteSectionProfiles
public import Foundation.FirstOrder.SetTheory.RealPlaneCountableCoverSections

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A countable box union whose bases lie in C has all positive section
levels inside C. This support statement requires neither disjointness nor
measurability of the level set. -/
theorem IsOuterMeasureOn.realPlane_boxSequence_section_level_subset_base_interval
    {μ f a b C r : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hf : f ∈ realHalfOpenBoxes (2 : V) ^ (ω : V))
    (hEndpoints : ∀ i ∈ (ω : V), f ‘ i = realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i))
    (hBases : ∀ i ∈ (ω : V),
      realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)) ⊆ C)
    (hr : realLT realZero r) :
    realPlaneSectionLevelCoordinates μ (⋃ˢ range f) r ⊆ C := by
  classical
  intro x hx
  obtain ⟨_, hLevel⟩ := mem_realPlaneSectionLevelCoordinates.mp hx
  by_contra hxNot
  have hEmpty : realPlaneVerticalSection (⋃ˢ range f) x = ∅ := by
    ext y
    constructor
    · intro hy
      obtain ⟨_, hPoint⟩ := mem_realPlaneVerticalSection.mp hy
      obtain ⟨A, hA, hPointA⟩ := mem_sUnion_iff.mp hPoint
      obtain ⟨i, hiA⟩ := mem_range_iff.mp hA
      have hi := (mem_of_mem_functions hf hiA).1
      have hPointF : realPlanePoint x y ∈ f ‘ i :=
        (value_eq_of_kpair_mem hf hiA).symm ▸ hPointA
      rw [hEndpoints i hi] at hPointF
      exact False.elim (hxNot (hBases i hi x (mem_realPlanePoint_realHalfOpenBox.mp hPointF).1))
    · intro hy
      exact False.elim (not_mem_empty hy)
  rw [hEmpty, hμ.2.1] at hLevel
  exact realLT_not_reverse_realLE hr (hLevel.to_realLE realZero_mem_reals)

/-- The full-union level mass is finite whenever the box bases are bounded
by a calibrated finite scalar interval. No level measurability is assumed. -/
theorem IsOuterMeasureOn.realPlane_boxSequence_section_level_value_real_of_bounded_base
    {μ f a b C r : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hMass : ∀ l ∈ (reals : V), ∀ u ∈ (reals : V),
      μ ‘ (realHalfOpenInterval l u) = realHalfOpenSideLength l u)
    (hf : f ∈ realHalfOpenBoxes (2 : V) ^ (ω : V))
    (hEndpoints : ∀ i ∈ (ω : V), f ‘ i = realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i))
    (hC : C ∈ (realHalfOpenIntervals : V))
    (hBases : ∀ i ∈ (ω : V),
      realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)) ⊆ C)
    (hr : realLT realZero r) :
    μ ‘ (realPlaneSectionLevelCoordinates μ (⋃ˢ range f) r) ∈ (reals : V) :=
  hμ.value_real_of_subset_finite (realHalfOpenIntervals_isSemiring.1 C hC)
    (hμ.realPlane_boxSequence_section_level_subset_base_interval hf hEndpoints hBases hr)
    (realHalfOpenInterval_mass_mem_reals hMass hC)

/-- The checked finite disjoint rectangle area-profile estimate lifts to
a countable indexed-disjoint box union bounded by scalar intervals C and J.
Endpoint families are supplied internal functions, not selected witnesses.
The same threshold works at every prefix because stage levels are contained
in the full-union level. Continuity from below is used only for plane mass;
no integration formula, level measurability, or choice premise is assumed.
Every mass on the right is finite by the prescribed interval support. -/
theorem IsOuterMeasureOn.realPlane_boxSequence_mass_le_section_profile
    {ν μ f a b C J r : V} (hν : IsOuterMeasureOn ν (realCoordinateSpace (2 : V)))
    (hμ : IsOuterMeasureOn μ (reals : V))
    (hBoxes : ∀ A ∈ realHalfOpenBoxes (2 : V),
      IsOuterMeasureMeasurable ν (realCoordinateSpace (2 : V)) A)
    (hVolume : ∀ l ∈ realCoordinateSpace (2 : V), ∀ u ∈ realCoordinateSpace (2 : V),
      ν ‘ (realHalfOpenBox (2 : V) l u) = realBoxVolume (2 : V) l u)
    (hIntervals : ∀ I ∈ (realHalfOpenIntervals : V), IsOuterMeasureMeasurable μ reals I)
    (hMass : ∀ l ∈ (reals : V), ∀ u ∈ (reals : V),
      μ ‘ (realHalfOpenInterval l u) = realHalfOpenSideLength l u)
    (hf : f ∈ realHalfOpenBoxes (2 : V) ^ (ω : V))
    (ha : a ∈ realCoordinateSpace (2 : V) ^ (ω : V))
    (hb : b ∈ realCoordinateSpace (2 : V) ^ (ω : V))
    (hEndpoints : ∀ i ∈ (ω : V), f ‘ i = realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i))
    (hC : C ∈ (realHalfOpenIntervals : V)) (hJ : J ∈ (realHalfOpenIntervals : V))
    (hBases : ∀ i ∈ (ω : V),
      realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)) ⊆ C)
    (hVerticals : ∀ i ∈ (ω : V),
      realHalfOpenInterval ((a ‘ i) ‘ (1 : V)) ((b ‘ i) ‘ (1 : V)) ⊆ J)
    (hDisjoint : ∀ i ∈ (ω : V), ∀ j ∈ (ω : V), i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅)
    (hr : realLT realZero r) :
    extendedNonnegativeRealLE (ν ‘ (⋃ˢ range f))
      (realAdd (realMul r (μ ‘ C)) (realMul (μ ‘ J)
        (μ ‘ (realPlaneSectionLevelCoordinates μ (⋃ˢ range f) r)))) := by
  have hCR := realHalfOpenInterval_mass_mem_reals hMass hC
  have hJR := realHalfOpenInterval_mass_mem_reals hMass hJ
  have hLevelReal := hμ.realPlane_boxSequence_section_level_value_real_of_bounded_base
    hMass hf hEndpoints hC hBases hr
  have hC0 := (zero_extendedNonnegativeRealLE
    (hμ.value_mem (realHalfOpenIntervals_isSemiring.1 C hC))).to_realLE hCR
  have hJ0 := (zero_extendedNonnegativeRealLE
    (hμ.value_mem (realHalfOpenIntervals_isSemiring.1 J hJ))).to_realLE hJR
  have hLevel0 := (zero_extendedNonnegativeRealLE (hμ.value_mem
    (show realPlaneSectionLevelCoordinates μ (⋃ˢ range f) r ⊆ (reals : V) from sep_subset))).to_realLE hLevelReal
  have hRight0 := realZero_le_realAdd
    (realZero_le_realMul_of_nonneg (realLE_of_realLT hr) hC0)
    (realZero_le_realMul_of_nonneg hJ0 hLevel0)
  have hCostDef : ℒₛₑₜ-function₁[V] (fun i ↦ realBoxVolume (2 : V) (a ‘ i) (b ‘ i)) :=
    Language.DefinableFunction₃.comp (F := realBoxVolume) (.const (2 : V))
      (Language.DefinableFunction₂.comp (F := value) (.const a) (.projection 0))
      (Language.DefinableFunction₂.comp (F := value) (.const b) (.projection 0))
  obtain ⟨c, hc, hCostGraph⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) reals (fun i ↦ realBoxVolume (2 : V) (a ‘ i) (b ‘ i)) hCostDef
    (fun i hi ↦ realBoxVolume_mem_reals (by simp)
      (range_subset_of_mem_function ha _ (value_mem_range ha hi))
      (range_subset_of_mem_function hb _ (value_mem_range hb hi)))
  have hCosts i hi : c ‘ i = realBoxVolume (2 : V) (a ‘ i) (b ‘ i) :=
    value_eq_of_kpair_mem hc ((hCostGraph i hi _).mpr rfl)
  obtain ⟨p, hp⟩ := exists_realPartialSumSequence hc
  obtain ⟨a₀, _, b₀, _, g, hg, hOriginalEndpoints, hValue, hIncreasing, hUnion⟩ :=
    exists_realPlane_boxSequence_prefixes hf
  have hSourceMeas : ∀ i ∈ (ω : V),
      IsOuterMeasureMeasurable ν (realCoordinateSpace (2 : V)) (f ‘ i) :=
    fun i hi ↦ hBoxes _ (range_subset_of_mem_function hf _ (value_mem_range hf hi))
  have hPartial : ∀ n ∈ (ω : V),
      g ‘ n = subsetSequencePartialUnion (realCoordinateSpace (2 : V)) f n := by
    intro n hn
    rw [hValue n hn]
    ext z
    constructor
    · intro hz
      obtain ⟨i, hi, hzBox⟩ := mem_realPlaneFiniteRectangleUnion.mp hz
      have hiω := IsOrdinal.ω.transitive _ hn _ hi
      exact mem_subsetSequencePartialUnion.mpr
        ⟨realHalfOpenBox_subset_space _ _ _ z hzBox, i, hi, (hOriginalEndpoints i hiω).symm ▸ hzBox⟩
    · intro hz
      obtain ⟨_, i, hi, hzF⟩ := mem_subsetSequencePartialUnion.mp hz
      exact mem_realPlaneFiniteRectangleUnion.mpr
        ⟨i, hi, hOriginalEndpoints i (IsOrdinal.ω.transitive _ hn _ hi) ▸ hzF⟩
  have hGivenValue : ∀ n ∈ (ω : V), g ‘ n = realPlaneFiniteRectangleUnion a b n := by
    intro n hn
    rw [hPartial n hn]
    ext z
    constructor
    · intro hz
      obtain ⟨_, i, hi, hzF⟩ := mem_subsetSequencePartialUnion.mp hz
      exact mem_realPlaneFiniteRectangleUnion.mpr
        ⟨i, hi, hEndpoints i (IsOrdinal.ω.transitive _ hn _ hi) ▸ hzF⟩
    · intro hz
      obtain ⟨i, hi, hzBox⟩ := mem_realPlaneFiniteRectangleUnion.mp hz
      exact mem_subsetSequencePartialUnion.mpr
        ⟨realHalfOpenBox_subset_space _ _ _ z hzBox, i, hi,
          (hEndpoints i (IsOrdinal.ω.transitive _ hn _ hi)).symm ▸ hzBox⟩
  have hPrefixMeas : ∀ n ∈ (ω : V), IsOuterMeasureMeasurable ν (realCoordinateSpace (2 : V)) (g ‘ n) := by
    intro n hn
    rw [hPartial n hn]
    exact hν.partialUnion_measurable hSourceMeas n hn
  have hUnionBound := hν.increasingUnion_le_of_upper_bound hg hPrefixMeas hIncreasing
    (mem_extendedNonnegativeReals.mpr (Or.inr hRight0)) (by
      intro n hn
      have han := realPlane_endpointSequence_restrict_mem ha hn
      have hbn := realPlane_endpointSequence_restrict_mem hb hn
      have hFiniteCosts : ∀ i ∈ n,
          c ‘ i = realBoxVolume (2 : V) ((a ↾ n) ‘ i) ((b ↾ n) ‘ i) := by
        intro i hi
        rw [restrict_value_eq_on_domain ha han hi, restrict_value_eq_on_domain hb hbn hi]
        exact hCosts i (IsOrdinal.ω.transitive _ hn _ hi)
      have hFiniteBases : ∀ i ∈ n,
          realHalfOpenInterval (((a ↾ n) ‘ i) ‘ (0 : V)) (((b ↾ n) ‘ i) ‘ (0 : V)) ⊆ C := by
        intro i hi
        rw [restrict_value_eq_on_domain ha han hi, restrict_value_eq_on_domain hb hbn hi]
        exact hBases i (IsOrdinal.ω.transitive _ hn _ hi)
      have hFiniteVerticals : ∀ i ∈ n,
          realHalfOpenInterval (((a ↾ n) ‘ i) ‘ (1 : V)) (((b ↾ n) ‘ i) ‘ (1 : V)) ⊆ J := by
        intro i hi
        rw [restrict_value_eq_on_domain ha han hi, restrict_value_eq_on_domain hb hbn hi]
        exact hVerticals i (IsOrdinal.ω.transitive _ hn _ hi)
      have hFiniteDisjoint : ∀ i ∈ n, ∀ j ∈ n, i ≠ j →
          realHalfOpenBox (2 : V) ((a ↾ n) ‘ i) ((b ↾ n) ‘ i) ∩
            realHalfOpenBox (2 : V) ((a ↾ n) ‘ j) ((b ↾ n) ‘ j) = ∅ := by
        intro i hi j hj hij
        have hiω := IsOrdinal.ω.transitive _ hn _ hi
        have hjω := IsOrdinal.ω.transitive _ hn _ hj
        rw [restrict_value_eq_on_domain ha han hi, restrict_value_eq_on_domain hb hbn hi,
          restrict_value_eq_on_domain ha han hj, restrict_value_eq_on_domain hb hbn hj,
          ← hEndpoints i hiω, ← hEndpoints j hjω]
        exact hDisjoint i hiω j hjω hij
      have hStage := hν.realPlane_finiteRectangle_mass_le_section_profile hμ hBoxes hVolume
        hIntervals hMass hn han hbn hC hJ hFiniteBases hFiniteVerticals hFiniteDisjoint hp hFiniteCosts hr
      rw [realPlaneFiniteRectangleUnion_restrict_eq ha hb hn, ← hGivenValue n hn] at hStage
      have hStageSub : g ‘ n ⊆ ⋃ˢ range f := by
        rw [← hUnion]
        exact fun z hz ↦ mem_sUnion_iff.mpr ⟨g ‘ n, value_mem_range hg hn, hz⟩
      have hStageLevelSub := realPlaneSectionLevelCoordinates_mono hμ hStageSub (r := r)
      have hStageLevelReal := hμ.value_real_of_subset_finite
        (show realPlaneSectionLevelCoordinates μ (⋃ˢ range f) r ⊆ (reals : V) from sep_subset)
        hStageLevelSub hLevelReal
      have hLevelBound : realLE (μ ‘ (realPlaneSectionLevelCoordinates μ (g ‘ n) r))
          (μ ‘ (realPlaneSectionLevelCoordinates μ (⋃ˢ range f) r)) :=
        (hμ.2.2.1 _ (show realPlaneSectionLevelCoordinates μ (g ‘ n) r ⊆
          (reals : V) from sep_subset) _ sep_subset hStageLevelSub).to_realLE hLevelReal
      have hScaled := realLE_mul_right_of_nonneg hLevelBound hJ0
      rw [realMul_comm hStageLevelReal hJR, realMul_comm hLevelReal hJR] at hScaled
      have hTotal := realLE_trans hStage
        (realLE_add_left (realMul_mem_reals hr.2.1 hCR) hScaled)
      exact hTotal.to_extendedNonnegativeRealLE
        ((zero_extendedNonnegativeRealLE (hν.value_mem (hPrefixMeas n hn).1)).to_realLE hTotal.1))
  simpa only [hUnion] using hUnionBound

end LO.FirstOrder.SetTheory
