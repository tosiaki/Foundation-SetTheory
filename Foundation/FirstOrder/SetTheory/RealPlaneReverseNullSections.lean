module

public import Foundation.FirstOrder.SetTheory.RealPlaneCountableSectionProfiles
public import Foundation.FirstOrder.SetTheory.RealPlaneBoundedBoxSequences
public import Foundation.FirstOrder.SetTheory.RealPlaneOuterMassSectionBounds
public import Foundation.FirstOrder.SetTheory.RealPlaneSectionLevelComparison
public import Foundation.FirstOrder.SetTheory.ExtendedTwoParameterNullBounds
public import Foundation.FirstOrder.SetTheory.CountableEmptyPaddedEnumeration
public import Foundation.FirstOrder.SetTheory.RealBoxSigmaFinite

@[expose] public section
namespace LO.FirstOrder.SetTheory
open Classical
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A bounded set with arbitrarily cheap disjoint box-cover excess is
outer-null when its nonzero-section coordinates are outer-null. The cover
approximation is explicit: this does not assert the reverse implication for
arbitrary nonmeasurable sets. No choice or integration identity is used in
this structural argument. -/
theorem IsOuterMeasureOn.realPlane_value_zero_of_bounded_disjoint_approximation
    {ν μ v A l u : V} (hν : IsOuterMeasureOn ν (realCoordinateSpace (2 : V)))
    (hμ : IsOuterMeasureOn μ (reals : V))
    (hBoxes : ∀ B ∈ realHalfOpenBoxes (2 : V),
      IsOuterMeasureMeasurable ν (realCoordinateSpace (2 : V)) B)
    (hBoxMass : ∀ a ∈ realCoordinateSpace (2 : V), ∀ b ∈ realCoordinateSpace (2 : V),
      ν ‘ (realHalfOpenBox (2 : V) a b) = realBoxVolume (2 : V) a b)
    (hIntervals : ∀ I ∈ (realHalfOpenIntervals : V), IsOuterMeasureMeasurable μ reals I)
    (hMass : ∀ a ∈ (reals : V), ∀ b ∈ (reals : V),
      μ ‘ (realHalfOpenInterval a b) = realHalfOpenSideLength a b)
    (hv : v ∈ (reals : V) ^ realHalfOpenBoxes (2 : V))
    (hVolume : ∀ a ∈ realCoordinateSpace (2 : V), ∀ b ∈ realCoordinateSpace (2 : V),
      v ‘ (realHalfOpenBox (2 : V) a b) = realBoxVolume (2 : V) a b)
    (hVal : ∀ B ⊆ realCoordinateSpace (2 : V),
      ν ‘ B = coverOuterMeasureValue v (realHalfOpenBoxes (2 : V)) B)
    (hl : l ∈ realCoordinateSpace (2 : V)) (hu : u ∈ realCoordinateSpace (2 : V))
    (hA : A ⊆ realHalfOpenBox (2 : V) l u)
    (hApprox : ∀ δ, realLT realZero δ →
      ∃ D, D ⊆ realHalfOpenBoxes (2 : V) ∧ D ≤# (ω : V) ∧ A ⊆ ⋃ˢ D ∧
        (∀ E ∈ D, ∀ F ∈ D, E ≠ F → E ∩ F = ∅) ∧
        extendedNonnegativeRealLE (ν ‘ (⋃ˢ D \ A)) δ)
    (hNull : μ ‘ (realPlanePositiveSectionCoordinates μ A) = realZero) :
    ν ‘ A = realZero := by
  let C := realHalfOpenInterval (l ‘ (0 : V)) (u ‘ (0 : V))
  let J := realHalfOpenInterval (l ‘ (1 : V)) (u ‘ (1 : V))
  have hC : C ∈ (realHalfOpenIntervals : V) := mem_realHalfOpenIntervals.mpr
    ⟨_, range_subset_of_mem_function hl _ (value_mem_range hl (by simp)),
      _, range_subset_of_mem_function hu _ (value_mem_range hu (by simp)), rfl⟩
  have hJ : J ∈ (realHalfOpenIntervals : V) := mem_realHalfOpenIntervals.mpr
    ⟨_, range_subset_of_mem_function hl _ (value_mem_range hl (by simp)),
      _, range_subset_of_mem_function hu _ (value_mem_range hu (by simp)), rfl⟩
  have hCR := realHalfOpenInterval_mass_mem_reals hMass hC
  have hJR := realHalfOpenInterval_mass_mem_reals hMass hJ
  have hC0 := (zero_extendedNonnegativeRealLE (hμ.value_mem
    (realHalfOpenIntervals_isSemiring.1 C hC))).to_realLE hCR
  have hJ0 := (zero_extendedNonnegativeRealLE (hμ.value_mem
    (realHalfOpenIntervals_isSemiring.1 J hJ))).to_realLE hJR
  have hAX : A ⊆ realCoordinateSpace (2 : V) :=
    subset_trans hA (realHalfOpenBox_subset_space _ _ _)
  apply extendedNonnegativeReal_eq_zero_of_two_parameter_bound (hν.value_mem hAX) hC0 hJ0
  intro r hr t ht
  obtain ⟨q, _, hq, hqr⟩ := exists_rational_between_reals hr
  have htq : realLT realZero (realMul t (realOfRational q)) := realMul_pos ht hq
  have hδ : realLT realZero (realMul (realMul t (realOfRational q)) realHalf) :=
    realMul_pos htq realHalf_pos
  obtain ⟨D, hD, hCount, hCover, hDisjoint, hExcess⟩ := hApprox _ hδ
  obtain ⟨f, hfD, hEnum, hFDisjoint⟩ :=
    exists_countable_disjoint_empty_padded_enumeration hCount hDisjoint
  have hf : f ∈ realHalfOpenBoxes (2 : V) ^ (ω : V) :=
    mem_function_of_mem_function_of_subset hfD (by
      intro B hB
      rcases mem_insert.mp hB with rfl | hB
      · exact mem_realHalfOpenBoxes.mpr (Or.inl rfl)
      · exact hD B hB)
  obtain ⟨g, hg, a, ha, b, hb, hGVal, hUnion, hWithin, hEndpoints, hBases, hVerticals, hGDisjoint⟩ :=
    exists_realPlaneBoundedBoxSequences hf hl hu hFDisjoint
  have hGX : ⋃ˢ range g ⊆ realCoordinateSpace (2 : V) := by
    intro z hz
    obtain ⟨B, hB, hzB⟩ := mem_sUnion_iff.mp hz
    exact (realHalfOpenBoxes_isSemiring (by simp : (2 : V) ∈ (ω : V))).1
      B (range_subset_of_mem_function hg B hB) z hzB
  have hAG : A ⊆ ⋃ˢ range g := by
    intro z hz
    rw [hUnion, hEnum]
    exact mem_inter_iff.mpr ⟨hCover z hz, hA z hz⟩
  have hGapX : (⋃ˢ range g) \ A ⊆ realCoordinateSpace (2 : V) :=
    fun z hz ↦ hGX z (mem_sdiff_iff.mp hz).1
  have hFullGapX : (⋃ˢ D) \ A ⊆ realCoordinateSpace (2 : V) := by
    intro z hz
    obtain ⟨B, hB, hzB⟩ := mem_sUnion_iff.mp (mem_sdiff_iff.mp hz).1
    exact (realHalfOpenBoxes_isSemiring (by simp : (2 : V) ∈ (ω : V))).1 B (hD B hB) z hzB
  have hGapSub : (⋃ˢ range g) \ A ⊆ (⋃ˢ D) \ A := by
    intro z hz
    obtain ⟨hzG, hzNot⟩ := mem_sdiff_iff.mp hz
    rw [hUnion, hEnum] at hzG
    exact mem_sdiff_iff.mpr ⟨(mem_inter_iff.mp hzG).1, hzNot⟩
  have hGapSmall := extendedNonnegativeRealLE_trans
    (hν.2.2.1 _ hGapX _ hFullGapX hGapSub) hExcess
  have hGapBudget : realLT (ν ‘ ((⋃ˢ range g) \ A)) (realMul t (realOfRational q)) :=
    realLT_of_realLE_of_realLT (hGapSmall.to_realLE hδ.2.1) (realMul_half_lt_self htq)
  have hGapLevel := hμ.realPlane_section_level_bound_of_outerMass_lt
    hIntervals hMass hv hVolume hVal hGapX hGapBudget hq hqr
  have hGUnion : ⋃ˢ range g ⊆ A ∪ ((⋃ˢ range g) \ A) := by
    intro z hz
    by_cases hzA : z ∈ A
    · exact mem_union_iff.mpr (Or.inl hzA)
    · exact mem_union_iff.mpr (Or.inr (mem_sdiff_iff.mpr ⟨hz, hzA⟩))
  have hLevelBudget : extendedNonnegativeRealLE
      (μ ‘ (realPlaneSectionLevelCoordinates μ (⋃ˢ range g) r)) t := by
    have hBound := extendedNonnegativeRealLE_trans
      (hμ.realPlane_section_level_outerMass_le_of_null_positive hGUnion hNull) hGapLevel
    simpa only [realMul_assoc ht.2.1 hq.2.1 (realInv_pos hq).2.1,
      realMul_inv_right hq.2.1 (real_ne_zero_of_pos hq), realMul_one_right ht.2.1] using hBound
  have hProfile := hν.realPlane_boxSequence_mass_le_section_profile hμ
    hBoxes hBoxMass hIntervals hMass hg ha hb hEndpoints hC hJ hBases hVerticals hGDisjoint hr
  have hLevelReal := hLevelBudget.finite_of_right_real ht.2.1
  have hHeightScaled := realLE_mul_right_of_nonneg (hLevelBudget.to_realLE ht.2.1) hJ0
  rw [realMul_comm hLevelReal hJR, realMul_comm ht.2.1 hJR] at hHeightScaled
  have hRight := realLE_add_left (realMul_mem_reals hr.2.1 hCR) hHeightScaled
  exact extendedNonnegativeRealLE_trans (hν.2.2.1 A hAX _ hGX hAG)
    (extendedNonnegativeRealLE_trans hProfile
      (realLE.to_extendedNonnegativeRealLE hRight
        ((zero_extendedNonnegativeRealLE hProfile.2.1).to_realLE hRight.1)))

/-- For a measurable plane set, null nonzero-section support forces zero
area, provided measurable sets admit the stated arbitrarily cheap disjoint
box approximations. Localization uses a canonical countable box cover and
null-union closure; it chooses no sequence of approximation witnesses. -/
theorem IsOuterMeasureOn.realPlane_value_zero_of_measurable_positiveSections_null
    {ν μ v A : V} (hν : IsOuterMeasureOn ν (realCoordinateSpace (2 : V)))
    (hμ : IsOuterMeasureOn μ (reals : V))
    (hBoxes : ∀ B ∈ realHalfOpenBoxes (2 : V),
      IsOuterMeasureMeasurable ν (realCoordinateSpace (2 : V)) B)
    (hBoxMass : ∀ a ∈ realCoordinateSpace (2 : V), ∀ b ∈ realCoordinateSpace (2 : V),
      ν ‘ (realHalfOpenBox (2 : V) a b) = realBoxVolume (2 : V) a b)
    (hIntervals : ∀ I ∈ (realHalfOpenIntervals : V), IsOuterMeasureMeasurable μ reals I)
    (hMass : ∀ a ∈ (reals : V), ∀ b ∈ (reals : V),
      μ ‘ (realHalfOpenInterval a b) = realHalfOpenSideLength a b)
    (hv : v ∈ (reals : V) ^ realHalfOpenBoxes (2 : V))
    (hVolume : ∀ a ∈ realCoordinateSpace (2 : V), ∀ b ∈ realCoordinateSpace (2 : V),
      v ‘ (realHalfOpenBox (2 : V) a b) = realBoxVolume (2 : V) a b)
    (hVal : ∀ B ⊆ realCoordinateSpace (2 : V),
      ν ‘ B = coverOuterMeasureValue v (realHalfOpenBoxes (2 : V)) B)
    (hApprox : ∀ B, IsOuterMeasureMeasurable ν (realCoordinateSpace (2 : V)) B →
      ∀ δ, realLT realZero δ →
        ∃ D, D ⊆ realHalfOpenBoxes (2 : V) ∧ D ≤# (ω : V) ∧ B ⊆ ⋃ˢ D ∧
          (∀ E ∈ D, ∀ F ∈ D, E ≠ F → E ∩ F = ∅) ∧
          extendedNonnegativeRealLE (ν ‘ (⋃ˢ D \ B)) δ)
    (hA : IsOuterMeasureMeasurable ν (realCoordinateSpace (2 : V)) A)
    (hNull : μ ‘ (realPlanePositiveSectionCoordinates μ A) = realZero) :
    ν ‘ A = realZero := by
  obtain ⟨f, hf, hCover⟩ := exists_countable_realHalfOpenBox_cover (by simp : (2 : V) ∈ (ω : V))
  obtain ⟨l, hl, u, hu, hEndpoints⟩ := exists_realPlaneBoxEndpointSequences hf
  have hFn : ∀ n ∈ (ω : V), f ‘ n ∈ realHalfOpenBoxes (2 : V) :=
    fun n hn ↦ range_subset_of_mem_function hf _ (value_mem_range hf hn)
  have hInterDef : ℒₛₑₜ-function₁[V] (fun n ↦ A ∩ (f ‘ n)) :=
    Language.DefinableFunction₂.comp (F := inter) (.const A)
      (Language.DefinableFunction₂.comp (F := value) (.const f) (.projection 0))
  obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) (℘ (realCoordinateSpace (2 : V))) (fun n ↦ A ∩ (f ‘ n)) hInterDef
    (fun _ _ ↦ mem_power_iff.mpr (fun x hx ↦ hA.1 x (mem_inter_iff.mp hx).1))
  have hValue n hn : g ‘ n = A ∩ (f ‘ n) :=
    value_eq_of_kpair_mem hg ((hGraph n hn _).mpr rfl)
  have hNullTerms : ∀ n ∈ (ω : V), ν ‘ (g ‘ n) = realZero := by
    intro n hn
    have hMeas : IsOuterMeasureMeasurable ν (realCoordinateSpace (2 : V)) (g ‘ n) := by
      rw [hValue n hn]
      exact hA.inter hν (hBoxes _ (hFn n hn))
    have hSubA : g ‘ n ⊆ A := by
      rw [hValue n hn]
      exact fun x hx ↦ (mem_inter_iff.mp hx).1
    have hBounded : g ‘ n ⊆ realHalfOpenBox (2 : V) (l ‘ n) (u ‘ n) := by
      rw [hValue n hn, ← hEndpoints n hn]
      exact fun x hx ↦ (mem_inter_iff.mp hx).2
    have hSupportNull := hμ.value_zero_of_subset_null
      (show realPlanePositiveSectionCoordinates μ A ⊆ (reals : V) from sep_subset)
      (realPlanePositiveSectionCoordinates_mono hμ hSubA) hNull
    exact hν.realPlane_value_zero_of_bounded_disjoint_approximation hμ
      hBoxes hBoxMass hIntervals hMass hv hVolume hVal
      (range_subset_of_mem_function hl _ (value_mem_range hl hn))
      (range_subset_of_mem_function hu _ (value_mem_range hu hn))
      hBounded (hApprox _ hMeas) hSupportNull
  have hUnion : ⋃ˢ range g = A := by
    ext x
    constructor
    · intro hx
      obtain ⟨B, hB, hxB⟩ := mem_sUnion_iff.mp hx
      obtain ⟨n, hnB⟩ := mem_range_iff.mp hB
      have hn := (mem_of_mem_functions hg hnB).1
      have hxG : x ∈ g ‘ n := (value_eq_of_kpair_mem hg hnB).symm ▸ hxB
      rw [hValue n hn] at hxG
      exact (mem_inter_iff.mp hxG).1
    · intro hx
      have hxCover : x ∈ ⋃ˢ range f := hCover ▸ hA.1 x hx
      obtain ⟨B, hB, hxB⟩ := mem_sUnion_iff.mp hxCover
      obtain ⟨n, hnB⟩ := mem_range_iff.mp hB
      have hn := (mem_of_mem_functions hf hnB).1
      have hxF : x ∈ f ‘ n := (value_eq_of_kpair_mem hf hnB).symm ▸ hxB
      exact mem_sUnion_iff.mpr ⟨g ‘ n, value_mem_range hg hn,
        (hValue n hn).symm ▸ mem_inter_iff.mpr ⟨hx, hxF⟩⟩
  simpa only [hUnion] using hν.null_sequence_union hg hNullTerms

end LO.FirstOrder.SetTheory
