module

public import Foundation.FirstOrder.SetTheory.RealPlaneCountableCoverSections
public import Foundation.FirstOrder.SetTheory.RealPartialSumExtendedBound
public import Foundation.FirstOrder.SetTheory.OuterMeasureCoverCosts

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A countable rectangle cover of finite total cost has a quantitative
section-level bound. Repeated rectangles retain their full cost. A smaller
positive threshold is used at the finite prefixes, so equality at the limit
does not incorrectly require equality at a finite stage. No choice is used. -/
theorem IsOuterMeasureOn.realPlane_boxSequence_section_level_bound
    {μ v f c s t q r : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hIntervals : ∀ I ∈ (realHalfOpenIntervals : V), IsOuterMeasureMeasurable μ reals I)
    (hMass : ∀ l ∈ (reals : V), ∀ u ∈ (reals : V),
      μ ‘ (realHalfOpenInterval l u) = realHalfOpenSideLength l u)
    (hv : v ∈ (reals : V) ^ realHalfOpenBoxes (2 : V))
    (hVolume : ∀ a ∈ realCoordinateSpace (2 : V), ∀ b ∈ realCoordinateSpace (2 : V),
      v ‘ (realHalfOpenBox (2 : V) a b) = realBoxVolume (2 : V) a b)
    (hf : f ∈ realHalfOpenBoxes (2 : V) ^ (ω : V))
    (hCosts : ∀ i ∈ (ω : V), c ‘ i = v ‘ (f ‘ i))
    (hs : HasExtendedNonnegativeSum c s) (ht : t ∈ (reals : V))
    (hBound : extendedNonnegativeRealLE s t)
    (hq : realLT realZero q) (hqr : realLT q r) :
    extendedNonnegativeRealLE
      (μ ‘ (realPlaneSectionLevelCoordinates μ (⋃ˢ range f) r))
      (realMul t (realInv q)) := by
  obtain ⟨e, he, hSup⟩ := hs
  have hcR : c ∈ (reals : V) ^ (ω : V) := by
    apply mem_function.intro
    · intro z hz
      obtain ⟨i, hi, y, _, rfl⟩ :=
        mem_prod_iff.mp (subset_prod_of_mem_function he.1 z hz)
      have hVal := value_eq_of_kpair_mem he.1 hz
      have hReal : c ‘ i ∈ (reals : V) := by
        rw [hCosts i hi]
        exact range_subset_of_mem_function hv _ (value_mem_range hv
          (range_subset_of_mem_function hf _ (value_mem_range hf hi)))
      exact kpair_mem_iff.mpr ⟨hi, hVal ▸ hReal⟩
    · exact exists_unique_of_mem_function he.1
  have hcNonneg : ∀ i ∈ (ω : V), realLE realZero (c ‘ i) := by
    intro i hi
    exact (zero_extendedNonnegativeRealLE
      (range_subset_of_mem_function he.1 _ (value_mem_range he.1 hi))).to_realLE
      (range_subset_of_mem_function hcR _ (value_mem_range hcR hi))
  obtain ⟨p, hp⟩ := exists_realPartialSumSequence hcR
  have hpBound := hp.le_of_extended_sum_bound hcNonneg ⟨e, he, hSup⟩ ht hBound
  have ht0 : realLE realZero t :=
    (zero_extendedNonnegativeRealLE hBound.2.1).to_realLE ht
  have hInv := realInv_pos hq
  have hBudget0 := realZero_le_realMul_of_nonneg ht0 (realLE_of_realLT hInv)
  apply hμ.realPlane_boxSequence_section_level_le_of_prefix_bounds hIntervals hf hq hqr
    (mem_extendedNonnegativeReals.mpr (Or.inr hBudget0))
  intro a ha b hb hEndpoints n hn
  have han := realPlane_endpointSequence_restrict_mem ha hn
  have hbn := realPlane_endpointSequence_restrict_mem hb hn
  have hFiniteCosts : ∀ j ∈ n,
      c ‘ j = realBoxVolume (2 : V) ((a ↾ n) ‘ j) ((b ↾ n) ‘ j) := by
    intro j hj
    have hjω := IsOrdinal.ω.transitive _ hn _ hj
    rw [restrict_value_eq_on_domain ha han hj, restrict_value_eq_on_domain hb hbn hj,
      hCosts j hjω, hEndpoints j hjω]
    exact hVolume _ (range_subset_of_mem_function ha _ (value_mem_range ha hjω))
      _ (range_subset_of_mem_function hb _ (value_mem_range hb hjω))
  obtain ⟨_, hFinite, hRaw⟩ := hμ.realPlane_finiteRectangle_section_level_estimate
    hIntervals hMass hn han hbn hp hFiniteCosts hq
  rw [realPlaneFiniteRectangleUnion_restrict_eq ha hb hn] at hFinite hRaw
  have hDiv := realLE_mul_left_of_pos hInv (realLE_trans hRaw (hpBound n hn))
  rw [← realMul_assoc hInv.2.1 hq.2.1 hFinite,
    realMul_inv_left hq.2.1 (real_ne_zero_of_pos hq),
    realMul_one_left hFinite, realMul_comm hInv.2.1 ht] at hDiv
  exact hDiv.to_extendedNonnegativeRealLE
    ((zero_extendedNonnegativeRealLE (hμ.value_mem
      (show realPlaneSectionLevelCoordinates μ (realPlaneFiniteRectangleUnion a b n) q ⊆
        (reals : V) from sep_subset))).to_realLE hFinite)

/-- The same estimate for any set covered by a countable source-box cover,
not only the union of the cover. No measurability of the set or its section
levels is assumed. -/
theorem IsOuterMeasureOn.realPlane_countableCoverCost_section_level_bound
    {μ v A s t q r : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hIntervals : ∀ I ∈ (realHalfOpenIntervals : V), IsOuterMeasureMeasurable μ reals I)
    (hMass : ∀ l ∈ (reals : V), ∀ u ∈ (reals : V),
      μ ‘ (realHalfOpenInterval l u) = realHalfOpenSideLength l u)
    (hv : v ∈ (reals : V) ^ realHalfOpenBoxes (2 : V))
    (hVolume : ∀ a ∈ realCoordinateSpace (2 : V), ∀ b ∈ realCoordinateSpace (2 : V),
      v ‘ (realHalfOpenBox (2 : V) a b) = realBoxVolume (2 : V) a b)
    (hCost : IsCountableCoverCost v (realHalfOpenBoxes (2 : V)) A s)
    (ht : t ∈ (reals : V)) (hBound : extendedNonnegativeRealLE s t)
    (hq : realLT realZero q) (hqr : realLT q r) :
    extendedNonnegativeRealLE (μ ‘ (realPlaneSectionLevelCoordinates μ A r))
      (realMul t (realInv q)) := by
  obtain ⟨f, hf, hCover, c, _, hCosts, hs⟩ := hCost
  exact extendedNonnegativeRealLE_trans (hμ.2.2.1 _ sep_subset _ sep_subset
    (realPlaneSectionLevelCoordinates_mono hμ hCover))
    (hμ.realPlane_boxSequence_section_level_bound hIntervals hMass hv hVolume
      hf hCosts hs ht hBound hq hqr)

end LO.FirstOrder.SetTheory
