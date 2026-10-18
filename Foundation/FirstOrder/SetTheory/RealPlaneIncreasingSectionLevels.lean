module

public import Foundation.FirstOrder.SetTheory.RealPlaneNullSections
public import Foundation.FirstOrder.SetTheory.OuterMeasureContinuityBelow
public import Foundation.FirstOrder.SetTheory.ExtendedNonnegativeOrder

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Enlarging a plane set enlarges every outer-length superlevel set. -/
theorem realPlaneSectionLevelCoordinates_mono {μ A B r : V}
    (hμ : IsOuterMeasureOn μ (reals : V)) (hAB : A ⊆ B) :
    realPlaneSectionLevelCoordinates μ A r ⊆ realPlaneSectionLevelCoordinates μ B r := by
  intro x hx
  obtain ⟨hxR, hxLevel⟩ := mem_realPlaneSectionLevelCoordinates.mp hx
  exact mem_realPlaneSectionLevelCoordinates.mpr ⟨hxR,
    extendedNonnegativeRealLE_trans hxLevel (hμ.2.2.1
      _ (realPlaneVerticalSection_subset_reals A x)
      _ (realPlaneVerticalSection_subset_reals B x) (realPlaneVerticalSection_mono hAB))⟩

/-- A strict threshold at the union of increasing measurable sections is
detected at a finite stage with any smaller nonnegative threshold.
The threshold slack is essential: equality need not occur at a finite stage. -/
theorem exists_realPlane_section_level_stage_of_lt {μ f q r x : V}
    (hμ : IsOuterMeasureOn μ (reals : V))
    (hf : f ∈ (℘ (realCoordinateSpace (2 : V))) ^ (ω : V))
    (hSections : ∀ n ∈ (ω : V), ∀ y ∈ (reals : V),
      IsOuterMeasureMeasurable μ reals (realPlaneVerticalSection (f ‘ n) y))
    (hIncreasing : ∀ n ∈ (ω : V), ∀ m ∈ (ω : V), n ∈ m → f ‘ n ⊆ f ‘ m)
    (hq : realLE realZero q) (hqr : realLT q r)
    (hx : x ∈ realPlaneSectionLevelCoordinates μ (⋃ˢ range f) r) :
    ∃ n ∈ (ω : V), x ∈ realPlaneSectionLevelCoordinates μ (f ‘ n) q := by
  classical
  obtain ⟨hxR, hxLevel⟩ := mem_realPlaneSectionLevelCoordinates.mp hx
  obtain ⟨g, hg, hValue, hUnion⟩ := exists_realPlaneVerticalSection_sequence hf x
  have hGM : ∀ n ∈ (ω : V), IsOuterMeasureMeasurable μ reals (g ‘ n) := by
    intro n hn
    rw [hValue n hn]
    exact hSections n hn x hxR
  have hGI : ∀ n ∈ (ω : V), ∀ m ∈ (ω : V), n ∈ m → g ‘ n ⊆ g ‘ m := by
    intro n hn m hm hnm
    rw [hValue n hn, hValue m hm]
    exact realPlaneVerticalSection_mono (hIncreasing n hn m hm hnm)
  have hqE : q ∈ (extendedNonnegativeReals : V) :=
    mem_extendedNonnegativeReals.mpr (Or.inr hq)
  by_contra hNot
  have hUpper : ∀ n ∈ (ω : V), extendedNonnegativeRealLE (μ ‘ (g ‘ n)) q := by
    intro n hn
    apply extendedNonnegativeRealLE_of_not_reverse (hμ.value_mem (hGM n hn).1) hqE
    intro hLevel
    apply hNot
    refine ⟨n, hn, mem_realPlaneSectionLevelCoordinates.mpr ⟨hxR, ?_⟩⟩
    simpa only [hValue n hn] using hLevel
  have hUnionBound := hμ.increasingUnion_le_of_upper_bound hg hGM hGI hqE hUpper
  rw [← hUnion] at hUnionBound
  exact realLT_not_reverse_realLE hqr
    ((extendedNonnegativeRealLE_trans hxLevel hUnionBound).to_realLE hq.2.1)

/-- The smaller-threshold stage sets form a definable increasing sequence,
and their union contains the larger-threshold set of the plane union. -/
theorem exists_realPlane_increasing_section_levels {μ f q r : V}
    (hμ : IsOuterMeasureOn μ (reals : V))
    (hf : f ∈ (℘ (realCoordinateSpace (2 : V))) ^ (ω : V))
    (hSections : ∀ n ∈ (ω : V), ∀ x ∈ (reals : V),
      IsOuterMeasureMeasurable μ reals (realPlaneVerticalSection (f ‘ n) x))
    (hIncreasing : ∀ n ∈ (ω : V), ∀ m ∈ (ω : V), n ∈ m → f ‘ n ⊆ f ‘ m)
    (hq : realLE realZero q) (hqr : realLT q r) :
    ∃ g ∈ (℘ (reals : V)) ^ (ω : V),
      (∀ n ∈ (ω : V), g ‘ n = realPlaneSectionLevelCoordinates μ (f ‘ n) q) ∧
      (∀ n ∈ (ω : V), ∀ m ∈ (ω : V), n ∈ m → g ‘ n ⊆ g ‘ m) ∧
      realPlaneSectionLevelCoordinates μ (⋃ˢ range f) r ⊆ ⋃ˢ range g := by
  obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) (℘ (reals : V)) (fun n ↦ realPlaneSectionLevelCoordinates μ (f ‘ n) q)
    (by definability) (fun _ _ ↦ mem_power_iff.mpr sep_subset)
  have hValue : ∀ n ∈ (ω : V), g ‘ n = realPlaneSectionLevelCoordinates μ (f ‘ n) q :=
    fun n hn ↦ value_eq_of_kpair_mem hg ((hGraph n hn _).mpr rfl)
  refine ⟨g, hg, hValue, ?_, ?_⟩
  · intro n hn m hm hnm
    rw [hValue n hn, hValue m hm]
    exact realPlaneSectionLevelCoordinates_mono hμ (hIncreasing n hn m hm hnm)
  · intro x hx
    obtain ⟨n, hn, hLevel⟩ := exists_realPlane_section_level_stage_of_lt
      hμ hf hSections hIncreasing hq hqr hx
    exact mem_sUnion_iff.mpr ⟨g ‘ n, value_mem_range hg hn, (hValue n hn).symm ▸ hLevel⟩

/-- Uniform bounds on measurable smaller-threshold stage sets pass to the
outer measure of the larger-threshold union set. The union's level set need
not itself be assumed measurable. No internal countable choice is used. -/
theorem realPlane_increasing_union_section_level_le_of_stage_bounds {ρ μ f q r u : V}
    (hρ : IsOuterMeasureOn ρ (reals : V)) (hμ : IsOuterMeasureOn μ (reals : V))
    (hf : f ∈ (℘ (realCoordinateSpace (2 : V))) ^ (ω : V))
    (hSections : ∀ n ∈ (ω : V), ∀ x ∈ (reals : V),
      IsOuterMeasureMeasurable μ reals (realPlaneVerticalSection (f ‘ n) x))
    (hIncreasing : ∀ n ∈ (ω : V), ∀ m ∈ (ω : V), n ∈ m → f ‘ n ⊆ f ‘ m)
    (hq : realLE realZero q) (hqr : realLT q r)
    (hLevelMeas : ∀ n ∈ (ω : V),
      IsOuterMeasureMeasurable ρ reals (realPlaneSectionLevelCoordinates μ (f ‘ n) q))
    (hu : u ∈ (extendedNonnegativeReals : V))
    (hBound : ∀ n ∈ (ω : V),
      extendedNonnegativeRealLE (ρ ‘ (realPlaneSectionLevelCoordinates μ (f ‘ n) q)) u) :
    extendedNonnegativeRealLE (ρ ‘ (realPlaneSectionLevelCoordinates μ (⋃ˢ range f) r)) u := by
  obtain ⟨g, hg, hValue, hGI, hInside⟩ :=
    exists_realPlane_increasing_section_levels hμ hf hSections hIncreasing hq hqr
  have hGM : ∀ n ∈ (ω : V), IsOuterMeasureMeasurable ρ reals (g ‘ n) := by
    intro n hn
    rw [hValue n hn]
    exact hLevelMeas n hn
  have hUnionBound := hρ.increasingUnion_le_of_upper_bound hg hGM hGI hu (by
    intro n hn
    simpa only [hValue n hn] using hBound n hn)
  have hUnionSpace : ⋃ˢ range g ⊆ (reals : V) := by
    intro x hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
    exact mem_power_iff.mp (range_subset_of_mem_function hg D hD) x hxD
  exact extendedNonnegativeRealLE_trans
    (hρ.2.2.1 _ sep_subset _ hUnionSpace hInside) hUnionBound

end LO.FirstOrder.SetTheory
