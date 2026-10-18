module

public import Foundation.FirstOrder.SetTheory.RealPlaneFiniteCoverSections
public import Foundation.FirstOrder.SetTheory.RealPlaneIncreasingSectionLevels
public import Foundation.FirstOrder.SetTheory.RealPlaneBoxSequences
public import Foundation.FirstOrder.SetTheory.BooleanSubalgebra

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem realPlane_endpointSequence_restrict_mem {a n : V}
    (ha : a ∈ realCoordinateSpace (2 : V) ^ (ω : V)) (hn : n ∈ (ω : V)) :
    a ↾ n ∈ realCoordinateSpace (2 : V) ^ n :=
  restrict_mem_function_of_mapsTo ha (IsOrdinal.ω.transitive _ hn)
    (fun _ hi ↦ range_subset_of_mem_function ha _
      (value_mem_range ha (IsOrdinal.ω.transitive _ hn _ hi)))

theorem realPlaneFiniteRectangleUnion_restrict_eq {a b n : V}
    (ha : a ∈ realCoordinateSpace (2 : V) ^ (ω : V))
    (hb : b ∈ realCoordinateSpace (2 : V) ^ (ω : V)) (hn : n ∈ (ω : V)) :
    realPlaneFiniteRectangleUnion (a ↾ n) (b ↾ n) n = realPlaneFiniteRectangleUnion a b n := by
  ext z
  simp only [mem_realPlaneFiniteRectangleUnion]
  constructor <;> rintro ⟨i, hi, hz⟩ <;> refine ⟨i, hi, ?_⟩
  · simpa only [restrict_value_eq_on_domain ha (realPlane_endpointSequence_restrict_mem ha hn) hi,
      restrict_value_eq_on_domain hb (realPlane_endpointSequence_restrict_mem hb hn) hi] using hz
  · simpa only [restrict_value_eq_on_domain ha (realPlane_endpointSequence_restrict_mem ha hn) hi,
      restrict_value_eq_on_domain hb (realPlane_endpointSequence_restrict_mem hb hn) hi] using hz

/-- A supplied sequence of source boxes has increasing finite rectangle
prefixes, with exactly the original union. Endpoint extraction and the entire
prefix graph are definable; no countable choice is used. -/
theorem exists_realPlane_boxSequence_prefixes {f : V}
    (hf : f ∈ realHalfOpenBoxes (2 : V) ^ (ω : V)) :
    ∃ a ∈ realCoordinateSpace (2 : V) ^ (ω : V),
      ∃ b ∈ realCoordinateSpace (2 : V) ^ (ω : V),
        ∃ g ∈ (℘ (realCoordinateSpace (2 : V))) ^ (ω : V),
          (∀ i ∈ (ω : V), f ‘ i = realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i)) ∧
          (∀ n ∈ (ω : V), g ‘ n = realPlaneFiniteRectangleUnion a b n) ∧
          (∀ n ∈ (ω : V), ∀ m ∈ (ω : V), n ∈ m → g ‘ n ⊆ g ‘ m) ∧
          ⋃ˢ range g = ⋃ˢ range f := by
  obtain ⟨a, ha, b, hb, hEndpoints⟩ := exists_realPlaneBoxEndpointSequences hf
  obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) (℘ (realCoordinateSpace (2 : V)))
    (fun n ↦ realPlaneFiniteRectangleUnion a b n) (by definability)
    (fun _ _ ↦ mem_power_iff.mpr sep_subset)
  have hValue : ∀ n ∈ (ω : V), g ‘ n = realPlaneFiniteRectangleUnion a b n :=
    fun n hn ↦ value_eq_of_kpair_mem hg ((hGraph n hn _).mpr rfl)
  refine ⟨a, ha, b, hb, g, hg, hEndpoints, hValue, ?_, ?_⟩
  · intro n hn m hm hnm z hz
    rw [hValue n hn] at hz
    rw [hValue m hm]
    obtain ⟨i, hi, hzi⟩ := mem_realPlaneFiniteRectangleUnion.mp hz
    exact mem_realPlaneFiniteRectangleUnion.mpr
      ⟨i, (IsOrdinal.nat hm).transitive _ hnm _ hi, hzi⟩
  · ext z
    constructor
    · intro hz
      obtain ⟨D, hD, hzD⟩ := mem_sUnion_iff.mp hz
      obtain ⟨n, hnD⟩ := mem_range_iff.mp hD
      have hn := (mem_of_mem_functions hg hnD).1
      have hDValue : D = realPlaneFiniteRectangleUnion a b n :=
        (value_eq_of_kpair_mem hg hnD).symm.trans (hValue n hn)
      obtain ⟨i, hi, hzi⟩ := mem_realPlaneFiniteRectangleUnion.mp (hDValue ▸ hzD)
      have hiω := IsOrdinal.ω.transitive _ hn _ hi
      exact mem_sUnion_iff.mpr ⟨f ‘ i, value_mem_range hf hiω, (hEndpoints i hiω).symm ▸ hzi⟩
    · intro hz
      obtain ⟨D, hD, hzD⟩ := mem_sUnion_iff.mp hz
      obtain ⟨i, hiD⟩ := mem_range_iff.mp hD
      have hi := (mem_of_mem_functions hf hiD).1
      have hDValue : D = realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i) :=
        (value_eq_of_kpair_mem hf hiD).symm.trans (hEndpoints i hi)
      have hiSucc : succ i ∈ (ω : V) := ω_succ_closed hi
      refine mem_sUnion_iff.mpr ⟨g ‘ (succ i), value_mem_range hg hiSucc, ?_⟩
      rw [hValue (succ i) hiSucc]
      exact mem_realPlaneFiniteRectangleUnion.mpr ⟨i, mem_succ_self i, hDValue ▸ hzD⟩

/-- Every section of a finite rectangle union is scalar-measurable if all
source intervals are. This finite induction works even at the empty prefix. -/
theorem IsOuterMeasureOn.realPlane_finiteRectangle_sections_measurable
    {μ a b n : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hIntervals : ∀ I ∈ (realHalfOpenIntervals : V), IsOuterMeasureMeasurable μ reals I)
    (ha : a ∈ realCoordinateSpace (2 : V) ^ (ω : V))
    (hb : b ∈ realCoordinateSpace (2 : V) ^ (ω : V)) (hn : n ∈ (ω : V)) (x : V) :
    IsOuterMeasureMeasurable μ reals (realPlaneVerticalSection (realPlaneFiniteRectangleUnion a b n) x) := by
  have h : ∀ k ∈ (ω : V),
      IsOuterMeasureMeasurable μ reals (realPlaneVerticalSection (realPlaneFiniteRectangleUnion a b k) x) := by
    apply naturalNumber_induction (fun k ↦
      IsOuterMeasureMeasurable μ reals (realPlaneVerticalSection (realPlaneFiniteRectangleUnion a b k) x))
      (by definability)
    · have hEmpty : realPlaneFiniteRectangleUnion a b (0 : V) = ∅ := by
        ext z
        simp only [mem_realPlaneFiniteRectangleUnion, zero_def, not_mem_empty, false_and, exists_false]
      simpa only [hEmpty, realPlaneVerticalSection_empty] using hμ.empty_measurable
    · intro k hk ih
      have hUnion : realPlaneFiniteRectangleUnion a b (succ k) =
          realPlaneFiniteRectangleUnion a b k ∪ realHalfOpenBox (2 : V) (a ‘ k) (b ‘ k) := by
        ext z
        simp only [mem_realPlaneFiniteRectangleUnion, mem_succ_iff, mem_union_iff]
        constructor
        · rintro ⟨i, rfl | hi, hz⟩
          · exact Or.inr hz
          · exact Or.inl ⟨i, hi, hz⟩
        · rintro (⟨i, hi, hz⟩ | hz)
          · exact ⟨i, Or.inr hi, hz⟩
          · exact ⟨k, Or.inl rfl, hz⟩
      rw [hUnion, realPlaneVerticalSection_union]
      apply ih.union hμ
      apply hIntervals
      apply realPlaneVerticalSection_mem_realHalfOpenIntervals
      exact mem_realHalfOpenBoxes.mpr (Or.inr ⟨_, range_subset_of_mem_function ha _
        (value_mem_range ha hk), _, range_subset_of_mem_function hb _ (value_mem_range hb hk), rfl⟩)
  exact h n hn

/-- Concrete finite rectangle level estimates lift to a countable source-box
union, with strict threshold slack. Stage level measurability and measurable
sections are proved from the source intervals, rather than assumed. -/
theorem IsOuterMeasureOn.realPlane_boxSequence_section_level_le_of_prefix_bounds
    {μ f q r u : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hIntervals : ∀ I ∈ (realHalfOpenIntervals : V), IsOuterMeasureMeasurable μ reals I)
    (hf : f ∈ realHalfOpenBoxes (2 : V) ^ (ω : V))
    (hq : realLT realZero q) (hqr : realLT q r)
    (hu : u ∈ (extendedNonnegativeReals : V))
    (hBound : ∀ a ∈ realCoordinateSpace (2 : V) ^ (ω : V),
      ∀ b ∈ realCoordinateSpace (2 : V) ^ (ω : V),
        (∀ i ∈ (ω : V), f ‘ i = realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i)) →
        ∀ n ∈ (ω : V),
          extendedNonnegativeRealLE
            (μ ‘ (realPlaneSectionLevelCoordinates μ (realPlaneFiniteRectangleUnion a b n) q)) u) :
    extendedNonnegativeRealLE (μ ‘ (realPlaneSectionLevelCoordinates μ (⋃ˢ range f) r)) u := by
  obtain ⟨a, ha, b, hb, g, hg, hEndpoints, hValue, hIncreasing, hUnion⟩ :=
    exists_realPlane_boxSequence_prefixes hf
  rw [← hUnion]
  apply realPlane_increasing_union_section_level_le_of_stage_bounds hμ hμ hg
    (by
      intro n hn x _
      rw [hValue n hn]
      exact hμ.realPlane_finiteRectangle_sections_measurable hIntervals ha hb hn x)
    hIncreasing (realLE_of_realLT hq) hqr
    (by
      intro n hn
      rw [hValue n hn, ← realPlaneFiniteRectangleUnion_restrict_eq ha hb hn]
      exact hμ.realPlane_finiteRectangle_section_level_measurable hIntervals hn
        (realPlane_endpointSequence_restrict_mem ha hn) (realPlane_endpointSequence_restrict_mem hb hn) hq)
    hu
  intro n hn
  simpa only [hValue n hn] using hBound a ha b hb hEndpoints n hn

end LO.FirstOrder.SetTheory
