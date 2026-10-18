module

public import Foundation.FirstOrder.SetTheory.RealPlaneSections
public import Foundation.FirstOrder.SetTheory.OuterMeasureNullLevels

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The internal scalar-coordinate function assigning outer length to each
vertical section. Outer length is defined even for exceptional nonmeasurable
sections of a completed-measurable plane set. -/
noncomputable def realPlaneSectionMassFunction (ν A : V) : V :=
  {p ∈ (reals : V) ×ˢ (extendedNonnegativeReals : V);
    kpair.π₂ p = ν ‘ (realPlaneVerticalSection A (kpair.π₁ p))}

instance realPlaneSectionMassFunction.definable : ℒₛₑₜ-function₂[V] realPlaneSectionMassFunction := by
  have hd : ℒₛₑₜ-relation₃[V] (fun f ν A ↦ ∀ p,
    p ∈ f ↔ p ∈ (reals : V) ×ˢ (extendedNonnegativeReals : V) ∧
      kpair.π₂ p = ν ‘ (realPlaneVerticalSection A (kpair.π₁ p))) := by definability
  apply hd.of_iff
  intro v
  change v 0 = realPlaneSectionMassFunction (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, realPlaneSectionMassFunction, mem_sep_iff]

theorem realPlaneSectionMassFunction_mem {ν : V}
    (hν : IsOuterMeasureOn ν (reals : V)) (A : V) :
    realPlaneSectionMassFunction ν A ∈ (extendedNonnegativeReals : V) ^ (reals : V) := by
  apply mem_function.intro sep_subset
  intro x hx
  refine ⟨ν ‘ (realPlaneVerticalSection A x), ?_, ?_⟩
  · exact mem_sep_iff.mpr ⟨kpair_mem_iff.mpr
      ⟨hx, hν.value_mem (realPlaneVerticalSection_subset_reals A x)⟩, by simp⟩
  · intro y hy
    simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using (mem_sep_iff.mp hy).2

theorem realPlaneSectionMassFunction_value {ν A x : V}
    (hν : IsOuterMeasureOn ν (reals : V)) (hx : x ∈ (reals : V)) :
    (realPlaneSectionMassFunction ν A) ‘ x = ν ‘ (realPlaneVerticalSection A x) := by
  apply value_eq_of_kpair_mem (realPlaneSectionMassFunction_mem hν A)
  exact mem_sep_iff.mpr ⟨kpair_mem_iff.mpr
    ⟨hx, hν.value_mem (realPlaneVerticalSection_subset_reals A x)⟩, by simp⟩

/-- Coordinates of nonzero outer-length sections. Nonzero includes infinite
section length, which a finite-real strict comparison would omit. -/
noncomputable def realPlanePositiveSectionCoordinates (ν A : V) : V :=
  {x ∈ (reals : V); ν ‘ (realPlaneVerticalSection A x) ≠ realZero}

noncomputable def realPlaneSectionLevelCoordinates (ν A r : V) : V :=
  {x ∈ (reals : V); extendedNonnegativeRealLE r (ν ‘ (realPlaneVerticalSection A x))}

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem mem_realPlanePositiveSectionCoordinates {ν A x : V} :
    x ∈ realPlanePositiveSectionCoordinates ν A ↔
      x ∈ (reals : V) ∧ ν ‘ (realPlaneVerticalSection A x) ≠ realZero := mem_sep_iff

@[simp] theorem mem_realPlaneSectionLevelCoordinates {ν A r x : V} :
    x ∈ realPlaneSectionLevelCoordinates ν A r ↔
      x ∈ (reals : V) ∧ extendedNonnegativeRealLE r (ν ‘ (realPlaneVerticalSection A x)) := mem_sep_iff

instance realPlanePositiveSectionCoordinates.definable :
    ℒₛₑₜ-function₂[V] realPlanePositiveSectionCoordinates := by
  have hd : ℒₛₑₜ-relation₃[V] (fun H ν A ↦ ∀ x,
    x ∈ H ↔ x ∈ (reals : V) ∧ ν ‘ (realPlaneVerticalSection A x) ≠ realZero) := by
    unfold realZero
    definability
  apply hd.of_iff
  intro v
  change v 0 = realPlanePositiveSectionCoordinates (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_realPlanePositiveSectionCoordinates]

instance realPlaneSectionLevelCoordinates.definable :
    ℒₛₑₜ-function₃[V] realPlaneSectionLevelCoordinates := by
  have hd : ℒₛₑₜ-relation₄[V] (fun H ν A r ↦ ∀ x,
    x ∈ H ↔ x ∈ (reals : V) ∧ extendedNonnegativeRealLE r (ν ‘ (realPlaneVerticalSection A x))) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = realPlaneSectionLevelCoordinates (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_realPlaneSectionLevelCoordinates]

theorem realPlanePositiveSectionCoordinates_eq_positiveValueSet {ν : V}
    (hν : IsOuterMeasureOn ν (reals : V)) (A : V) :
    realPlanePositiveSectionCoordinates ν A =
      extendedPositiveValueSet (realPlaneSectionMassFunction ν A) reals := by
  ext x
  by_cases hx : x ∈ (reals : V)
  · simp only [mem_realPlanePositiveSectionCoordinates, mem_extendedPositiveValueSet,
      hx, true_and, realPlaneSectionMassFunction_value hν hx]
  · simp only [mem_realPlanePositiveSectionCoordinates, mem_extendedPositiveValueSet, hx, false_and]

theorem realPlaneSectionLevelCoordinates_eq_valueLevelSet {ν : V}
    (hν : IsOuterMeasureOn ν (reals : V)) (A r : V) :
    realPlaneSectionLevelCoordinates ν A r =
      extendedValueLevelSet (realPlaneSectionMassFunction ν A) reals r := by
  ext x
  by_cases hx : x ∈ (reals : V)
  · simp only [mem_realPlaneSectionLevelCoordinates, mem_extendedValueLevelSet,
      hx, true_and, realPlaneSectionMassFunction_value hν hx]
  · simp only [mem_realPlaneSectionLevelCoordinates, mem_extendedValueLevelSet, hx, false_and]

/-- The almost-everywhere-null section condition is equivalent to nullity
of every positive threshold set. Neither the plane set nor its individual
sections need to be measurable for this reformulation. -/
theorem realPlane_positiveSections_null_iff_levels_null {μ ν A : V}
    (hμ : IsOuterMeasureOn μ (reals : V)) (hν : IsOuterMeasureOn ν (reals : V)) :
    μ ‘ (realPlanePositiveSectionCoordinates ν A) = realZero ↔
      ∀ r, realLT realZero r → μ ‘ (realPlaneSectionLevelCoordinates ν A r) = realZero := by
  simpa only [← realPlanePositiveSectionCoordinates_eq_positiveValueSet hν,
    ← realPlaneSectionLevelCoordinates_eq_valueLevelSet hν] using
      hμ.positiveValueSet_null_iff_levels_null (realPlaneSectionMassFunction_mem hν A)

theorem realPlanePositiveSectionCoordinates_mono {ν A B : V}
    (hν : IsOuterMeasureOn ν (reals : V)) (hAB : A ⊆ B) :
    realPlanePositiveSectionCoordinates ν A ⊆ realPlanePositiveSectionCoordinates ν B := by
  intro x hx
  obtain ⟨hxR, hxNe⟩ := mem_realPlanePositiveSectionCoordinates.mp hx
  refine mem_realPlanePositiveSectionCoordinates.mpr ⟨hxR, ?_⟩
  intro hNull
  exact hxNe (hν.value_zero_of_subset_null (realPlaneVerticalSection_subset_reals B x)
    (realPlaneVerticalSection_mono hAB) hNull)

/-- Nonzero section coordinates commute with countable unions: countable
subadditivity detects a nonzero union section in at least one piece. -/
theorem exists_realPlanePositiveSectionCoordinates_countable_union {ν H : V}
    (hν : IsOuterMeasureOn ν (reals : V)) (hCount : H ≤# (ω : V)) :
    ∃ g ∈ (℘ (reals : V)) ^ H,
      (∀ A ∈ H, g ‘ A = realPlanePositiveSectionCoordinates ν A) ∧
      realPlanePositiveSectionCoordinates ν (⋃ˢ H) = ⋃ˢ range g := by
  obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    H (℘ (reals : V)) (realPlanePositiveSectionCoordinates ν) (by definability)
    (fun _ _ ↦ mem_power_iff.mpr sep_subset)
  have hVal : ∀ A ∈ H, g ‘ A = realPlanePositiveSectionCoordinates ν A :=
    fun A hA ↦ value_eq_of_kpair_mem hg ((hGraph A hA _).mpr rfl)
  refine ⟨g, hg, hVal, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨hxR, hxNe⟩ := mem_realPlanePositiveSectionCoordinates.mp hx
    by_contra hxNot
    have hPieces : ∀ A ∈ H, ν ‘ (realPlaneVerticalSection A x) = realZero := by
      intro A hA
      by_contra hNe
      apply hxNot
      refine mem_sUnion_iff.mpr ⟨g ‘ A, value_mem_range hg hA, ?_⟩
      rw [hVal A hA]
      exact mem_realPlanePositiveSectionCoordinates.mpr ⟨hxR, hNe⟩
    apply hxNe
    rw [realPlaneVerticalSection_sUnion]
    apply hν.null_countable_sUnion
      (fun D hD ↦ by
        obtain ⟨A, _, rfl⟩ := mem_realPlaneSectionFamily.mp hD
        exact mem_power_iff.mpr (realPlaneVerticalSection_subset_reals A x))
      (realPlaneSectionFamily_cardLE_omega hCount x)
    intro D hD
    obtain ⟨A, hA, rfl⟩ := mem_realPlaneSectionFamily.mp hD
    exact hPieces A hA
  · intro hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
    obtain ⟨A, hAD⟩ := mem_range_iff.mp hD
    have hA := (mem_of_mem_functions hg hAD).1
    rw [← value_eq_of_kpair_mem hg hAD, hVal A hA] at hxD
    exact realPlanePositiveSectionCoordinates_mono hν (subset_sUnion_of_mem hA) x hxD

/-- Countably many sets with almost-everywhere-null sections again have
almost-everywhere-null sections. This is an outer-measure fact in ZF. -/
theorem realPlane_countable_union_null_sections {μ ν H : V}
    (hμ : IsOuterMeasureOn μ (reals : V)) (hν : IsOuterMeasureOn ν (reals : V))
    (hCount : H ≤# (ω : V))
    (hNull : ∀ A ∈ H, μ ‘ (realPlanePositiveSectionCoordinates ν A) = realZero) :
    μ ‘ (realPlanePositiveSectionCoordinates ν (⋃ˢ H)) = realZero := by
  obtain ⟨g, hg, hVal, hUnion⟩ := exists_realPlanePositiveSectionCoordinates_countable_union hν hCount
  rw [hUnion]
  apply hμ.null_countable_sUnion (range_subset_of_mem_function hg)
    (range_cardLE_omega_of_mem_function_of_cardLE_omega hCount hg)
  intro D hD
  obtain ⟨A, hAD⟩ := mem_range_iff.mp hD
  have hA := (mem_of_mem_functions hg hAD).1
  rw [← value_eq_of_kpair_mem hg hAD, hVal A hA]
  exact hNull A hA

end LO.FirstOrder.SetTheory
