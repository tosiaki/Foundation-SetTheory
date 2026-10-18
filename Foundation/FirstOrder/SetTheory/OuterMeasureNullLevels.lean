module

public import Foundation.FirstOrder.SetTheory.OuterMeasureNullCompletion
public import Foundation.FirstOrder.SetTheory.OuterMeasureLocalizedCovers
public import Foundation.FirstOrder.SetTheory.ExtendedOneTermSeries
public import Foundation.FirstOrder.SetTheory.PositiveSummableBudgetZF
public import Foundation.FirstOrder.SetTheory.RealHalfOpenIntervals
public import Foundation.FirstOrder.SetTheory.PowerSetQuotient

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Countable unions of outer-null sets are outer-null, without any
measurability or choice assumptions on the pieces. -/
theorem IsOuterMeasureOn.null_sequence_union {ν X f : V}
    (hν : IsOuterMeasureOn ν X) (hf : f ∈ (℘ X) ^ (ω : V))
    (hNull : ∀ n ∈ (ω : V), ν ‘ (f ‘ n) = realZero) :
    ν ‘ (⋃ˢ range f) = realZero := by
  obtain ⟨a, ha, _, _, hMass⟩ := hν.exists_massSeries hf
  have hZero : ∀ n ∈ (ω : V), a ‘ n = realZero :=
    fun n hn ↦ (hMass n hn).trans (hNull n hn)
  have hSum := hasExtendedNonnegativeSum_of_one_term ha zero_mem_extendedNonnegativeReals
    (hZero 0 zero_mem_ω) (fun n hn _ ↦ hZero n hn)
  have hSub := hν.2.2.2.2 f hf a realZero ha hMass hSum
  have hUnionX : ⋃ˢ range f ⊆ X := by
    intro x hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
    exact mem_power_iff.mp (range_subset_of_mem_function hf D hD) x hxD
  exact extendedNonnegativeRealLE_antisymm hSub
    (zero_extendedNonnegativeRealLE (hν.value_mem hUnionX))

/-- Family-indexed null-union closure. A countable family can be enumerated
canonically from an injection into omega; no countable choice is needed. -/
theorem IsOuterMeasureOn.null_countable_sUnion {ν X H : V}
    (hν : IsOuterMeasureOn ν X) (hH : H ⊆ ℘ X) (hCount : H ≤# (ω : V))
    (hNull : ∀ D ∈ H, ν ‘ D = realZero) : ν ‘ (⋃ˢ H) = realZero := by
  classical
  by_cases hNe : IsNonempty H
  · obtain ⟨f, hf, hRange⟩ := exists_surjection_of_cardLE hNe hCount
    have hfX := mem_function_of_mem_function_of_subset hf hH
    have hZero := hν.null_sequence_union hfX (fun n hn ↦
      hNull _ (range_subset_of_mem_function hf _ (value_mem_range hf hn)))
    simpa only [hRange] using hZero
  · have hEmpty : ⋃ˢ H = ∅ := by
      ext x
      constructor
      · intro hx
        obtain ⟨D, hD, _⟩ := mem_sUnion_iff.mp hx
        exact False.elim (hNe ⟨D, hD⟩)
      · intro hx; exact False.elim (not_mem_empty hx)
    rw [hEmpty]
    exact hν.2.1

/-- Every nonzero extended nonnegative value dominates a strictly positive
rational real. This includes positive infinity. -/
theorem exists_positive_rational_le_extended_of_ne_zero {z : V}
    (hz : z ∈ (extendedNonnegativeReals : V)) (hne : z ≠ realZero) :
    ∃ q ∈ (rationals : V), realLT realZero (realOfRational q) ∧
      extendedNonnegativeRealLE (realOfRational q) z := by
  rcases mem_extendedNonnegativeReals.mp hz with rfl | hFinite
  · obtain ⟨n, _, hn⟩ := exists_nat_real_gt (V := V) realZero_mem_reals
    obtain ⟨q, hq, hPos, _⟩ := exists_rational_between_reals hn
    exact ⟨q, hq, hPos, extendedNonnegativeRealLE_infinity
      (mem_extendedNonnegativeReals.mpr (Or.inr (realLE_of_realLT hPos)))⟩
  · have hPos := realLT_of_realLE_of_ne hFinite (fun he ↦ hne he.symm)
    obtain ⟨q, hq, hqPos, hqz⟩ := exists_rational_between_reals hPos
    exact ⟨q, hq, hqPos,
      mem_extendedNonnegativeReals.mpr (Or.inr (realLE_of_realLT hqPos)), hz,
      (realLE_of_realLT hqz).2.2⟩

/-- The nonzero-value set of an extended nonnegative function. Using
nonzero rather than real strict positivity retains infinite function values. -/
noncomputable def extendedPositiveValueSet (f X : V) : V :=
  {x ∈ X; f ‘ x ≠ realZero}

noncomputable def extendedValueLevelSet (f X r : V) : V :=
  {x ∈ X; extendedNonnegativeRealLE r (f ‘ x)}

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem mem_extendedPositiveValueSet {f X x : V} :
    x ∈ extendedPositiveValueSet f X ↔ x ∈ X ∧ f ‘ x ≠ realZero := mem_sep_iff

@[simp] theorem mem_extendedValueLevelSet {f X r x : V} :
    x ∈ extendedValueLevelSet f X r ↔ x ∈ X ∧ extendedNonnegativeRealLE r (f ‘ x) := mem_sep_iff

instance extendedPositiveValueSet.definable : ℒₛₑₜ-function₂[V] extendedPositiveValueSet := by
  have hd : ℒₛₑₜ-relation₃[V] (fun H f X ↦ ∀ x,
    x ∈ H ↔ x ∈ X ∧ f ‘ x ≠ realZero) := by unfold realZero; definability
  apply hd.of_iff
  intro v
  change v 0 = extendedPositiveValueSet (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_extendedPositiveValueSet]

instance extendedValueLevelSet.definable : ℒₛₑₜ-function₃[V] extendedValueLevelSet := by
  have hd : ℒₛₑₜ-relation₄[V] (fun H f X r ↦ ∀ x,
    x ∈ H ↔ x ∈ X ∧ extendedNonnegativeRealLE r (f ‘ x)) := by definability
  apply hd.of_iff
  intro v
  change v 0 = extendedValueLevelSet (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_extendedValueLevelSet]

/-- Positive rational level sets exhaust the nonzero-value set. -/
theorem extendedPositiveValueSet_eq_rational_level_union {f X : V}
    (hf : f ∈ (extendedNonnegativeReals : V) ^ X) :
    ∃ g ∈ (℘ X) ^ {q ∈ (rationals : V); realLT realZero (realOfRational q)},
      (∀ q ∈ {q ∈ (rationals : V); realLT realZero (realOfRational q)},
        g ‘ q = extendedValueLevelSet f X (realOfRational q)) ∧
      extendedPositiveValueSet f X = ⋃ˢ range g := by
  let P : V := {q ∈ (rationals : V); realLT realZero (realOfRational q)}
  obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction P (℘ X)
    (fun q ↦ extendedValueLevelSet f X (realOfRational q)) (by definability)
    (fun _ _ ↦ mem_power_iff.mpr sep_subset)
  have hVal : ∀ q ∈ P, g ‘ q = extendedValueLevelSet f X (realOfRational q) :=
    fun q hq ↦ value_eq_of_kpair_mem hg ((hGraph q hq _).mpr rfl)
  refine ⟨g, hg, hVal, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨hxX, hxNe⟩ := mem_extendedPositiveValueSet.mp hx
    obtain ⟨q, hq, hPos, hLE⟩ := exists_positive_rational_le_extended_of_ne_zero
      (range_subset_of_mem_function hf _ (value_mem_range hf hxX)) hxNe
    have hqP : q ∈ P := mem_sep_iff.mpr ⟨hq, hPos⟩
    refine mem_sUnion_iff.mpr ⟨g ‘ q, value_mem_range hg hqP, ?_⟩
    rw [hVal q hqP]
    exact mem_extendedValueLevelSet.mpr ⟨hxX, hLE⟩
  · intro hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
    obtain ⟨q, hqD⟩ := mem_range_iff.mp hD
    have hq := (mem_of_mem_functions hg hqD).1
    rw [← value_eq_of_kpair_mem hg hqD, hVal q hq] at hxD
    obtain ⟨hxX, hLE⟩ := mem_extendedValueLevelSet.mp hxD
    refine mem_extendedPositiveValueSet.mpr ⟨hxX, ?_⟩
    intro he
    rw [he] at hLE
    exact realLT_not_reverse_realLE (mem_sep_iff.mp hq).2 (hLE.to_realLE realZero_mem_reals)

/-- A nonnegative function vanishes outside an outer-null set exactly when
all its strictly positive real threshold sets are outer-null. The function
need not be measurable, and no internal choice axiom is required. -/
theorem IsOuterMeasureOn.positiveValueSet_null_iff_levels_null {ν f X : V}
    (hν : IsOuterMeasureOn ν X) (hf : f ∈ (extendedNonnegativeReals : V) ^ X) :
    ν ‘ (extendedPositiveValueSet f X) = realZero ↔
      ∀ r, realLT realZero r → ν ‘ (extendedValueLevelSet f X r) = realZero := by
  constructor
  · intro hNull r hr
    apply hν.value_zero_of_subset_null (show extendedPositiveValueSet f X ⊆ X from sep_subset) ?_ hNull
    intro x hx
    obtain ⟨hxX, hLE⟩ := mem_extendedValueLevelSet.mp hx
    refine mem_extendedPositiveValueSet.mpr ⟨hxX, ?_⟩
    intro he
    rw [he] at hLE
    exact realLT_not_reverse_realLE hr (hLE.to_realLE realZero_mem_reals)
  · intro hLevels
    obtain ⟨g, hg, hVal, hUnion⟩ := extendedPositiveValueSet_eq_rational_level_union hf
    rw [hUnion]
    apply hν.null_countable_sUnion (range_subset_of_mem_function hg)
      (range_cardLE_omega_of_mem_function_of_cardLE_omega
        ((cardLE_of_subset (show {q ∈ (rationals : V); realLT realZero (realOfRational q)} ⊆
          (rationals : V) from sep_subset)).trans rationals_cardEQ_omega.le) hg)
    intro D hD
    obtain ⟨q, hqD⟩ := mem_range_iff.mp hD
    have hq := (mem_of_mem_functions hg hqD).1
    rw [← value_eq_of_kpair_mem hg hqD, hVal q hq]
    exact hLevels _ (mem_sep_iff.mp hq).2

end LO.FirstOrder.SetTheory
