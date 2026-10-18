module

public import Foundation.FirstOrder.SetTheory.OuterMeasureSigmaAlgebra

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Every subset of an outer-null set is outer-null. No measurability of
either set, and no choice hypothesis, is needed. -/
theorem IsOuterMeasureOn.value_zero_of_subset_null {ν X N A : V}
    (hν : IsOuterMeasureOn ν X) (hN : N ⊆ X) (hAN : A ⊆ N)
    (hNull : ν ‘ N = realZero) : ν ‘ A = realZero := by
  have hAX : A ⊆ X := subset_trans hAN hN
  have hLE := hν.2.2.1 A hAX N hN hAN
  rw [hNull] at hLE
  exact extendedNonnegativeRealLE_antisymm hLE
    (zero_extendedNonnegativeRealLE (hν.value_mem hAX))

/-- Outer-null sets are Caratheodory-measurable, directly from monotonicity
and the splitting inequality. -/
theorem IsOuterMeasureOn.measurable_of_value_zero {ν X A : V}
    (hν : IsOuterMeasureOn ν X) (hA : A ⊆ X) (hNull : ν ‘ A = realZero) :
    IsOuterMeasureMeasurable ν X A := by
  apply hν.measurable_of_split_le hA
  intro E hE
  have hInterNull : ν ‘ (E ∩ A) = realZero := hν.value_zero_of_subset_null hA
    (fun x hx ↦ (mem_inter_iff.mp hx).2) hNull
  have hDiffE : E \ A ⊆ E := fun x hx ↦ (mem_sdiff_iff.mp hx).1
  have hDiffX : E \ A ⊆ X := subset_trans hDiffE hE
  rw [hInterNull, extendedNonnegativeRealAdd_comm zero_mem_extendedNonnegativeReals
    (hν.value_mem hDiffX), extendedNonnegativeRealAdd_zero_right (hν.value_mem hDiffX)]
  exact hν.2.2.1 _ hDiffX E hE hDiffE

/-- All subsets of outer-null sets belong to the full Caratheodory sigma
algebra, including subsets not in the original source sigma algebra. -/
theorem IsOuterMeasureOn.measurable_of_subset_null {ν X N A : V}
    (hν : IsOuterMeasureOn ν X) (hN : N ⊆ X) (hAN : A ⊆ N)
    (hNull : ν ‘ N = realZero) : IsOuterMeasureMeasurable ν X A :=
  hν.measurable_of_value_zero (subset_trans hAN hN)
    (hν.value_zero_of_subset_null hN hAN hNull)

/-- A set between a measurable lower set and a carrier-contained upper set
with outer-null gap is measurable. The upper set need not be measurable. -/
theorem IsOuterMeasureOn.measurable_of_null_sandwich {ν X L U A : V}
    (hν : IsOuterMeasureOn ν X) (hL : IsOuterMeasureMeasurable ν X L)
    (hU : U ⊆ X) (hLA : L ⊆ A) (hAU : A ⊆ U)
    (hNull : ν ‘ (U \ L) = realZero) : IsOuterMeasureMeasurable ν X A := by
  have hGapX : U \ L ⊆ X := fun x hx ↦ hU x (mem_sdiff_iff.mp hx).1
  have hDiffGap : A \ L ⊆ U \ L := by
    intro x hx
    obtain ⟨hxA, hxNot⟩ := mem_sdiff_iff.mp hx
    exact mem_sdiff_iff.mpr ⟨hAU x hxA, hxNot⟩
  have hDiff := hν.measurable_of_subset_null hGapX hDiffGap hNull
  have he : L ∪ (A \ L) = A := by
    ext x
    simp only [mem_union_iff, mem_sdiff_iff]
    constructor
    · exact fun hx ↦ hx.elim (hLA x) (fun h ↦ h.1)
    · intro hx
      by_cases hxL : x ∈ L
      · exact Or.inl hxL
      · exact Or.inr ⟨hx, hxL⟩
  simpa only [he] using hL.union hν hDiff

/-- Once measurable sets admit source-sigma-algebra null sandwiches, those
sandwiches characterize the full measurable sigma algebra. The reverse
implication is ZF-only and needs only measurable lower sets. -/
theorem IsOuterMeasureOn.measurable_iff_sigma_null_sandwich {ν X S A : V}
    (hν : IsOuterMeasureOn ν X) (hS : IsSigmaAlgebraOfSubsetsOn S X)
    (hInside : S ⊆ outerMeasureMeasurableSets ν X)
    (hSandwich : ∀ D, IsOuterMeasureMeasurable ν X D →
      ∃ L ∈ S, ∃ U ∈ S, L ⊆ D ∧ D ⊆ U ∧ ν ‘ (U \ L) = realZero) :
    IsOuterMeasureMeasurable ν X A ↔
      ∃ L ∈ S, ∃ U ∈ S, L ⊆ A ∧ A ⊆ U ∧ ν ‘ (U \ L) = realZero := by
  constructor
  · exact hSandwich A
  · rintro ⟨L, hL, U, hU, hLA, hAU, hNull⟩
    exact hν.measurable_of_null_sandwich
      (mem_outerMeasureMeasurableSets.mp (hInside L hL))
      (hS.1.subset_space U hU) hLA hAU hNull

/-- Completion described by lower and upper source-sigma-algebra sets
whose intervening gap is outer-null. -/
noncomputable def sigmaNullCompletion (ν S X : V) : V :=
  {A ∈ ℘ X; ∃ L ∈ S, ∃ U ∈ S, L ⊆ A ∧ A ⊆ U ∧ ν ‘ (U \ L) = realZero}

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem mem_sigmaNullCompletion {ν S X A : V} :
    A ∈ sigmaNullCompletion ν S X ↔ A ⊆ X ∧
      ∃ L ∈ S, ∃ U ∈ S, L ⊆ A ∧ A ⊆ U ∧ ν ‘ (U \ L) = realZero := by
  simp only [sigmaNullCompletion, mem_sep_iff, mem_power_iff]

instance sigmaNullCompletion.definable : ℒₛₑₜ-function₃[V] sigmaNullCompletion := by
  have hd : ℒₛₑₜ-relation₄[V] (fun H ν S X ↦ ∀ A,
    A ∈ H ↔ A ⊆ X ∧ ∃ L ∈ S, ∃ U ∈ S,
      L ⊆ A ∧ A ⊆ U ∧ ν ‘ (U \ L) = realZero) := by
    unfold realZero
    definability
  apply hd.of_iff
  intro v
  change v 0 = sigmaNullCompletion (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_sigmaNullCompletion]

theorem IsOuterMeasureOn.sigmaNullCompletion_eq_measurableSets {ν X S : V}
    (hν : IsOuterMeasureOn ν X) (hS : IsSigmaAlgebraOfSubsetsOn S X)
    (hInside : S ⊆ outerMeasureMeasurableSets ν X)
    (hSandwich : ∀ A, IsOuterMeasureMeasurable ν X A →
      ∃ L ∈ S, ∃ U ∈ S, L ⊆ A ∧ A ⊆ U ∧ ν ‘ (U \ L) = realZero) :
    sigmaNullCompletion ν S X = outerMeasureMeasurableSets ν X := by
  ext A
  simp only [mem_sigmaNullCompletion, mem_outerMeasureMeasurableSets]
  constructor
  · intro h
    exact (hν.measurable_iff_sigma_null_sandwich hS hInside hSandwich).mpr h.2
  · intro h
    exact ⟨h.1, (hν.measurable_iff_sigma_null_sandwich hS hInside hSandwich).mp h⟩

theorem IsOuterMeasureOn.sigmaNullCompletion_isSigmaAlgebra {ν X S : V}
    (hν : IsOuterMeasureOn ν X) (hS : IsSigmaAlgebraOfSubsetsOn S X)
    (hInside : S ⊆ outerMeasureMeasurableSets ν X)
    (hSandwich : ∀ A, IsOuterMeasureMeasurable ν X A →
      ∃ L ∈ S, ∃ U ∈ S, L ⊆ A ∧ A ⊆ U ∧ ν ‘ (U \ L) = realZero) :
    IsSigmaAlgebraOfSubsetsOn (sigmaNullCompletion ν S X) X := by
  rw [hν.sigmaNullCompletion_eq_measurableSets hS hInside hSandwich]
  exact hν.measurableSets_isSigmaAlgebra

end LO.FirstOrder.SetTheory
