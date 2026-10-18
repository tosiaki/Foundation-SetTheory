module

public import Foundation.FirstOrder.SetTheory.OuterMeasureFiniteCoverBounds
public import Foundation.FirstOrder.SetTheory.ExtendedFiniteSumAddition

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsOuterMeasureOn.split_mass_eq_of_one_side {ν X A D : V}
    (hν : IsOuterMeasureOn ν X) (hD : D ⊆ X)
    (hSide : D ⊆ A ∨ ∀ x ∈ D, x ∉ A) :
    extendedNonnegativeRealAdd (ν ‘ (D ∩ A)) (ν ‘ (D \ A)) = ν ‘ D := by
  rcases hSide with hIn | hOut
  · have hI : D ∩ A = D := by
      ext x; simp only [mem_inter_iff]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hIn x h⟩⟩
    have hE : D \ A = ∅ := by
      ext x
      constructor
      · intro h; exact False.elim ((mem_sdiff_iff.mp h).2 (hIn x (mem_sdiff_iff.mp h).1))
      · intro h; exact False.elim (not_mem_empty h)
    rw [hI, hE, hν.2.1, extendedNonnegativeRealAdd_zero_right (hν.value_mem hD)]
  · have hI : D ∩ A = ∅ := by
      ext x
      constructor
      · intro h; exact False.elim (hOut x (mem_inter_iff.mp h).1 (mem_inter_iff.mp h).2)
      · intro h; exact False.elim (not_mem_empty h)
    have hE : D \ A = D := by
      ext x; simp only [mem_sdiff_iff]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hOut x h⟩⟩
    rw [hI, hE, hν.2.1,
      extendedNonnegativeRealAdd_comm zero_mem_extendedNonnegativeReals (hν.value_mem hD),
      extendedNonnegativeRealAdd_zero_right (hν.value_mem hD)]

/-- Finite splitting costs are bounded by the finite original costs when
each covering piece satisfies the corresponding split bound. -/
theorem IsOuterMeasureOn.partialUnion_split_le_partialSum {ν X A f a p : V}
    (hν : IsOuterMeasureOn ν X) (hf : f ∈ (℘ X) ^ (ω : V))
    (hp : IsExtendedNonnegativePartialSumSequence a p)
    (hLocal : ∀ n ∈ (ω : V), extendedNonnegativeRealLE
      (extendedNonnegativeRealAdd (ν ‘ ((f ‘ n) ∩ A)) (ν ‘ ((f ‘ n) \ A))) (a ‘ n)) :
    ∀ n ∈ (ω : V), extendedNonnegativeRealLE
      (extendedNonnegativeRealAdd
        (ν ‘ ((subsetSequencePartialUnion X f n) ∩ A))
        (ν ‘ ((subsetSequencePartialUnion X f n) \ A))) (p ‘ n) := by
  have hSubset (n : V) : subsetSequencePartialUnion X f n ⊆ X :=
    fun x hx ↦ (mem_subsetSequencePartialUnion.mp hx).1
  have hInter {D : V} (hD : D ⊆ X) : D ∩ A ⊆ X :=
    fun x hx ↦ hD x (mem_inter_iff.mp hx).1
  have hDiff {D : V} (hD : D ⊆ X) : D \ A ⊆ X :=
    fun x hx ↦ hD x (mem_sdiff_iff.mp hx).1
  apply naturalNumber_induction (fun n ↦ extendedNonnegativeRealLE
    (extendedNonnegativeRealAdd
      (ν ‘ ((subsetSequencePartialUnion X f n) ∩ A))
      (ν ‘ ((subsetSequencePartialUnion X f n) \ A))) (p ‘ n)) (by definability)
  · simp only [subsetSequencePartialUnion_zero, empty_inter, empty_sdiff,
      hν.2.1, hp.2.2.1, extendedNonnegativeRealAdd_zero_right zero_mem_extendedNonnegativeReals]
    exact extendedNonnegativeRealLE_refl zero_mem_extendedNonnegativeReals
  · intro n hn ih
    have hfn : f ‘ n ⊆ X := mem_power_iff.mp
      (range_subset_of_mem_function hf _ (value_mem_range hf hn))
    let U := subsetSequencePartialUnion X f n
    have hI : (U ∪ f ‘ n) ∩ A = (U ∩ A) ∪ ((f ‘ n) ∩ A) := by
      ext x; simp only [mem_inter_iff, mem_union_iff]; tauto
    have hD : (U ∪ f ‘ n) \ A = (U \ A) ∪ ((f ‘ n) \ A) := by
      ext x; simp only [mem_sdiff_iff, mem_union_iff]; tauto
    have hL := hν.2.2.2.1 _ (hInter (hSubset n)) _ (hInter hfn)
    have hR := hν.2.2.2.1 _ (hDiff (hSubset n)) _ (hDiff hfn)
    rw [subsetSequencePartialUnion_succ hfn, hp.2.2.2 n hn]
    change extendedNonnegativeRealLE
      (extendedNonnegativeRealAdd (ν ‘ ((U ∪ f ‘ n) ∩ A))
        (ν ‘ ((U ∪ f ‘ n) \ A))) (extendedNonnegativeRealAdd (p ‘ n) (a ‘ n))
    rw [hI, hD]
    have hStep := extendedNonnegativeRealLE_trans
      (extendedNonnegativeRealLE_add_right hL hR.1)
      (extendedNonnegativeRealLE_add_left hL.2.1 hR)
    rw [extendedNonnegativeRealAdd_shuffle
      (hν.value_mem (hInter (hSubset n))) (hν.value_mem (hInter hfn))
      (hν.value_mem (hDiff (hSubset n))) (hν.value_mem (hDiff hfn))] at hStep
    exact extendedNonnegativeRealLE_trans hStep
      (extendedNonnegativeRealLE_trans
        (extendedNonnegativeRealLE_add_right ih (hLocal n hn).1)
        (extendedNonnegativeRealLE_add_left ih.2.1 (hLocal n hn)))

end LO.FirstOrder.SetTheory
