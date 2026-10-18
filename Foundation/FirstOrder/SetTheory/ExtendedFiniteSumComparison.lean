module

public import Foundation.FirstOrder.SetTheory.IndexedExtendedSums
public import Foundation.FirstOrder.SetTheory.ExtendedSubseriesBounds

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Finite sums depend only on the relevant initial segment, not on
the arbitrary infinite padding in their witnesses. -/
theorem IsExtendedNonnegativePartialSumSequence.prefix_mono {a b p q N : V}
    (hp : IsExtendedNonnegativePartialSumSequence a p)
    (hq : IsExtendedNonnegativePartialSumSequence b q)
    (hN : N ∈ (ω : V))
    (hab : ∀ i ∈ N, extendedNonnegativeRealLE (a ‘ i) (b ‘ i)) :
    extendedNonnegativeRealLE (p ‘ N) (q ‘ N) := by
  have h : ∀ n ∈ (ω : V), n ⊆ N → extendedNonnegativeRealLE (p ‘ n) (q ‘ n) := by
    apply naturalNumber_induction
      (fun n ↦ n ⊆ N → extendedNonnegativeRealLE (p ‘ n) (q ‘ n)) (by definability)
    · intro _
      rw [hp.2.2.1, hq.2.2.1]
      exact extendedNonnegativeRealLE_refl zero_mem_extendedNonnegativeReals
    · intro n hn ih hSub
      have hnN : n ∈ N := hSub n (mem_succ_self n)
      have hnSub : n ⊆ N := fun x hx ↦ hSub x (mem_succ_iff.mpr (Or.inr hx))
      rw [hp.2.2.2 n hn, hq.2.2.2 n hn]
      exact extendedNonnegativeRealLE_trans
        (extendedNonnegativeRealLE_add_right (ih hnSub)
          (range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hn)))
        (extendedNonnegativeRealLE_add_left
          (range_subset_of_mem_function hq.2.1 _ (value_mem_range hq.2.1 hn)) (hab n hnN))
  exact h N hN (subset_refl N)

theorem IsExtendedNonnegativePartialSumSequence.prefix_eq {a b p q N : V}
    (hp : IsExtendedNonnegativePartialSumSequence a p)
    (hq : IsExtendedNonnegativePartialSumSequence b q)
    (hN : N ∈ (ω : V)) (hab : ∀ i ∈ N, a ‘ i = b ‘ i) : p ‘ N = q ‘ N := by
  apply extendedNonnegativeRealLE_antisymm
  · apply hp.prefix_mono hq hN
    intro i hi
    rw [hab i hi]
    exact extendedNonnegativeRealLE_refl
      (range_subset_of_mem_function hq.1 _
        (value_mem_range hq.1 (IsOrdinal.ω.transitive _ hN _ hi)))
  · apply hq.prefix_mono hp hN
    intro i hi
    rw [hab i hi]
    exact extendedNonnegativeRealLE_refl
      (range_subset_of_mem_function hq.1 _
        (value_mem_range hq.1 (IsOrdinal.ω.transitive _ hN _ hi)))

/-- Two witnesses enumerating the same finite terms in the same order
give the same subsum, regardless of their padding or partial-sum graphs. -/
theorem finiteExtendedSubsum_witness_unique {a e t u p q n : V}
    (hn : n ∈ (ω : V))
    (hp : IsExtendedNonnegativePartialSumSequence t p)
    (hq : IsExtendedNonnegativePartialSumSequence u q)
    (ht : ∀ i ∈ n, t ‘ i = a ‘ (e ‘ i))
    (hu : ∀ i ∈ n, u ‘ i = a ‘ (e ‘ i)) : p ‘ n = q ‘ n :=
  hp.prefix_eq hq hn (fun i hi ↦ (ht i hi).trans (hu i hi).symm)

end LO.FirstOrder.SetTheory
