module

public import Foundation.FirstOrder.SetTheory.RealPartialSums

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem realAdd_shuffle {x y z w : V}
    (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V))
    (hz : z ∈ (reals : V)) (hw : w ∈ (reals : V)) :
    realAdd (realAdd x y) (realAdd z w) = realAdd (realAdd x z) (realAdd y w) := by
  rw [realAdd_assoc hx hy (realAdd_mem_reals hz hw),
    ← realAdd_assoc hy hz hw, realAdd_comm hy hz,
    realAdd_assoc hz hy hw, ← realAdd_assoc hx hz (realAdd_mem_reals hy hw)]

/-- Finite real sums commute with termwise addition, with no sign restrictions. -/
theorem IsRealPartialSumSequence.prefix_add {a b c p q r N : V}
    (hp : IsRealPartialSumSequence a p) (hq : IsRealPartialSumSequence b q)
    (hr : IsRealPartialSumSequence c r) (hN : N ∈ (ω : V))
    (hTerms : ∀ i ∈ N, c ‘ i = realAdd (a ‘ i) (b ‘ i)) :
    r ‘ N = realAdd (p ‘ N) (q ‘ N) := by
  have h : ∀ n ∈ (ω : V), n ⊆ N → r ‘ n = realAdd (p ‘ n) (q ‘ n) := by
    apply naturalNumber_induction
      (fun n ↦ n ⊆ N → r ‘ n = realAdd (p ‘ n) (q ‘ n)) (by definability)
    · intro _
      rw [hp.2.2.1, hq.2.2.1, hr.2.2.1, realAdd_zero_right realZero_mem_reals]
    · intro n hn ih hs
      have hnN := hs n (mem_succ_self n)
      have hsub : n ⊆ N := fun i hi ↦ hs i (mem_succ_iff.mpr (Or.inr hi))
      rw [hr.2.2.2 n hn, hp.2.2.2 n hn, hq.2.2.2 n hn, ih hsub, hTerms n hnN]
      exact realAdd_shuffle
        (range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hn))
        (range_subset_of_mem_function hq.2.1 _ (value_mem_range hq.2.1 hn))
        (range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hn))
        (range_subset_of_mem_function hq.1 _ (value_mem_range hq.1 hn))
  exact h N hN (subset_refl N)

end LO.FirstOrder.SetTheory
