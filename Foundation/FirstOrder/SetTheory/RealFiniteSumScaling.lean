module

public import Foundation.FirstOrder.SetTheory.RealPartialSums
public import Foundation.FirstOrder.SetTheory.RealSeriesScaling

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Finite sums commute with multiplication by any real, not only a positive
one. Only factors before the finite endpoint must satisfy the scaling equation. -/
theorem IsRealPartialSumSequence.prefix_scale {a b p q N ρ : V}
    (hp : IsRealPartialSumSequence a p) (hq : IsRealPartialSumSequence b q)
    (hN : N ∈ (ω : V)) (hρ : ρ ∈ (reals : V))
    (hTerms : ∀ i ∈ N, b ‘ i = realMul ρ (a ‘ i)) :
    q ‘ N = realMul ρ (p ‘ N) := by
  have h : ∀ n ∈ (ω : V), n ⊆ N → q ‘ n = realMul ρ (p ‘ n) := by
    apply naturalNumber_induction (fun n ↦ n ⊆ N → q ‘ n = realMul ρ (p ‘ n)) (by definability)
    · intro _
      rw [hp.2.2.1, hq.2.2.1, realMul_zero_right]
    · intro n hn ih hs
      have hnN := hs n (mem_succ_self n)
      have hsub : n ⊆ N := fun i hi ↦ hs i (mem_succ_iff.mpr (Or.inr hi))
      rw [hq.2.2.2 n hn, hp.2.2.2 n hn, ih hsub, hTerms n hnN,
        realMul_distrib_right hρ
          (range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hn))
          (range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hn))]
  exact h N hN (subset_refl N)

theorem IsRealPartialSumSequence.prefix_scale_right {a b p q N ρ : V}
    (hp : IsRealPartialSumSequence a p) (hq : IsRealPartialSumSequence b q)
    (hN : N ∈ (ω : V)) (hρ : ρ ∈ (reals : V))
    (hTerms : ∀ i ∈ N, b ‘ i = realMul (a ‘ i) ρ) :
    q ‘ N = realMul (p ‘ N) ρ := by
  rw [realMul_comm (range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hN)) hρ]
  apply hp.prefix_scale hq hN hρ
  intro i hi
  rw [hTerms i hi, realMul_comm
    (range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 (IsOrdinal.ω.transitive _ hN _ hi))) hρ]

end LO.FirstOrder.SetTheory
