module

public import Foundation.FirstOrder.SetTheory.RealPartialSums

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A finite sum of successive additive increments recovers the final value.
Only the increments before the finite endpoint are constrained. -/
theorem IsRealPartialSumSequence.prefix_of_increments {a p v N : V}
    (hp : IsRealPartialSumSequence a p) (hv : v ∈ (reals : V) ^ (ω : V))
    (hN : N ∈ (ω : V))
    (hStep : ∀ i ∈ N, v ‘ (succ i) = realAdd (v ‘ i) (a ‘ i)) :
    realAdd (v ‘ (0 : V)) (p ‘ N) = v ‘ N := by
  have hv0 := range_subset_of_mem_function hv _ (value_mem_range hv zero_mem_ω)
  have h : ∀ n ∈ (ω : V), n ⊆ N → realAdd (v ‘ (0 : V)) (p ‘ n) = v ‘ n := by
    apply naturalNumber_induction
      (fun n ↦ n ⊆ N → realAdd (v ‘ (0 : V)) (p ‘ n) = v ‘ n) (by definability)
    · intro _
      rw [hp.2.2.1, realAdd_zero_right hv0]
    · intro n hn ih hs
      have hnN := hs n (mem_succ_self n)
      have hsub : n ⊆ N := fun i hi ↦ hs i (mem_succ_iff.mpr (Or.inr hi))
      have hpR := range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hn)
      have haR := range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hn)
      rw [hp.2.2.2 n hn, ← realAdd_assoc hv0 hpR haR, ih hsub, ← hStep n hnN]
  exact h N hN (subset_refl N)

theorem IsRealPartialSumSequence.prefix_of_zero_increments {a p v N : V}
    (hp : IsRealPartialSumSequence a p) (hv : v ∈ (reals : V) ^ (ω : V))
    (hN : N ∈ (ω : V)) (hZero : v ‘ (0 : V) = realZero)
    (hStep : ∀ i ∈ N, v ‘ (succ i) = realAdd (v ‘ i) (a ‘ i)) :
    p ‘ N = v ‘ N := by
  have he := hp.prefix_of_increments hv hN hStep
  rw [hZero, realAdd_zero_left
    (range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hN))] at he
  exact he

end LO.FirstOrder.SetTheory
