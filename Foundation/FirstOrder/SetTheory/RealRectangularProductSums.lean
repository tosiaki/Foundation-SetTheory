module

public import Foundation.FirstOrder.SetTheory.RealFiniteSumScaling

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A finite rectangular sum of pairwise products factors as the product of
the two finite sums. Row witnesses and tail padding are unrestricted outside
the rectangle, and either finite side may be empty. -/
theorem real_rectangular_product_sum {a b p q T P c r N K : V}
    (hp : IsRealPartialSumSequence a p) (hq : IsRealPartialSumSequence b q)
    (hr : IsRealPartialSumSequence c r) (hN : N ∈ (ω : V)) (hK : K ∈ (ω : V))
    (hRows : ∀ i ∈ N, IsRealPartialSumSequence (T ‘ i) (P ‘ i))
    (hTerms : ∀ i ∈ N, ∀ j ∈ K, (T ‘ i) ‘ j = realMul (a ‘ i) (b ‘ j))
    (hTotals : ∀ i ∈ N, c ‘ i = (P ‘ i) ‘ K) :
    r ‘ N = realMul (p ‘ N) (q ‘ K) := by
  have hqK := range_subset_of_mem_function hq.2.1 _ (value_mem_range hq.2.1 hK)
  apply hp.prefix_scale_right hr hN hqK
  intro i hi
  rw [hTotals i hi]
  exact hq.prefix_scale (hRows i hi) hK
    (range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 (IsOrdinal.ω.transitive _ hN _ hi)))
    (hTerms i hi)

end LO.FirstOrder.SetTheory
