module

public import Foundation.FirstOrder.SetTheory.RealBoxSideLengths
public import Foundation.FirstOrder.SetTheory.RealBoxVolumeSumSequences
public import Foundation.FirstOrder.SetTheory.RealRectangularProductSums

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Extending every box of a finite family by every interval of another finite
family factors the total volume into the two finite totals. Empty cells and
empty indexing prefixes are allowed. This is the induction step for grid sums. -/
theorem realBox_rectangular_extension_sum {n N K A B a p l u b q X Y T P c r : V}
    (hn : n ∈ (ω : V)) (hN : N ∈ (ω : V)) (hK : K ∈ (ω : V))
    (hBase : IsRealBoxVolumeSumSequence n A B a p)
    (hA : A ∈ realCoordinateSpace n ^ (ω : V))
    (hWidths : IsRealPartialSumSequence b q)
    (hWidthTerms : ∀ j ∈ K, b ‘ j = realHalfOpenSideLength (l ‘ j) (u ‘ j))
    (hRows : ∀ i ∈ N,
      IsRealBoxVolumeSumSequence (succ n) (X ‘ i) (Y ‘ i) (T ‘ i) (P ‘ i))
    (hX : ∀ i ∈ N, ∀ j ∈ K, (X ‘ i) ‘ j ∈ realCoordinateSpace (succ n))
    (hY : ∀ i ∈ N, ∀ j ∈ K, (Y ‘ i) ‘ j ∈ realCoordinateSpace (succ n))
    (hLower : ∀ i ∈ N, ∀ j ∈ K, ∀ k ∈ n, ((X ‘ i) ‘ j) ‘ k = (A ‘ i) ‘ k)
    (hUpper : ∀ i ∈ N, ∀ j ∈ K, ∀ k ∈ n, ((Y ‘ i) ‘ j) ‘ k = (B ‘ i) ‘ k)
    (hLastLower : ∀ i ∈ N, ∀ j ∈ K, ((X ‘ i) ‘ j) ‘ n = l ‘ j)
    (hLastUpper : ∀ i ∈ N, ∀ j ∈ K, ((Y ‘ i) ‘ j) ‘ n = u ‘ j)
    (hOuter : IsRealPartialSumSequence c r)
    (hTotals : ∀ i ∈ N, c ‘ i = (P ‘ i) ‘ K) :
    r ‘ N = realMul (p ‘ N) (q ‘ K) := by
  apply real_rectangular_product_sum hBase.1 hWidths hOuter hN hK
    (fun i hi ↦ (hRows i hi).1) ?_ hTotals
  intro i hi j hj
  have hiω := IsOrdinal.ω.transitive _ hN _ hi
  have hjω := IsOrdinal.ω.transitive _ hK _ hj
  rw [(hRows i hi).2 j hjω, hBase.2 i hiω, hWidthTerms j hj]
  have he := realBoxVolume_successor_of_prefix hn (hX i hi j hj) (hY i hi j hj)
    (range_subset_of_mem_function hA _ (value_mem_range hA hiω))
    (fun k hk ↦ (hLower i hi j hj k hk).symm)
    (fun k hk ↦ (hUpper i hi j hj k hk).symm)
  simpa only [hLastLower i hi j hj, hLastUpper i hi j hj] using he

end LO.FirstOrder.SetTheory
