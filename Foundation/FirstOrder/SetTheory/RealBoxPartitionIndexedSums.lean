module

public import Foundation.FirstOrder.SetTheory.FiniteZeroFamilySums
public import Foundation.FirstOrder.SetTheory.RealBoxVolumeSumSequences

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A disjoint finite box enumeration gives an indexed volume sum on its set
of boxes. Any repeated empty boxes are automatically collapsed. -/
theorem IsRealBoxVolumeSumSequence.disjoint_family_indexed {n A B s p D N μ : V}
    (hs : IsRealBoxVolumeSumSequence n A B s p)
    (hn : n ∈ (ω : V)) (hN : N ∈ (ω : V))
    (hA : A ∈ realCoordinateSpace n ^ (ω : V))
    (hB : B ∈ realCoordinateSpace n ^ (ω : V))
    (hD : D ∈ realHalfOpenBoxes n ^ (ω : V))
    (hLabel : ∀ i ∈ N, D ‘ i = realHalfOpenBox n (A ‘ i) (B ‘ i))
    (hDisjoint : ∀ i ∈ N, ∀ j ∈ N, i ≠ j → D ‘ i ∩ D ‘ j = ∅)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ (D “ N))
    (hTerms : ∀ i ∈ N, μ ‘ (D ‘ i) = realBoxVolume n (A ‘ i) (B ‘ i)) :
    HasIndexedExtendedSum μ (D “ N) (p ‘ N) := by
  classical
  have hNonneg : ∀ i ∈ (ω : V), realLE realZero (s ‘ i) := by
    intro i hi
    rw [hs.2 i hi]
    exact realBoxVolume_nonnegative hn
      (range_subset_of_mem_function hA _ (value_mem_range hA hi))
      (range_subset_of_mem_function hB _ (value_mem_range hB hi))
  refine finite_zero_family_indexed_sum (hs.1.to_extended_partial hNonneg) hD hN hμ ?_ ?_
  · intro i hi
    exact (hs.2 i (IsOrdinal.ω.transitive _ hN _ hi)).trans (hTerms i hi).symm
  · intro i hi j hj he
    by_cases hij : i = j
    · exact Or.inl hij
    · have hEmpty := hDisjoint i hi j hj hij
      rw [← he, inter_self] at hEmpty
      right
      left
      rw [hs.2 i (IsOrdinal.ω.transitive _ hN _ hi)]
      exact realBoxVolume_empty ((hLabel i hi).symm.trans hEmpty)

end LO.FirstOrder.SetTheory
