module

public import Foundation.FirstOrder.SetTheory.ExtendedFiniteRowSums
public import Foundation.FirstOrder.SetTheory.RealBoxVolumeSumSequences
public import Foundation.FirstOrder.SetTheory.RealFiniteIndexedSums

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Volume-preserving refinements of finitely many disjoint boxes preserve
the total when assembled. A repeated empty cell contributes only once. -/
theorem realBox_refinement_rows_indexed {n N A B a p R μ : V}
    (hn : n ∈ (ω : V)) (hN : N ∈ (ω : V))
    (hA : A ∈ realCoordinateSpace n ^ (ω : V))
    (hB : B ∈ realCoordinateSpace n ^ (ω : V))
    (hSum : IsRealBoxVolumeSumSequence n A B a p)
    (hR : R ∈ (℘ (realHalfOpenBoxes n)) ^ (ω : V))
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n)
    (hEmpty : μ ‘ (∅ : V) = realZero)
    (hFinite : ∀ i ∈ N, IsFinite (R ‘ i))
    (hCover : ∀ i ∈ N, ⋃ˢ (R ‘ i) = realHalfOpenBox n (A ‘ i) (B ‘ i))
    (hParents : ∀ i ∈ N, ∀ j ∈ N, i ≠ j →
      realHalfOpenBox n (A ‘ i) (B ‘ i) ∩ realHalfOpenBox n (A ‘ j) (B ‘ j) = ∅)
    (hRowSums : ∀ i ∈ N, HasIndexedExtendedSum (μ ↾ (R ‘ i)) (R ‘ i)
      (realBoxVolume n (A ‘ i) (B ‘ i))) :
    HasIndexedExtendedSum (μ ↾ (⋃ˢ (R “ N))) (⋃ˢ (R “ N)) (p ‘ N) := by
  have hNonneg : ∀ i ∈ (ω : V), realLE realZero (a ‘ i) := by
    intro i hi
    rw [hSum.2 i hi]
    exact realBoxVolume_nonnegative hn
      (range_subset_of_mem_function hA _ (value_mem_range hA hi))
      (range_subset_of_mem_function hB _ (value_mem_range hB hi))
  refine finite_rows_indexedExtendedSum hR hμ (hSum.1.to_extended_partial hNonneg)
    hN hFinite ?_ ?_
  · intro i hi
    rw [hSum.2 i (IsOrdinal.ω.transitive _ hN _ hi)]
    exact hRowSums i hi
  · intro i hi j hj hij D hDi hDj
    have hDEmpty : D = ∅ := by
      ext x
      constructor
      · intro hx
        have hxi := mem_sUnion_iff.mpr ⟨D, hDi, hx⟩
        have hxj := mem_sUnion_iff.mpr ⟨D, hDj, hx⟩
        rw [hCover i hi] at hxi
        rw [hCover j hj] at hxj
        have hbad := mem_inter_iff.mpr ⟨hxi, hxj⟩
        rw [hParents i hi j hj hij] at hbad
        exact False.elim (not_mem_empty hbad)
      · intro hx
        exact False.elim (not_mem_empty hx)
    rw [hDEmpty, hEmpty]

end LO.FirstOrder.SetTheory
