module

public import Foundation.FirstOrder.SetTheory.RealBoxGridConstruction
public import Foundation.FirstOrder.SetTheory.RealFiniteZeroFamilySums
public import Foundation.FirstOrder.SetTheory.BooleanSubalgebra

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The constructed extension partition has an indexed sum on its actual
set of cells, with repeated empty cells removed. -/
theorem exists_realBoxExtensionIndexedPartition {n N a b t μ : V}
    (hn : n ∈ (ω : V)) (hN : N ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace n) (hb : b ∈ realCoordinateSpace n)
    (ht : t ∈ (reals : V) ^ (ω : V))
    (hLower : ∀ i ∈ N, realLE (t ‘ (0 : V)) (t ‘ i))
    (hIncreasing : ∀ i ∈ N, realLE (t ‘ i) (t ‘ (succ i)))
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes (succ n))
    (hMass : ∀ c ∈ realCoordinateSpace (succ n), ∀ d ∈ realCoordinateSpace (succ n),
      μ ‘ (realHalfOpenBox (succ n) c d) = realBoxVolume (succ n) c d) :
    ∃ H, H ⊆ realHalfOpenBoxes (succ n) ∧ IsFinite H ∧
      ⋃ˢ H = realHalfOpenBox (succ n)
        (functionAppend a n (t ‘ (0 : V))) (functionAppend b n (t ‘ N)) ∧
      (∀ C ∈ H, ∀ E ∈ H, C ≠ E → C ∩ E = ∅) ∧
      HasIndexedExtendedSum (μ ↾ H) H
        (realMul (realBoxVolume n a b) (realHalfOpenSideLength (t ‘ (0 : V)) (t ‘ N))) := by
  obtain ⟨D, hD, hLabels, hFinite, hUnion, hDisjoint, hPositions, s, p, hp, hTerms, hTotal⟩ :=
    exists_realBoxExtensionPartition hn hN ha hb ht hLower hIncreasing
  let H := D “ N
  have hHB : H ⊆ realHalfOpenBoxes (succ n) := image_subset_of_mem_function hD
  have hν : μ ↾ H ∈ (extendedNonnegativeReals : V) ^ H :=
    restrict_mem_function_of_mapsTo hμ hHB (fun C hC ↦
      range_subset_of_mem_function hμ _ (value_mem_range hμ (hHB C hC)))
  have hDI : ∀ i ∈ N, D ‘ i ∈ H := by
    intro i hi
    obtain ⟨y, _, hiy⟩ := exists_of_mem_function hD i (IsOrdinal.ω.transitive _ hN _ hi)
    exact (value_eq_of_kpair_mem hD hiy).symm ▸ mem_image_iff.mpr ⟨i, hi, hiy⟩
  have htv : ∀ i ∈ (ω : V), t ‘ i ∈ (reals : V) := fun i hi ↦
    range_subset_of_mem_function ht _ (value_mem_range ht hi)
  have hSum : HasIndexedExtendedSum (μ ↾ H) H (p ‘ N) := by
    refine real_finite_zero_family_indexed_sum hp hD hN ?_ hν ?_ ?_
    · intro i hi
      have hiω := IsOrdinal.ω.transitive _ hN _ hi
      rw [hTerms i hi]
      exact realBoxVolume_nonnegative (ω_succ_closed hn)
        (functionAppend_mem_function ha (htv i hiω))
        (functionAppend_mem_function hb (htv (succ i) (ω_succ_closed hiω)))
    · intro i hi
      have hiω := IsOrdinal.ω.transitive _ hN _ hi
      rw [restrict_value_eq_on_domain hμ hν (hDI i hi), hLabels i hiω,
        hMass _ (functionAppend_mem_function ha (htv i hiω))
          _ (functionAppend_mem_function hb (htv (succ i) (ω_succ_closed hiω))), hTerms i hi]
    · intro i hi j hj he
      by_cases hij : i = j
      · exact Or.inl hij
      · have hEmpty := hPositions i hi j hj hij
        rw [← he, inter_self] at hEmpty
        have hiω := IsOrdinal.ω.transitive _ hN _ hi
        rw [hLabels i hiω] at hEmpty
        exact Or.inr (Or.inl ((hTerms i hi).trans (realBoxVolume_empty hEmpty)))
  refine ⟨H, hHB, hFinite, hUnion, hDisjoint, ?_⟩
  rwa [hTotal] at hSum

end LO.FirstOrder.SetTheory
