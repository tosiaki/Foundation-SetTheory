module

public import Foundation.FirstOrder.SetTheory.RealBoxSlabPartitions
public import Foundation.FirstOrder.SetTheory.RealFiniteZeroFamilySums
public import Foundation.FirstOrder.SetTheory.BooleanSubalgebra

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Slab partitions satisfy set-indexed volume additivity, with empty
repetitions removed, in the form needed by the semiring-extension interface. -/
theorem exists_realBoxSlabIndexedPartition {n N a b U L k μ : V}
    (hn : n ∈ (ω : V)) (hN : N ∈ (ω : V)) (hk : k ∈ n)
    (ha : a ∈ realCoordinateSpace n)
    (hU : U ∈ realCoordinateSpace n ^ (ω : V))
    (hL : L ∈ realCoordinateSpace n ^ (ω : V))
    (hStart : (U ‘ (0 : V)) ‘ k = a ‘ k)
    (hAt : ∀ m ∈ (ω : V), (U ‘ m) ‘ k = (L ‘ m) ‘ k)
    (hFixedU : ∀ m ∈ (ω : V), ∀ i ∈ n, i ≠ k → (U ‘ m) ‘ i = b ‘ i)
    (hFixedL : ∀ m ∈ (ω : V), ∀ i ∈ n, i ≠ k → (L ‘ m) ‘ i = a ‘ i)
    (hLower : ∀ m ∈ N, realLE (a ‘ k) ((U ‘ m) ‘ k))
    (hIncreasing : ∀ m ∈ N, realLE ((U ‘ m) ‘ k) ((U ‘ (succ m)) ‘ k))
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n)
    (hMass : ∀ c ∈ realCoordinateSpace n, ∀ d ∈ realCoordinateSpace n,
      μ ‘ (realHalfOpenBox n c d) = realBoxVolume n c d) :
    ∃ H, H ⊆ realHalfOpenBoxes n ∧ IsFinite H ∧
      ⋃ˢ H = realHalfOpenBox n a (U ‘ N) ∧
      (∀ D ∈ H, ∀ E ∈ H, D ≠ E → D ∩ E = ∅) ∧
      HasIndexedExtendedSum (μ ↾ H) H (realBoxVolume n a (U ‘ N)) := by
  obtain ⟨D, hD, hDv, hFinite, hUnion, hDisjoint, hPositions, s, p, hp, hsv, hEnd⟩ :=
    exists_realBoxSlabPartition hn hN hk ha hU hL hStart hAt hFixedU hFixedL hLower hIncreasing
  let H := D “ N
  have hHB : H ⊆ realHalfOpenBoxes n := image_subset_of_mem_function hD
  have hν : μ ↾ H ∈ (extendedNonnegativeReals : V) ^ H :=
    restrict_mem_function_of_mapsTo hμ hHB (fun C hC ↦
      range_subset_of_mem_function hμ _ (value_mem_range hμ (hHB C hC)))
  have hDI : ∀ i ∈ N, D ‘ i ∈ H := by
    intro i hi
    obtain ⟨y, _, hiy⟩ := exists_of_mem_function hD i (IsOrdinal.ω.transitive _ hN _ hi)
    exact (value_eq_of_kpair_mem hD hiy).symm ▸ mem_image_iff.mpr ⟨i, hi, hiy⟩
  have hUv : ∀ i ∈ (ω : V), U ‘ i ∈ realCoordinateSpace n := fun i hi ↦
    range_subset_of_mem_function hU _ (value_mem_range hU hi)
  have hLv : ∀ i ∈ (ω : V), L ‘ i ∈ realCoordinateSpace n := fun i hi ↦
    range_subset_of_mem_function hL _ (value_mem_range hL hi)
  have hSum : HasIndexedExtendedSum (μ ↾ H) H (p ‘ N) := by
    refine real_finite_zero_family_indexed_sum hp hD hN ?_ hν ?_ ?_
    · intro i hi
      have hiω := IsOrdinal.ω.transitive _ hN _ hi
      rw [hsv i hi]
      exact realBoxVolume_nonnegative hn (hLv i hiω) (hUv (succ i) (ω_succ_closed hiω))
    · intro i hi
      have hiω := IsOrdinal.ω.transitive _ hN _ hi
      rw [restrict_value_eq_on_domain hμ hν (hDI i hi), hDv i hiω,
        hMass _ (hLv i hiω) _ (hUv (succ i) (ω_succ_closed hiω)), hsv i hi]
    · intro i hi j hj he
      by_cases hij : i = j
      · exact Or.inl hij
      · have hEmpty := hPositions i hi j hj hij
        rw [← he, inter_self] at hEmpty
        have hiω := IsOrdinal.ω.transitive _ hN _ hi
        rw [hDv i hiω] at hEmpty
        exact Or.inr (Or.inl ((hsv i hi).trans (realBoxVolume_empty hEmpty)))
  refine ⟨H, hHB, hFinite, hUnion, hDisjoint, ?_⟩
  rwa [hEnd] at hSum

end LO.FirstOrder.SetTheory
