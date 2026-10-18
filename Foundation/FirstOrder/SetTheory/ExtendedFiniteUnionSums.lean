module

public import Foundation.FirstOrder.SetTheory.ExtendedFiniteZeroExtension

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Finite union sums are additive when all overlapping indices have zero
weight. Disjoint families and families sharing only an empty zero cell are
both covered by the same statement. -/
theorem finite_union_indexedExtendedSum {a b μ H K s t : V}
    (hs : HasIndexedExtendedSum a H s) (ht : HasIndexedExtendedSum b K t)
    (hH : IsFinite H) (hK : IsFinite K)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ (H ∪ K))
    (hLeft : ∀ i ∈ H, a ‘ i = μ ‘ i) (hRight : ∀ i ∈ K, b ‘ i = μ ‘ i)
    (hOverlap : ∀ i ∈ H, i ∈ K → μ ‘ i = realZero) :
    HasIndexedExtendedSum μ (H ∪ K) (extendedNonnegativeRealAdd s t) := by
  classical
  have hHI : H ⊆ H ∪ K := fun i hi ↦ mem_union_iff.mpr (Or.inl hi)
  have hKI : K ⊆ H ∪ K := fun i hi ↦ mem_union_iff.mpr (Or.inr hi)
  obtain ⟨ν, hν, hνTerms, hνZero⟩ := hs.exists_finite_zero_extension (hH.union hK) hHI
  obtain ⟨ρ, hρ, hρTerms, hρZero⟩ := ht.exists_finite_zero_extension (hH.union hK) hKI
  apply hν.finite_add hρ (hH.union hK) hμ
  intro i hi
  have hμi := range_subset_of_mem_function hμ _ (value_mem_range hμ hi)
  by_cases hiH : i ∈ H
  · by_cases hiK : i ∈ K
    · rw [hνTerms i hiH, hρTerms i hiK, hLeft i hiH, hRight i hiK,
        hOverlap i hiH hiK, extendedNonnegativeRealAdd_zero_right zero_mem_extendedNonnegativeReals]
    · rw [hνTerms i hiH, hLeft i hiH, hρZero i hi hiK,
        extendedNonnegativeRealAdd_zero_right hμi]
  · have hiK : i ∈ K := (mem_union_iff.mp hi).resolve_left hiH
    rw [hνZero i hi hiH, hρTerms i hiK, hRight i hiK,
      extendedNonnegativeRealAdd_comm zero_mem_extendedNonnegativeReals hμi,
      extendedNonnegativeRealAdd_zero_right hμi]

end LO.FirstOrder.SetTheory
