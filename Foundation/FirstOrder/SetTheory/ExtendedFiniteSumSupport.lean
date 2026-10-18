module

public import Foundation.FirstOrder.SetTheory.ExtendedFiniteZeroExtension

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Finite families with the same nonzero support have the same indexed sum.
Their values agree on common indices, and indices appearing in only one
family have weight zero. Infinite weights are allowed. -/
theorem HasIndexedExtendedSum.eq_of_finite_support_congr {a b H K s t : V}
    (hs : HasIndexedExtendedSum a H s) (ht : HasIndexedExtendedSum b K t)
    (hH : IsFinite H) (hK : IsFinite K)
    (hCommon : ∀ i ∈ H, i ∈ K → a ‘ i = b ‘ i)
    (hLeftZero : ∀ i ∈ H, i ∉ K → a ‘ i = realZero)
    (hRightZero : ∀ i ∈ K, i ∉ H → b ‘ i = realZero) : s = t := by
  classical
  have hHI : H ⊆ H ∪ K := fun i hi ↦ mem_union_iff.mpr (Or.inl hi)
  have hKI : K ⊆ H ∪ K := fun i hi ↦ mem_union_iff.mpr (Or.inr hi)
  obtain ⟨ν, hν, hνTerms, hνZero⟩ := hs.exists_finite_zero_extension (hH.union hK) hHI
  obtain ⟨ρ, hρ, hρTerms, hρZero⟩ := ht.exists_finite_zero_extension (hH.union hK) hKI
  have hValues : ∀ i ∈ H ∪ K, ν ‘ i = ρ ‘ i := by
    intro i hi
    by_cases hiH : i ∈ H
    · by_cases hiK : i ∈ K
      · rw [hνTerms i hiH, hρTerms i hiK]
        exact hCommon i hiH hiK
      · rw [hνTerms i hiH, hLeftZero i hiH hiK, hρZero i hi hiK]
    · have hiK : i ∈ K := (mem_union_iff.mp hi).resolve_left hiH
      rw [hνZero i hi hiH, hρTerms i hiK, hRightZero i hiK hiH]
  have hEq : ν = ρ := by
    apply function_ext hν.1 hρ.1
    intro i hi y _ hiy
    obtain ⟨z, _, hiz⟩ := exists_of_mem_function hρ.1 i hi
    have he : z = y := (value_eq_of_kpair_mem hρ.1 hiz).symm.trans
      ((hValues i hi).symm.trans (value_eq_of_kpair_mem hν.1 hiy))
    exact he ▸ hiz
  rw [hEq] at hν
  exact hν.unique hρ

/-- Transfer an indexed sum between finite families differing only at
zero-weight indices. This covers adding or removing zero terms uniformly. -/
theorem HasIndexedExtendedSum.finite_support_congr {a b H K s : V}
    (hs : HasIndexedExtendedSum a H s) (hH : IsFinite H) (hK : IsFinite K)
    (hb : b ∈ (extendedNonnegativeReals : V) ^ K)
    (hCommon : ∀ i ∈ H, i ∈ K → a ‘ i = b ‘ i)
    (hLeftZero : ∀ i ∈ H, i ∉ K → a ‘ i = realZero)
    (hRightZero : ∀ i ∈ K, i ∉ H → b ‘ i = realZero) :
    HasIndexedExtendedSum b K s := by
  obtain ⟨t, ht⟩ := exists_indexedExtendedSum hb
  exact (hs.eq_of_finite_support_congr ht hH hK hCommon hLeftZero hRightZero).symm ▸ ht

end LO.FirstOrder.SetTheory
