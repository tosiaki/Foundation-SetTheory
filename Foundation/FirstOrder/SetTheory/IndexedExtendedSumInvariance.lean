module

public import Foundation.FirstOrder.SetTheory.IndexedExtendedSumTransport

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Bijective relabelling preserves the entire set of finite subsums,
not merely its supremum. -/
theorem finiteExtendedSubsums_eq_of_bijective_relabelling {a b I Y e : V}
    (he : Bijective e I Y) (hTerms : ∀ i ∈ I, a ‘ i = b ‘ (e ‘ i)) :
    finiteExtendedSubsums a I = finiteExtendedSubsums b Y := by
  apply subset_antisymm
  · exact finiteExtendedSubsums_subset_of_injective_relabelling he.mem_function he.injective hTerms
  · apply finiteExtendedSubsums_subset_of_injective_relabelling he.symm.mem_function he.symm.injective
    intro y hy
    have hi := range_subset_of_mem_function he.symm.mem_function _
      (value_mem_range he.symm.mem_function hy)
    have hInv : e ‘ ((inverse e) ‘ y) = y := by
      obtain ⟨i, _, hyi⟩ := exists_of_mem_function he.symm.mem_function y hy
      rw [value_eq_of_kpair_mem he.symm.mem_function hyi]
      exact value_eq_of_kpair_mem he.mem_function (kpair_mem_inverse_iff.mp hyi)
    simpa only [hInv] using (hTerms ((inverse e) ‘ y) hi).symm

theorem HasIndexedExtendedSum.eq_of_bijective_relabelling {a b I Y e s t : V}
    (hs : HasIndexedExtendedSum a I s) (ht : HasIndexedExtendedSum b Y t)
    (he : Bijective e I Y) (hTerms : ∀ i ∈ I, a ‘ i = b ‘ (e ‘ i)) : s = t := by
  have hSets := finiteExtendedSubsums_eq_of_bijective_relabelling he hTerms
  have hSup := hs.2
  rw [hSets] at hSup
  exact hSup.unique ht.2

/-- A sequential sum is bounded by the indexed sum of any bijective
relabelling of its terms. This is the direction needed for flattening. -/
theorem HasExtendedNonnegativeSum.le_relabelled_indexedSum {a b Y e s t : V}
    (hs : HasExtendedNonnegativeSum a s) (ht : HasIndexedExtendedSum b Y t)
    (he : Bijective e (ω : V) Y)
    (hTerms : ∀ i ∈ (ω : V), a ‘ i = b ‘ (e ‘ i)) :
    extendedNonnegativeRealLE s t := by
  obtain ⟨p, hp, hSup⟩ := hs
  obtain ⟨u, hu⟩ := exists_indexedExtendedSum hp.1
  have hsu : extendedNonnegativeRealLE s u :=
    (show HasExtendedNonnegativeSum a s from ⟨p, hp, hSup⟩).le_indexedExtendedSum hu
  rw [hu.eq_of_bijective_relabelling ht he hTerms] at hsu
  exact hsu

end LO.FirstOrder.SetTheory
