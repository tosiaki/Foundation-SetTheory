module

public import Foundation.FirstOrder.SetTheory.ExtendedFiniteIndexedAddition

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Pointwise comparison on a finite index set compares its indexed sums,
including sums with infinite terms. -/
theorem HasIndexedExtendedSum.finite_mono {μ ν I s t : V}
    (hs : HasIndexedExtendedSum μ I s) (ht : HasIndexedExtendedSum ν I t)
    (hI : IsFinite I)
    (hTerms : ∀ i ∈ I, extendedNonnegativeRealLE (μ ‘ i) (ν ‘ i)) :
    extendedNonnegativeRealLE s t := by
  obtain ⟨N, hN, hCard⟩ := hI
  obtain ⟨e, he⟩ := hCard.symm.exists_bijective
  obtain ⟨a, p, hp, hav, _, hps⟩ :=
    exists_extendedFiniteSumSequence_of_bijective hN he hs.1
  obtain ⟨b, q, hq, hbv, _, hqt⟩ :=
    exists_extendedFiniteSumSequence_of_bijective hN he ht.1
  have hBound : extendedNonnegativeRealLE (p ‘ N) (q ‘ N) := by
    apply hp.prefix_mono hq hN
    intro i hi
    rw [hav i hi, hbv i hi]
    exact hTerms _
      (range_subset_of_mem_function he.mem_function _ (value_mem_range he.mem_function hi))
  rwa [hps.unique hs, hqt.unique ht] at hBound

end LO.FirstOrder.SetTheory
