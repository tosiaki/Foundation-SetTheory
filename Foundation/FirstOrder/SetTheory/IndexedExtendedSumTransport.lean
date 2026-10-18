module

public import Foundation.FirstOrder.SetTheory.IndexedExtendedSums

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Injective relabelling transports every finite subsum while keeping
its running-sum witness unchanged. No permutation of that witness is needed. -/
theorem IsFiniteIndexedExtendedSubsum.transport {a b I Y e s : V}
    (hs : IsFiniteIndexedExtendedSubsum a I s)
    (he : e ∈ Y ^ I) (hInj : Injective e)
    (hTerms : ∀ i ∈ I, a ‘ i = b ‘ (e ‘ i)) :
    IsFiniteIndexedExtendedSubsum b Y s := by
  obtain ⟨J, hJI, n, hn, f, hf, t, p, hp, ht, hsp⟩ := hs
  have hfI : f ∈ I ^ n := mem_function_of_mem_function_of_subset hf.mem_function hJI
  have hg : compose f e ∈ Y ^ n := compose_function hfI he
  have hgBij : Bijective (compose f e) n (range (compose f e)) :=
    ⟨mem_function_range_of_mem_function hg, compose_injective hf.injective hInj, rfl⟩
  refine ⟨range (compose f e), range_subset_of_mem_function hg,
    n, hn, compose f e, hgBij, t, p, hp, ?_, hsp⟩
  intro i hi
  rw [ht i hi, hTerms (f ‘ i)
    (range_subset_of_mem_function hfI _ (value_mem_range hfI hi)),
    value_compose_eq hfI he hi]

theorem finiteExtendedSubsums_subset_of_injective_relabelling {a b I Y e : V}
    (he : e ∈ Y ^ I) (hInj : Injective e)
    (hTerms : ∀ i ∈ I, a ‘ i = b ‘ (e ‘ i)) :
    finiteExtendedSubsums a I ⊆ finiteExtendedSubsums b Y := by
  intro s hs
  obtain ⟨hsE, hs⟩ := mem_finiteExtendedSubsums.mp hs
  exact mem_finiteExtendedSubsums.mpr ⟨hsE, hs.transport he hInj hTerms⟩

/-- Indexed extended sums cannot increase under an injective relabelling
into a larger family with the same terms. -/
theorem HasIndexedExtendedSum.le_of_injective_relabelling {a b I Y e s t : V}
    (hs : HasIndexedExtendedSum a I s) (ht : HasIndexedExtendedSum b Y t)
    (he : e ∈ Y ^ I) (hInj : Injective e)
    (hTerms : ∀ i ∈ I, a ‘ i = b ‘ (e ‘ i)) :
    extendedNonnegativeRealLE s t := by
  apply hs.2.2
  exact ⟨ht.2.1.1, fun x hx ↦ ht.2.1.2 x
    (finiteExtendedSubsums_subset_of_injective_relabelling he hInj hTerms x hx)⟩

end LO.FirstOrder.SetTheory
