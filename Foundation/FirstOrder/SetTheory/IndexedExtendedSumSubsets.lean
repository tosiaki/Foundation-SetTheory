module

public import Foundation.FirstOrder.SetTheory.IndexedExtendedSumTransport

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A subfamily with the same terms cannot have a larger nonnegative sum.
The families need not be finite and may contain infinite terms. -/
theorem HasIndexedExtendedSum.le_of_subset {a b I J s t : V}
    (hs : HasIndexedExtendedSum a I s) (ht : HasIndexedExtendedSum b J t)
    (hIJ : I ⊆ J) (hTerms : ∀ i ∈ I, a ‘ i = b ‘ i) :
    extendedNonnegativeRealLE s t := by
  have he : identity I ∈ J ^ I :=
    mem_function_of_mem_function_of_subset (identity_mem_function I) hIJ
  have hValues : ∀ i ∈ I, a ‘ i = b ‘ ((identity I) ‘ i) := by
    intro i hi
    have hId : (identity I) ‘ i = i := value_eq_of_kpair_mem
      (identity_mem_function I) (kpair_mem_identity_iff.mpr ⟨hi, rfl⟩)
    exact (hTerms i hi).trans (congrArg (fun z ↦ b ‘ z) hId).symm
  exact hs.le_of_injective_relabelling (a := a) (b := b) (I := I) (Y := J)
    (e := identity I) (s := s) (t := t) ht he (identity_injective I) hValues

end LO.FirstOrder.SetTheory
