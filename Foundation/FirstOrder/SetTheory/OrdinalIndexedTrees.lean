module

public import Foundation.FirstOrder.SetTheory.TreeHeights

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A partial order on ordinals is a tree if predecessors are comparable and
every strict comparison advances the ordinal index. -/
theorem IsPartialOrderOn.isSetTree_of_ordinal_indices {S θ : V}
    (h : IsPartialOrderOn S θ) (hθ : IsOrdinal θ)
    (hAdvance : ∀ i ∈ θ, ∀ j ∈ θ, ⟨i,j⟩ₖ ∈ S → i ≠ j → i ∈ j)
    (hPred : ∀ k ∈ θ, IsChainOn S θ (treePredecessors S θ k)) : IsSetTree S θ := by
  refine ⟨h, ?_⟩
  intro k hk
  have hp := hPred k hk
  have hEq : treePredecessorOrder S θ k = IsOrdinal.memRelOn (treePredecessors S θ k) := by
    ext p
    constructor
    · intro hmem
      obtain ⟨i, hi, j, hj, rfl⟩ := mem_prod_iff.mp (mem_inter_iff.mp hmem).2
      have hs := kpair_mem_treePredecessorOrder.mp hmem
      exact IsOrdinal.kpair_mem_memRelOn_iff.mpr
        ⟨hi, hj, hAdvance i (hp.1 _ hi) j (hp.1 _ hj) hs.2.2.1 hs.2.2.2⟩
    · intro hmem
      obtain ⟨i, hi, j, hj, rfl⟩ := mem_prod_iff.mp (mem_sep_iff.mp hmem).1
      have hij := (IsOrdinal.kpair_mem_memRelOn_iff.mp hmem).2.2
      have hne : i ≠ j := fun he ↦ mem_irrefl j (he ▸ hij)
      refine kpair_mem_treePredecessorOrder.mpr ⟨hi, hj, ?_, hne⟩
      rcases hp.2 i hi j hj with hs | hs
      · exact hs
      · have hji := hAdvance j (hp.1 _ hj) i (hp.1 _ hi) hs (Ne.symm hne)
        exact (mem_irrefl j ((hθ.of_mem (hp.1 _ hj)).transitive _ hij _ hji)).elim
  rw [hEq]
  letI := hθ
  exact IsOrdinal.wellOrderOn_memRelOn_subset hp.1

end LO.FirstOrder.SetTheory
