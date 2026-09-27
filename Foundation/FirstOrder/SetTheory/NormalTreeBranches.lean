module

public import Foundation.FirstOrder.SetTheory.SuslinBranchCones

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsSuslinTree.exists_strict_extension {R T x : V} (h : IsSuslinTree R T)
    (hAC : HasChoice V) (hext : HasTreeLevelExtensions R T) (hx : x ∈ T) :
    ∃ y ∈ T, x ∈ treePredecessors R T y := by
  let α := treeNodeHeight R T x
  letI : IsOrdinal α := (h.1.nodeHeight_spec hx).1
  have hs : succ α ∈ hartogs (ω : V) :=
    (IsOrdinal.succ (α := α)).mem_hartogs_of_cardLE (hAC.succ_countable (h.nodeHeight_countable hx))
  obtain ⟨y, hy, hxy⟩ := hext x hx (succ α) (h.heightSpectrum_eq_hartogs.symm ▸ hs)
    (mem_succ_iff.mpr (Or.inl rfl))
  exact ⟨y, (mem_treeLevel.mp hy).1, hxy⟩

/-- In an extendible Suslin tree a maximal branch has no last node, even though
the branch itself is countable and need not be cofinal in the tree. -/
theorem IsMaximalChainOn.exists_higher_in_branch {R T B x : V}
    (hB : IsMaximalChainOn R T B) (hT : IsSuslinTree R T) (hAC : HasChoice V)
    (hext : HasTreeLevelExtensions R T) (hx : x ∈ B) :
    ∃ y ∈ B, x ∈ treePredecessors R T y := by
  classical
  by_contra hn
  have hBelow : ∀ y ∈ B, ⟨y,x⟩ₖ ∈ R := by
    intro y hy
    rcases hB.1.2 x hx y hy with hxy | hyx
    · by_cases he : x = y
      · simpa only [he] using hxy
      · exact (hn ⟨y, hy, mem_treePredecessors.mpr ⟨hB.1.1 _ hx, hxy, he⟩⟩).elim
    · exact hyx
  obtain ⟨z, hz, hxz⟩ := hT.exists_strict_extension hAC hext (hB.1.1 _ hx)
  have hzB : z ∈ B := hB.mem_of_comparable hT.1.1 hz (by
    intro y hy
    exact Or.inr (hT.1.1.2.2.2 y (hB.1.1 _ hy) x (hB.1.1 _ hx) z hz
      (hBelow y hy) (mem_treePredecessors.mp hxz).2.1))
  exact hn ⟨z, hzB, hxz⟩

end LO.FirstOrder.SetTheory
