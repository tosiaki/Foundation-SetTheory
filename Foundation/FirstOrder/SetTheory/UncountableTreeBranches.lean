module

public import Foundation.FirstOrder.SetTheory.KurepaObjects
public import Foundation.FirstOrder.SetTheory.TreeSuslinCriterion

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Countable levels force every uncountable maximal chain to meet each countable height. -/
theorem IsMaximalChainOn.meets_countable_height {R T B α : V}
    (hB : IsMaximalChainOn R T B) (hT : IsSetTree R T)
    (hL : HasCountableTreeLevels R T) (hAC : HasChoice V)
    (hUn : ¬ B ≤# (ω : V)) (hα : α ∈ hartogs (ω : V)) :
    ∃ x ∈ B, treeNodeHeight R T x = α := by
  have hκ := hartogs_isCardinal (ω : V)
  letI := hκ.1.of_mem hα
  have hω : (ω : V) ∈ hartogs (ω : V) :=
    (hartogs_least_cardinal_above_of_isCardinal isCardinal_ω).2.1
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset hκ (hκ.1.transitive _ hω)
  have hHigh : ∃ y ∈ B, ¬ treeNodeHeight R T y ⊆ α := by
    by_contra hn
    apply hUn
    apply hL.countable_of_bounded_height_range hAC hB.1.1
      (cardLE_of_mem_hartogs (hl.succ_mem hα))
    intro y hy
    letI := (hT.nodeHeight_spec (hB.1.1 y hy)).1
    have hs : treeNodeHeight R T y ⊆ α := by
      by_contra hh
      exact hn ⟨y, hy, hh⟩
    exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp hs)
  obtain ⟨y, hy, hn⟩ := hHigh
  letI := (hT.nodeHeight_spec (hB.1.1 y hy)).1
  have hm : α ∈ treeNodeHeight R T y := by
    have hs := (IsOrdinal.subset_or_supset (α := α) (β := treeNodeHeight R T y)).resolve_right hn
    exact IsOrdinal.mem_iff_subset_and_not_subset.mpr ⟨hs, hn⟩
  obtain ⟨x, hx, _⟩ := hT.existsUnique_predecessor_at_height (hB.1.1 y hy) hm
  exact ⟨x, (hB.downwardClosed hT).2 y hy x hx.1, hx.2⟩

/-- Below a branch node, the branch is exactly its predecessor set. -/
theorem IsMaximalChainOn.trace_below_node {R T B X y : V}
    (hB : IsMaximalChainOn R T B) (hT : IsSetTree R T) (hy : y ∈ B)
    (hX : ∀ x ∈ X, treeNodeHeight R T x ∈ treeNodeHeight R T y) :
    B ∩ X = treePredecessors R T y ∩ X := by
  apply mem_ext_iff.mpr
  intro x
  constructor
  · intro hx
    obtain ⟨hxB, hxX⟩ := mem_inter_iff.mp hx
    have hn : x ≠ y := by
      intro he
      subst x
      exact mem_irrefl _ (hX y hxX)
    have hr : ⟨x,y⟩ₖ ∈ R := by
      rcases hB.1.2 x hxB y hy with hr | hr
      · exact hr
      · have hh := hT.nodeHeight_mem (hB.1.1 x hxB)
          (mem_treePredecessors.mpr ⟨hB.1.1 y hy, hr, hn.symm⟩)
        have ho := (hT.nodeHeight_spec (hB.1.1 y hy)).1
        exact (mem_irrefl _ (ho.transitive _ (hX x hxX) _ hh)).elim
    exact mem_inter_iff.mpr ⟨mem_treePredecessors.mpr ⟨hB.1.1 x hxB, hr, hn⟩, hxX⟩
  · intro hx
    obtain ⟨hxP, hxX⟩ := mem_inter_iff.mp hx
    exact mem_inter_iff.mpr ⟨(hB.downwardClosed hT).2 y hy x hxP, hxX⟩

end LO.FirstOrder.SetTheory
