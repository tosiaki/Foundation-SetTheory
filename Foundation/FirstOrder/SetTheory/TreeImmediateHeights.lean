module

public import Foundation.FirstOrder.SetTheory.TreeHeights

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Within a chain, height comparison recovers strict predecessor comparison. -/
theorem IsSetTree.predecessor_of_height_mem_on_chain {R T C x y : V} (h : IsSetTree R T)
    (hC : IsChainOn R T C) (hx : x ∈ C) (hy : y ∈ C)
    (hlt : treeNodeHeight R T x ∈ treeNodeHeight R T y) : x ∈ treePredecessors R T y := by
  have hn : x ≠ y := by
    intro he
    subst y
    exact mem_irrefl _ hlt
  rcases hC.2 x hx y hy with hr | hr
  · exact mem_treePredecessors.mpr ⟨hC.1 _ hx,hr,hn⟩
  · exact (mem_asymm hlt (h.nodeHeight_mem (hC.1 _ hx)
      (mem_treePredecessors.mpr ⟨hC.1 _ hy,hr,hn.symm⟩))).elim

/-- A node with an immediate predecessor cannot have limit height. -/
theorem IsSetTree.not_limitHeight_of_immediate {R T x y : V} (h : IsSetTree R T)
    (hi : IsImmediateTreeSuccessor R T x y) : ¬ IsLimitOrdinal (treeNodeHeight R T y) := by
  intro hl
  have hxP := hi.2.2.1
  have hlt := h.nodeHeight_mem hi.2.1 hxP
  have hs := hl.succ_mem hlt
  obtain ⟨z,⟨hzP,hzHeight⟩,_⟩ := h.existsUnique_predecessor_at_height hi.2.1 hs
  have hxzHeight : treeNodeHeight R T x ∈ treeNodeHeight R T z := by
    rw [hzHeight]
    exact mem_succ_self _
  have hxz := h.predecessor_of_height_mem_on_chain (h.predecessors_chain hi.2.1)
    hxP hzP hxzHeight
  exact hi.2.2.2 ⟨z,(mem_treePredecessors.mp hzP).1,hxz,hzP⟩

theorem treeNodeHeight_eq_of_predecessors_eq {R T x y : V}
    (he : treePredecessors R T x = treePredecessors R T y) :
    treeNodeHeight R T x = treeNodeHeight R T y := by
  simp only [treeNodeHeight,treePredecessorOrder,he]

end LO.FirstOrder.SetTheory
