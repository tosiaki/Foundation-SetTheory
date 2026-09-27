module

public import Foundation.FirstOrder.SetTheory.NormalTreeBranches
public import Foundation.FirstOrder.SetTheory.NormalBranchDivergence

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsSetTree.height_succ_of_immediate {R T x y : V} (h : IsSetTree R T)
    (hi : IsImmediateTreeSuccessor R T x y) :
    treeNodeHeight R T y = succ (treeNodeHeight R T x) := by
  let α := treeNodeHeight R T x
  let β := treeNodeHeight R T y
  letI : IsOrdinal α := (h.nodeHeight_spec hi.1).1
  letI : IsOrdinal β := (h.nodeHeight_spec hi.2.1).1
  letI : IsOrdinal (succ α) := IsOrdinal.succ
  have hlt : α ∈ β := h.nodeHeight_mem hi.2.1 hi.2.2.1
  rcases IsOrdinal.subset_iff.mp (IsOrdinal.succ_subset_of_mem hlt) with he | hm
  · exact he.symm
  · obtain ⟨z, ⟨hz, hzH⟩, _⟩ := h.existsUnique_predecessor_at_height hi.2.1 hm
    have hxzH : treeNodeHeight R T x ∈ treeNodeHeight R T z := by
      rw [hzH]
      exact mem_succ_self α
    have hxz := h.predecessor_of_height_mem_on_chain (h.predecessors_chain hi.2.1)
      hi.2.2.1 hz hxzH
    exact (hi.2.2.2 ⟨z, (mem_treePredecessors.mp hz).1, hxz, hz⟩).elim

theorem IsSetTree.immediateSuccessors_subset_level {R T x : V} (h : IsSetTree R T) :
    treeImmediateSuccessors R T x ⊆ treeLevel R T (succ (treeNodeHeight R T x)) := by
  intro y hy
  have hh := mem_treeImmediateSuccessors.mp hy
  exact mem_treeLevel.mpr ⟨hh.1, h.height_succ_of_immediate hh.2⟩

/-- Every successor set of a normal Suslin tree is countably infinite. -/
theorem IsSuslinTree.immediateSuccessors_cardEQ_omega {R T x : V}
    (h : IsSuslinTree R T) (hN : IsNormalTree R T) (hAC : HasChoice V) (hx : x ∈ T) :
    treeImmediateSuccessors R T x ≋ (ω : V) := by
  have hn : ¬ IsMaximalOn R T x := by
    intro hm
    obtain ⟨y, hy, hxy⟩ := h.exists_strict_extension hAC hN.2.2.2.2.1 hx
    have he := hm.2 y hy (mem_treePredecessors.mp hxy).2.1
    exact (mem_treePredecessors.mp hxy).2.2 he.symm
  exact ⟨(cardLE_of_subset h.1.immediateSuccessors_subset_level).trans (hN.countable_level _),
    hN.infinite_immediate_successors hx hn⟩

end LO.FirstOrder.SetTheory
