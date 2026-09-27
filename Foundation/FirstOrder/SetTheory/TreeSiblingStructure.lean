module

public import Foundation.FirstOrder.SetTheory.NormalSuccessorCardinality

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsSetTree.immediate_parent_unique {R T p q x : V} (h : IsSetTree R T)
    (hp : IsImmediateTreeSuccessor R T p x) (hq : IsImmediateTreeSuccessor R T q x) : p = q := by
  by_contra hn
  rcases (h.predecessors_chain hp.2.1).2 p hp.2.2.1 q hq.2.2.1 with hpq | hqp
  · exact hp.2.2.2 ⟨q, hq.1, mem_treePredecessors.mpr ⟨hp.1, hpq, hn⟩, hq.2.2.1⟩
  · exact hq.2.2.2 ⟨p, hp.1, mem_treePredecessors.mpr ⟨hq.1, hqp, Ne.symm hn⟩, hp.2.2.1⟩

theorem IsSetTree.predecessors_of_immediate {R T p x : V} (h : IsSetTree R T)
    (hp : IsImmediateTreeSuccessor R T p x) :
    treePredecessors R T x = treeClosedPredecessors R T p := by
  apply subset_antisymm
  · intro z hz
    have hzH := h.nodeHeight_mem hp.2.1 hz
    rw [h.height_succ_of_immediate hp] at hzH
    rcases mem_succ_iff.mp hzH with he | hlt
    · exact mem_insert.mpr (Or.inl (h.eq_of_height_eq_on_chain (h.predecessors_chain hp.2.1)
        hz hp.2.2.1 he))
    · exact mem_insert.mpr (Or.inr (h.predecessor_of_height_mem_on_chain
        (h.predecessors_chain hp.2.1) hz hp.2.2.1 hlt))
  · intro z hz
    rcases mem_insert.mp hz with he | hzP
    · exact he ▸ hp.2.2.1
    · exact h.predecessors_subset hp.2.1 hp.2.2.1 z hzP

theorem IsSetTree.siblings_predecessors_eq {R T p x y : V} (h : IsSetTree R T)
    (hx : IsImmediateTreeSuccessor R T p x) (hy : IsImmediateTreeSuccessor R T p y) :
    treePredecessors R T x = treePredecessors R T y :=
  (h.predecessors_of_immediate hx).trans (h.predecessors_of_immediate hy).symm

theorem IsSetTree.siblings_height_eq {R T p x y : V} (h : IsSetTree R T)
    (hx : IsImmediateTreeSuccessor R T p x) (hy : IsImmediateTreeSuccessor R T p y) :
    treeNodeHeight R T x = treeNodeHeight R T y :=
  (h.height_succ_of_immediate hx).trans (h.height_succ_of_immediate hy).symm

end LO.FirstOrder.SetTheory
