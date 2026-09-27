module

public import Foundation.FirstOrder.SetTheory.TreeBranchDivergence
public import Foundation.FirstOrder.SetTheory.TreeSelectedLevels

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsSetTree.immediate_of_height_succ {R T x y : V} (h : IsSetTree R T)
    (hy : y ∈ T) (hxy : x ∈ treePredecessors R T y)
    (he : treeNodeHeight R T y = succ (treeNodeHeight R T x)) :
    IsImmediateTreeSuccessor R T x y := by
  refine ⟨(mem_treePredecessors.mp hxy).1, hy, hxy, ?_⟩
  rintro ⟨z, hz, hxz, hzy⟩
  have hlt := h.nodeHeight_mem hz hxz
  have hgt := h.nodeHeight_mem hy hzy
  rw [he] at hgt
  rcases mem_succ_iff.mp hgt with heq | hrev
  · rw [heq] at hlt
    exact mem_irrefl _ hlt
  · exact mem_asymm hlt hrev

/-- Limit separation and the unique root rule out a first disagreement at
height zero or at a limit height. No choice assumption is needed here. -/
theorem IsNormalTree.branch_divergence_successor {R T B C : V} (h : IsNormalTree R T)
    (hB : IsMaximalChainOn R T B) (hC : IsMaximalChainOn R T C) (hne : B ≠ C) :
    ∃ α x, x ∈ B ∧ ∃ y ∈ C, x ≠ y ∧ treeNodeHeight R T x = succ α ∧
      treePredecessors R T x = treePredecessors R T y := by
  classical
  obtain ⟨x, hx, y, hy, hxy, hp⟩ := hB.exists_first_divergence hC h.1 hne
  have hxT := hB.1.1 _ hx
  have hyT := hC.1.1 _ hy
  have hZero : treeNodeHeight R T x ≠ ∅ := by
    intro hz
    have hxP := (h.1.nodeHeight_zero_iff hxT).mp hz
    have hyP := hp.symm.trans hxP
    obtain ⟨r, _hr, _hrP, hUnique⟩ := h.2.1
    exact hxy ((hUnique x hxT hxP).trans (hUnique y hyT hyP).symm)
  have hLim : ¬ IsLimitOrdinal (treeNodeHeight R T x) :=
    fun hl ↦ hxy (h.limit_separation hxT hyT hl hp)
  have hs : ∃ α, treeNodeHeight R T x = succ α := by
    by_contra hn
    exact hLim ⟨(h.1.nodeHeight_spec hxT).1, hZero, hn⟩
  obtain ⟨α, hα⟩ := hs
  exact ⟨α, x, hx, y, hy, hxy, hα, hp⟩

/-- Distinct maximal branches of a normal tree first split at two distinct
immediate successors of the same node. -/
theorem IsNormalTree.exists_sibling_branch_divergence {R T B C : V}
    (h : IsNormalTree R T) (hB : IsMaximalChainOn R T B)
    (hC : IsMaximalChainOn R T C) (hne : B ≠ C) :
    ∃ p ∈ T, ∃ x ∈ B, ∃ y ∈ C, x ≠ y ∧
      IsImmediateTreeSuccessor R T p x ∧ IsImmediateTreeSuccessor R T p y ∧
      treePredecessors R T x = treePredecessors R T y := by
  obtain ⟨α, x, hx, y, hy, hxy, hxH, hp⟩ := h.branch_divergence_successor hB hC hne
  have hxT := hB.1.1 _ hx
  have hyT := hC.1.1 _ hy
  have hα : α ∈ treeNodeHeight R T x := hxH.symm ▸ mem_succ_self α
  obtain ⟨p, ⟨hpx, hpH⟩, _⟩ := h.1.existsUnique_predecessor_at_height hxT hα
  have hpy : p ∈ treePredecessors R T y := hp ▸ hpx
  have hxSucc : treeNodeHeight R T x = succ (treeNodeHeight R T p) := by rw [hpH, hxH]
  have hySucc : treeNodeHeight R T y = succ (treeNodeHeight R T p) :=
    (treeNodeHeight_eq_of_predecessors_eq hp).symm.trans hxSucc
  exact ⟨p, (mem_treePredecessors.mp hpx).1, x, hx, y, hy, hxy,
    h.1.immediate_of_height_succ hxT hpx hxSucc,
    h.1.immediate_of_height_succ hyT hpy hySucc, hp⟩

end LO.FirstOrder.SetTheory
