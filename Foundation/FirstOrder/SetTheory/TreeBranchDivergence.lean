module

public import Foundation.FirstOrder.SetTheory.TreeBranches
public import Foundation.FirstOrder.SetTheory.TreeImmediateHeights

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsSetTree.eq_of_height_eq_on_chain {R T C x y : V} (h : IsSetTree R T)
    (hC : IsChainOn R T C) (hx : x ∈ C) (hy : y ∈ C)
    (he : treeNodeHeight R T x = treeNodeHeight R T y) : x = y := by
  by_contra hn
  rcases hC.2 x hx y hy with hxy | hyx
  · have hm := h.nodeHeight_mem (hC.1 _ hy) (mem_treePredecessors.mpr ⟨hC.1 _ hx, hxy, hn⟩)
    rw [he] at hm
    exact mem_irrefl _ hm
  · have hm := h.nodeHeight_mem (hC.1 _ hx) (mem_treePredecessors.mpr ⟨hC.1 _ hy, hyx, Ne.symm hn⟩)
    rw [he] at hm
    exact mem_irrefl _ hm

theorem IsMaximalChainOn.exists_incomparable_node {R T C x : V}
    (h : IsMaximalChainOn R T C) (hT : IsPartialOrderOn R T)
    (hx : x ∈ T) (hn : x ∉ C) : ∃ y ∈ C, ⟨x,y⟩ₖ ∉ R ∧ ⟨y,x⟩ₖ ∉ R := by
  classical
  by_contra hh
  apply hn
  apply h.mem_of_comparable hT hx
  intro y hy
  by_cases hxy : ⟨x,y⟩ₖ ∈ R
  · exact Or.inl hxy
  · right
    by_contra hyx
    exact hh ⟨y, hy, hxy, hyx⟩

/-- If a branch contains every predecessor of a missing node, it has a different
node at the same height. In particular, branches cannot first diverge by stopping. -/
theorem IsMaximalChainOn.exists_at_first_missing_height {R T C x : V}
    (h : IsMaximalChainOn R T C) (hT : IsSetTree R T) (hx : x ∈ T)
    (hn : x ∉ C) (hPred : treePredecessors R T x ⊆ C) :
    ∃ y ∈ C, y ≠ x ∧ treeNodeHeight R T y = treeNodeHeight R T x := by
  obtain ⟨y, hy, hxy, hyx⟩ := h.exists_incomparable_node hT.1 hx hn
  letI : IsOrdinal (treeNodeHeight R T x) := (hT.nodeHeight_spec hx).1
  letI : IsOrdinal (treeNodeHeight R T y) := (hT.nodeHeight_spec (h.1.1 _ hy)).1
  rcases IsOrdinal.mem_trichotomy (treeNodeHeight R T y) (treeNodeHeight R T x) with hlt | he | hgt
  · obtain ⟨z, ⟨hz, hzH⟩, _⟩ := hT.existsUnique_predecessor_at_height hx hlt
    have hzy := hT.eq_of_height_eq_on_chain h.1 (hPred _ hz) hy hzH
    exact (hyx (hzy ▸ (mem_treePredecessors.mp hz).2.1)).elim
  · exact ⟨y, hy, fun heq ↦ hn (heq ▸ hy), he⟩
  · obtain ⟨z, ⟨hz, hzH⟩, _⟩ := hT.existsUnique_predecessor_at_height (h.1.1 _ hy) hgt
    have hzC := h.downwardClosed hT |>.2 y hy z hz
    exact ⟨z, hzC, fun heq ↦ hn (heq ▸ hzC), hzH⟩

theorem IsSetTree.predecessors_eq_of_branch_height_eq {R T C x y : V}
    (hT : IsSetTree R T) (hC : IsMaximalChainOn R T C) (hx : x ∈ T) (hy : y ∈ C)
    (hPred : treePredecessors R T x ⊆ C)
    (he : treeNodeHeight R T y = treeNodeHeight R T x) :
    treePredecessors R T x = treePredecessors R T y := by
  apply subset_antisymm
  · intro z hz
    have hlt := hT.nodeHeight_mem hx hz
    rw [← he] at hlt
    exact hT.predecessor_of_height_mem_on_chain hC.1 (hPred _ hz) hy hlt
  · intro z hz
    have hzC := hC.downwardClosed hT |>.2 y hy z hz
    have hlt := hT.nodeHeight_mem (hC.1.1 _ hy) hz
    rw [he] at hlt
    obtain ⟨w, ⟨hw, hwH⟩, _⟩ := hT.existsUnique_predecessor_at_height hx hlt
    have hwz := hT.eq_of_height_eq_on_chain hC.1 (hPred _ hw) hzC hwH
    exact hwz ▸ hw

/-- Distinct branches have a first disagreement: distinct nodes with precisely
the same predecessor set. This is the starting point for lexicographic order. -/
theorem IsMaximalChainOn.exists_first_divergence {R T B C : V}
    (hB : IsMaximalChainOn R T B) (hC : IsMaximalChainOn R T C)
    (hT : IsSetTree R T) (hne : B ≠ C) :
    ∃ x ∈ B, ∃ y ∈ C, x ≠ y ∧
      treePredecessors R T x = treePredecessors R T y := by
  classical
  let E := B \ C
  have hEB : E ⊆ B := fun _ hx ↦ (mem_sdiff_iff.mp hx).1
  have hEn : E ≠ ∅ := by
    obtain ⟨x, hx, y, hy, hxy, hyx⟩ := hB.exists_incompatible hC hT.1 hne
    have hxC : x ∉ C := by
      intro hxC
      exact (hC.1.2 x hxC y hy).elim hxy hyx
    exact ne_empty_iff_isNonempty.mpr ⟨x, mem_sdiff_iff.mpr ⟨hx, hxC⟩⟩
  obtain ⟨x, hxE, hLeast⟩ := (hT.chain_wellOrder hB.1).2 E hEB hEn
  have hxB := (mem_sdiff_iff.mp hxE).1
  have hxC := (mem_sdiff_iff.mp hxE).2
  have hPred : treePredecessors R T x ⊆ C := by
    intro z hz
    have hzB := hB.downwardClosed hT |>.2 x hxB z hz
    by_contra hzC
    have hzE : z ∈ E := mem_sdiff_iff.mpr ⟨hzB, hzC⟩
    have hz' := mem_treePredecessors.mp hz
    rcases hLeast z hzE with he | hr
    · exact hz'.2.2 he
    · exact hz'.2.2 (hT.1.2.2.1 z hz'.1 x (hB.1.1 _ hxB) hz'.2.1
        ((kpair_mem_treeChainOrder hB.1.1).mp hr).2.2.1)
  obtain ⟨y, hy, hyx, he⟩ := hC.exists_at_first_missing_height hT (hB.1.1 _ hxB) hxC hPred
  exact ⟨x, hxB, y, hy, Ne.symm hyx,
    hT.predecessors_eq_of_branch_height_eq hC (hB.1.1 _ hxB) hy hPred he⟩

end LO.FirstOrder.SetTheory
