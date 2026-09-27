module

public import Foundation.FirstOrder.SetTheory.TreeSuccessorOrders
public import Foundation.FirstOrder.SetTheory.TreeSiblingStructure

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Compare branches at distinct successors of a common node. In a normal
tree the first-disagreement theorem ensures every distinct pair is comparable. -/
def BranchLexLT (R T L B C : V) : Prop :=
  ∃ p ∈ T, ∃ x ∈ B, ∃ y ∈ C, ⟨x,y⟩ₖ ∈ treeSuccessorOrder R T L p

instance BranchLexLT.definable : ℒₛₑₜ-relation₅[V] BranchLexLT := by
  unfold BranchLexLT
  definability

theorem HasRationalSuccessorLabels.branchLex_irrefl {R T L B : V}
    (hL : HasRationalSuccessorLabels R T L) (hT : IsSetTree R T)
    (hB : IsMaximalChainOn R T B) : ¬ BranchLexLT R T L B B := by
  rintro ⟨p, hp, x, hx, y, hy, hxy⟩
  have hs := kpair_mem_treeSuccessorOrder.mp hxy
  have hEq := hT.eq_of_height_eq_on_chain hB.1 hx hy
    (hT.siblings_height_eq (mem_treeImmediateSuccessors.mp hs.1).2
      (mem_treeImmediateSuccessors.mp hs.2.1).2)
  have hr := (hL.dense hp).1
  exact hr.irrefl hs.1 (hEq.symm ▸ hxy)

theorem HasRationalSuccessorLabels.branchLex_trans {R T L A B C : V}
    (hL : HasRationalSuccessorLabels R T L) (hT : IsSetTree R T)
    (hA : IsMaximalChainOn R T A) (hB : IsMaximalChainOn R T B)
    (hC : IsMaximalChainOn R T C)
    (hAB : BranchLexLT R T L A B) (hBC : BranchLexLT R T L B C) :
    BranchLexLT R T L A C := by
  obtain ⟨p, hp, x, hx, y, hy, hxy⟩ := hAB
  obtain ⟨q, hq, u, hu, v, hv, huv⟩ := hBC
  have hs := kpair_mem_treeSuccessorOrder.mp hxy
  have ht := kpair_mem_treeSuccessorOrder.mp huv
  have hxI := (mem_treeImmediateSuccessors.mp hs.1).2
  have hyI := (mem_treeImmediateSuccessors.mp hs.2.1).2
  have huI := (mem_treeImmediateSuccessors.mp ht.1).2
  have hvI := (mem_treeImmediateSuccessors.mp ht.2.1).2
  letI : IsOrdinal (treeNodeHeight R T y) := (hT.nodeHeight_spec hyI.2.1).1
  letI : IsOrdinal (treeNodeHeight R T u) := (hT.nodeHeight_spec huI.2.1).1
  rcases IsOrdinal.mem_trichotomy (treeNodeHeight R T y) (treeNodeHeight R T u) with hlt | he | hgt
  · have hyu := hT.predecessor_of_height_mem_on_chain hB.1 hy hu hlt
    have hyv : y ∈ treePredecessors R T v := (hT.siblings_predecessors_eq huI hvI) ▸ hyu
    have hyC := hC.downwardClosed hT |>.2 v hv y hyv
    exact ⟨p, hp, x, hx, y, hyC, hxy⟩
  · have hyu := hT.eq_of_height_eq_on_chain hB.1 hy hu he
    have hpu : IsImmediateTreeSuccessor R T p u := hyu ▸ hyI
    have hpq := hT.immediate_parent_unique hpu huI
    have huv' : ⟨y,v⟩ₖ ∈ treeSuccessorOrder R T L p := by
      rw [hyu, hpq]
      exact huv
    have hvS : v ∈ treeImmediateSuccessors R T p := (kpair_mem_treeSuccessorOrder.mp huv').2.1
    exact ⟨p, hp, x, hx, v, hv,
      (hL.dense hp).1.trans hs.1 hs.2.1 hvS hxy huv'⟩
  · have huy := hT.predecessor_of_height_mem_on_chain hB.1 hu hy hgt
    have hux : u ∈ treePredecessors R T x := (hT.siblings_predecessors_eq hxI hyI).symm ▸ huy
    have huA := hA.downwardClosed hT |>.2 x hx u hux
    exact ⟨q, hq, u, huA, v, hv, huv⟩

theorem HasRationalSuccessorLabels.branchLex_trichotomy {R T L B C : V}
    (hL : HasRationalSuccessorLabels R T L) (hN : IsNormalTree R T)
    (hB : IsMaximalChainOn R T B) (hC : IsMaximalChainOn R T C) :
    BranchLexLT R T L B C ∨ B = C ∨ BranchLexLT R T L C B := by
  by_cases he : B = C
  · exact Or.inr (Or.inl he)
  obtain ⟨p, hp, x, hx, y, hy, hxy, hxI, hyI, _⟩ :=
    hN.exists_sibling_branch_divergence hB hC he
  have hxS : x ∈ treeImmediateSuccessors R T p := mem_treeImmediateSuccessors.mpr ⟨hxI.2.1, hxI⟩
  have hyS : y ∈ treeImmediateSuccessors R T p := mem_treeImmediateSuccessors.mpr ⟨hyI.2.1, hyI⟩
  rcases (hL.dense hp).1.trichotomy hxS hyS with hr | heq | hr
  · exact Or.inl ⟨p, hp, x, hx, y, hy, hr⟩
  · exact (hxy heq).elim
  · exact Or.inr (Or.inr ⟨p, hp, y, hy, x, hx, hr⟩)

noncomputable def treeBranchOrder (R T L : V) : V :=
  {p ∈ treeBranches R T ×ˢ treeBranches R T; BranchLexLT R T L (kpair.π₁ p) (kpair.π₂ p)}

@[simp] theorem kpair_mem_treeBranchOrder {R T L B C : V} :
    ⟨B,C⟩ₖ ∈ treeBranchOrder R T L ↔
      B ∈ treeBranches R T ∧ C ∈ treeBranches R T ∧ BranchLexLT R T L B C := by
  simp only [treeBranchOrder, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  tauto

instance treeBranchOrder.definable : ℒₛₑₜ-function₃[V] treeBranchOrder := by
  have hd : ℒₛₑₜ-relation₄[V] (fun S R T L ↦ ∀ p, p ∈ S ↔
    p ∈ treeBranches R T ×ˢ treeBranches R T ∧ BranchLexLT R T L (kpair.π₁ p) (kpair.π₂ p)) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = treeBranchOrder (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, treeBranchOrder, mem_sep_iff]

theorem HasRationalSuccessorLabels.branchOrder_isStrictLinearOrder {R T L : V}
    (hL : HasRationalSuccessorLabels R T L) (hN : IsNormalTree R T) :
    IsStrictLinearOrderOn (treeBranchOrder R T L) (treeBranches R T) := by
  refine ⟨sep_subset, ?_, ?_, ?_⟩
  · intro B hB hBB
    exact hL.branchLex_irrefl hN.1 (mem_treeBranches.mp hB) (kpair_mem_treeBranchOrder.mp hBB).2.2
  · intro A hA B hB C hC hAB hBC
    exact kpair_mem_treeBranchOrder.mpr ⟨hA, hC,
      hL.branchLex_trans hN.1 (mem_treeBranches.mp hA) (mem_treeBranches.mp hB)
        (mem_treeBranches.mp hC) (kpair_mem_treeBranchOrder.mp hAB).2.2
        (kpair_mem_treeBranchOrder.mp hBC).2.2⟩
  · intro B hB C hC
    rcases hL.branchLex_trichotomy hN (mem_treeBranches.mp hB) (mem_treeBranches.mp hC) with h | h | h
    · exact Or.inl (kpair_mem_treeBranchOrder.mpr ⟨hB, hC, h⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (kpair_mem_treeBranchOrder.mpr ⟨hC, hB, h⟩))

end LO.FirstOrder.SetTheory
