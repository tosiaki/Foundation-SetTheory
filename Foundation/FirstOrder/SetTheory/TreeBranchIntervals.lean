module

public import Foundation.FirstOrder.SetTheory.TreeBranchLexicographic

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- An intermediate sibling gives a whole branch cone inside an interval. -/
theorem HasRationalSuccessorLabels.cone_between {R T L B C : V}
    (hL : HasRationalSuccessorLabels R T L) (hT : IsSetTree R T)
    (hAC : HasChoice V) (hB : B ∈ treeBranches R T) (hC : C ∈ treeBranches R T)
    (hBC : BranchLexLT R T L B C) :
    ∃ x ∈ T, IsNonempty (treeBranchCone R T x) ∧
      treeBranchCone R T x ⊆ orderOpenInterval (treeBranchOrder R T L) (treeBranches R T) B C := by
  obtain ⟨p, hp, u, hu, v, hv, huv⟩ := hBC
  have hs := kpair_mem_treeSuccessorOrder.mp huv
  obtain ⟨x, hx, hux, hxv⟩ := (hL.dense hp).2 u hs.1 v hs.2.1 huv
  have hxT := (mem_treeImmediateSuccessors.mp hx).1
  refine ⟨x, hxT, hT.branchCone_nonempty hAC hxT, ?_⟩
  intro D hD
  have hd := mem_treeBranchCone.mp hD
  have hdB := mem_treeBranches.mpr hd.1
  exact mem_orderOpenInterval.mpr ⟨hdB,
    kpair_mem_treeBranchOrder.mpr ⟨hB, hdB, p, hp, u, hu, x, hd.2, hux⟩,
    kpair_mem_treeBranchOrder.mpr ⟨hdB, hC, p, hp, x, hd.2, v, hv, hxv⟩⟩

theorem HasRationalSuccessorLabels.branchOrder_dense {R T L : V}
    (hL : HasRationalSuccessorLabels R T L) (hN : IsNormalTree R T) (hAC : HasChoice V) :
    IsDenselyOrderedOn (treeBranchOrder R T L) (treeBranches R T) := by
  refine ⟨hL.branchOrder_isStrictLinearOrder hN, ?_⟩
  intro B hB C hC hBC
  obtain ⟨x, _hx, ⟨D, hD⟩, hSub⟩ := hL.cone_between hN.1 hAC hB hC
    (kpair_mem_treeBranchOrder.mp hBC).2.2
  have hd := mem_orderOpenInterval.mp (hSub D hD)
  exact ⟨D, hd.1, hd.2⟩

/-- Comparisons with a branch outside a cone are unchanged when the left
branch is replaced by another branch in that cone. -/
theorem branchLex_change_left_inside_cone {R T L B C D x : V}
    (hT : IsSetTree R T) (hB : IsMaximalChainOn R T B)
    (hC : IsMaximalChainOn R T C) (hD : IsMaximalChainOn R T D)
    (hxB : x ∈ B) (hxD : x ∈ D) (hxC : x ∉ C)
    (hBC : BranchLexLT R T L B C) : BranchLexLT R T L D C := by
  obtain ⟨p, hp, u, hu, v, hv, huv⟩ := hBC
  have hs := kpair_mem_treeSuccessorOrder.mp huv
  have huI := (mem_treeImmediateSuccessors.mp hs.1).2
  have hvI := (mem_treeImmediateSuccessors.mp hs.2.1).2
  letI : IsOrdinal (treeNodeHeight R T u) := (hT.nodeHeight_spec huI.2.1).1
  letI : IsOrdinal (treeNodeHeight R T x) := (hT.nodeHeight_spec (hB.1.1 _ hxB)).1
  have huD : u ∈ D := by
    rcases IsOrdinal.mem_trichotomy (treeNodeHeight R T u) (treeNodeHeight R T x) with hlt | he | hgt
    · exact hD.downwardClosed hT |>.2 x hxD u
        (hT.predecessor_of_height_mem_on_chain hB.1 hu hxB hlt)
    · exact (hT.eq_of_height_eq_on_chain hB.1 hu hxB he).symm ▸ hxD
    · have hxu := hT.predecessor_of_height_mem_on_chain hB.1 hxB hu hgt
      have hxv : x ∈ treePredecessors R T v := (hT.siblings_predecessors_eq huI hvI) ▸ hxu
      exact (hxC (hC.downwardClosed hT |>.2 v hv x hxv)).elim
  exact ⟨p, hp, u, huD, v, hv, huv⟩

theorem HasRationalSuccessorLabels.branchCone_convex {R T L x B C D : V}
    (hL : HasRationalSuccessorLabels R T L) (hT : IsSetTree R T)
    (hB : B ∈ treeBranchCone R T x) (hC : C ∈ treeBranchCone R T x)
    (hD : D ∈ orderOpenInterval (treeBranchOrder R T L) (treeBranches R T) B C) :
    D ∈ treeBranchCone R T x := by
  classical
  have hb := mem_treeBranchCone.mp hB
  have hc := mem_treeBranchCone.mp hC
  have hd := mem_orderOpenInterval.mp hD
  have hdChain := mem_treeBranches.mp hd.1
  apply mem_treeBranchCone.mpr
  refine ⟨hdChain, ?_⟩
  by_contra hn
  have hCD := branchLex_change_left_inside_cone hT hb.1 hdChain hc.1 hb.2 hc.2 hn
    (kpair_mem_treeBranchOrder.mp hd.2.1).2.2
  exact hL.branchLex_irrefl hT hc.1 (hL.branchLex_trans hT hc.1 hdChain hc.1 hCD
    (kpair_mem_treeBranchOrder.mp hd.2.2).2.2)

/-- Every branch cone contains a nonempty open interval. This is sufficient
to turn avoidance of countable branch families into order nonseparability. -/
theorem HasRationalSuccessorLabels.interval_inside_cone {R T L x : V}
    (hL : HasRationalSuccessorLabels R T L) (hN : IsNormalTree R T)
    (hAC : HasChoice V) (hx : x ∈ T) :
    ∃ B ∈ treeBranches R T, ∃ C ∈ treeBranches R T,
      ⟨B,C⟩ₖ ∈ treeBranchOrder R T L ∧
      orderOpenInterval (treeBranchOrder R T L) (treeBranches R T) B C ⊆ treeBranchCone R T x := by
  obtain ⟨u, hu, _⟩ := (hL.2 x hx).exists_value (rationalOfNat_mem_rationals (V := V) zero_mem_ω)
  obtain ⟨⟨v, hv, hvu⟩, ⟨w, hw, huw⟩⟩ := hL.noEndpoints hx u hu
  have hvI := (mem_treeImmediateSuccessors.mp hv).2
  have hwI := (mem_treeImmediateSuccessors.mp hw).2
  obtain ⟨B, hB, hvB⟩ := hN.1.exists_branch_through hAC hvI.2.1
  obtain ⟨C, hC, hwC⟩ := hN.1.exists_branch_through hAC hwI.2.1
  have hBcone : B ∈ treeBranchCone R T x := mem_treeBranchCone.mpr ⟨mem_treeBranches.mp hB,
    (mem_treeBranches.mp hB).mem_of_below hN.1 hvB hx (mem_treePredecessors.mp hvI.2.2.1).2.1⟩
  have hCcone : C ∈ treeBranchCone R T x := mem_treeBranchCone.mpr ⟨mem_treeBranches.mp hC,
    (mem_treeBranches.mp hC).mem_of_below hN.1 hwC hx (mem_treePredecessors.mp hwI.2.2.1).2.1⟩
  have hvw := (hL.dense hx).1.trans hv hu hw hvu huw
  exact ⟨B, hB, C, hC, kpair_mem_treeBranchOrder.mpr ⟨hB, hC, x, hx, v, hvB, w, hwC, hvw⟩,
    fun D hD ↦ hL.branchCone_convex hN.1 hBcone hCcone hD⟩

end LO.FirstOrder.SetTheory
