module

public import Foundation.FirstOrder.SetTheory.MaximalChains
public import Foundation.FirstOrder.SetTheory.TreeCuts

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Branches are inclusion-maximal chains, not necessarily cofinal chains. -/
noncomputable def treeBranches (R T : V) : V := {B ∈ ℘ T; IsMaximalChainOn R T B}

@[simp] theorem mem_treeBranches {R T B : V} :
    B ∈ treeBranches R T ↔ IsMaximalChainOn R T B := by
  simp only [treeBranches, mem_sep_iff, mem_power_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1.1, h⟩⟩

instance treeBranches.definable : ℒₛₑₜ-function₂[V] treeBranches := by
  have hd : ℒₛₑₜ-relation₃[V] (fun S R T ↦ ∀ B, B ∈ S ↔ IsMaximalChainOn R T B) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = treeBranches (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_treeBranches]

theorem IsMaximalChainOn.downwardClosed {R T B : V}
    (h : IsMaximalChainOn R T B) (hT : IsSetTree R T) : IsDownwardClosedTreeSubset R T B := by
  refine ⟨h.1.1, ?_⟩
  intro x hx y hy
  have hy' := mem_treePredecessors.mp hy
  apply h.mem_of_comparable hT.1 hy'.1
  intro z hz
  rcases h.1.2 x hx z hz with hxz | hzx
  · exact Or.inl (hT.1.2.2.2 y hy'.1 x (h.1.1 _ hx) z (h.1.1 _ hz) hy'.2.1 hxz)
  · exact (hT.closedPredecessors_chain (h.1.1 _ hx)).2 y
      ((mem_treeClosedPredecessors hT (h.1.1 _ hx)).mpr ⟨hy'.1, hy'.2.1⟩) z
      ((mem_treeClosedPredecessors hT (h.1.1 _ hx)).mpr ⟨h.1.1 _ hz, hzx⟩)

theorem IsMaximalChainOn.mem_of_below {R T B x y : V}
    (h : IsMaximalChainOn R T B) (hT : IsSetTree R T)
    (hy : y ∈ B) (hx : x ∈ T) (hxy : ⟨x,y⟩ₖ ∈ R) : x ∈ B := by
  by_cases he : x = y
  · exact he ▸ hy
  · exact h.downwardClosed hT |>.2 y hy x (mem_treePredecessors.mpr ⟨hx, hxy, he⟩)

theorem IsSetTree.exists_branch_through {R T x : V} (h : IsSetTree R T)
    (hAC : HasChoice V) (hx : x ∈ T) : ∃ B ∈ treeBranches R T, x ∈ B := by
  obtain ⟨B, hB, hSub⟩ := (h.closedPredecessors_chain hx).exists_maximal_extension hAC
  exact ⟨B, mem_treeBranches.mpr hB, hSub x (mem_insert.mpr (Or.inl rfl))⟩

theorem IsMaximalChainOn.exists_incompatible {R T B C : V}
    (hB : IsMaximalChainOn R T B) (hC : IsMaximalChainOn R T C)
    (hT : IsPartialOrderOn R T) (hne : B ≠ C) :
    ∃ x ∈ B, ∃ y ∈ C, ⟨x,y⟩ₖ ∉ R ∧ ⟨y,x⟩ₖ ∉ R := by
  classical
  have hx : ∃ x ∈ B, x ∉ C := by
    by_contra hn
    have hBC : B ⊆ C := by
      intro x hxB
      by_contra hxC
      exact hn ⟨x, hxB, hxC⟩
    exact hne (hB.2 C hC.1 hBC).symm
  obtain ⟨x, hxB, hxC⟩ := hx
  refine ⟨x, hxB, ?_⟩
  by_contra hn
  apply hxC
  apply hC.mem_of_comparable hT (hB.1.1 _ hxB)
  intro y hy
  by_cases hxy : ⟨x,y⟩ₖ ∈ R
  · exact Or.inl hxy
  · right
    by_contra hyx
    exact hn ⟨y, hy, hxy, hyx⟩

/-- The branch cone at a node will become a basic open set in the branch order. -/
noncomputable def treeBranchCone (R T x : V) : V := {B ∈ treeBranches R T; x ∈ B}

@[simp] theorem mem_treeBranchCone {R T x B : V} :
    B ∈ treeBranchCone R T x ↔ IsMaximalChainOn R T B ∧ x ∈ B := by
  simp only [treeBranchCone, mem_sep_iff, mem_treeBranches]

instance treeBranchCone.definable : ℒₛₑₜ-function₃[V] treeBranchCone := by
  have hd : ℒₛₑₜ-relation₄[V] (fun U R T x ↦ ∀ B,
    B ∈ U ↔ IsMaximalChainOn R T B ∧ x ∈ B) := by definability
  apply hd.of_iff
  intro v
  change v 0 = treeBranchCone (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_treeBranchCone]

theorem IsSetTree.branchCone_nonempty {R T x : V} (h : IsSetTree R T)
    (hAC : HasChoice V) (hx : x ∈ T) : IsNonempty (treeBranchCone R T x) := by
  obtain ⟨B, hB, hxB⟩ := h.exists_branch_through hAC hx
  exact ⟨B, mem_treeBranchCone.mpr ⟨mem_treeBranches.mp hB, hxB⟩⟩

theorem IsSetTree.branchCone_antitone {R T x y : V} (h : IsSetTree R T)
    (hx : x ∈ T) (hxy : ⟨x,y⟩ₖ ∈ R) : treeBranchCone R T y ⊆ treeBranchCone R T x := by
  intro B hB
  have hb := mem_treeBranchCone.mp hB
  exact mem_treeBranchCone.mpr ⟨hb.1, hb.1.mem_of_below h hb.2 hx hxy⟩

theorem treeBranchCones_disjoint_of_incomparable {R T x y : V}
    (hxy : ⟨x,y⟩ₖ ∉ R) (hyx : ⟨y,x⟩ₖ ∉ R) :
    treeBranchCone R T x ∩ treeBranchCone R T y = ∅ := by
  ext B
  constructor
  · intro hB
    have hx := mem_treeBranchCone.mp (mem_inter_iff.mp hB).1
    have hy := mem_treeBranchCone.mp (mem_inter_iff.mp hB).2
    exact ((hx.1.1.2 x hx.2 y hy.2).elim hxy hyx).elim
  · intro hB
    exact (not_mem_empty hB).elim

end LO.FirstOrder.SetTheory
