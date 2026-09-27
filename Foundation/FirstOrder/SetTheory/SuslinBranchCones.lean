module

public import Foundation.FirstOrder.SetTheory.TreeBranches
public import Foundation.FirstOrder.SetTheory.SuslinInfiniteAntichain

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsSetTree.branchCones_disjoint_iff {R T x y : V} (h : IsSetTree R T)
    (hAC : HasChoice V) (hx : x ∈ T) (hy : y ∈ T) :
    treeBranchCone R T x ∩ treeBranchCone R T y = ∅ ↔
      ⟨x,y⟩ₖ ∉ R ∧ ⟨y,x⟩ₖ ∉ R := by
  constructor
  · intro he
    constructor
    · intro hxy
      obtain ⟨B, hB⟩ := h.branchCone_nonempty hAC hy
      have hxB := h.branchCone_antitone hx hxy B hB
      exact not_mem_empty (he ▸ mem_inter_iff.mpr ⟨hxB, hB⟩)
    · intro hyx
      obtain ⟨B, hB⟩ := h.branchCone_nonempty hAC hx
      have hyB := h.branchCone_antitone hy hyx B hB
      exact not_mem_empty (he ▸ mem_inter_iff.mpr ⟨hB, hyB⟩)
  · rintro ⟨hxy, hyx⟩
    exact treeBranchCones_disjoint_of_incomparable hxy hyx

theorem IsSuslinTree.countable_disjoint_branchCone_indices {R T A : V}
    (h : IsSuslinTree R T) (hAC : HasChoice V) (hA : A ⊆ T)
    (hDisj : ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      treeBranchCone R T x ∩ treeBranchCone R T y = ∅) : A ≤# (ω : V) := by
  apply h.antichain_countable
  refine ⟨hA, ?_⟩
  intro x hx y hy hne
  exact (h.1.branchCones_disjoint_iff hAC (hA _ hx) (hA _ hy)).mp (hDisj x hx y hy hne)

/-- Countably many countable branches use only countably many nodes. -/
theorem IsSuslinTree.countable_branch_union {R T D : V} (h : IsSuslinTree R T)
    (hAC : HasChoice V) (hD : D ⊆ treeBranches R T) (hc : D ≤# (ω : V)) :
    ⋃ˢ D ≤# (ω : V) :=
  hAC.sUnion_cardLE_of_bound isCardinal_ω (subset_refl _) hc
    (fun B hB ↦ h.chain_countable (mem_treeBranches.mp (hD _ hB)).1)

/-- A node above the heights of a countable family of branches gives a nonempty
branch cone avoiding the entire family. This is the nonseparability obstruction. -/
theorem IsSuslinTree.exists_branchCone_avoiding_countable {R T D : V}
    (h : IsSuslinTree R T) (hAC : HasChoice V)
    (hD : D ⊆ treeBranches R T) (hc : D ≤# (ω : V)) :
    ∃ x ∈ T, IsNonempty (treeBranchCone R T x) ∧ treeBranchCone R T x ∩ D = ∅ := by
  have hUT : ⋃ˢ D ⊆ T := by
    intro x hx
    obtain ⟨B, hB, hxB⟩ := mem_sUnion_iff.mp hx
    exact (mem_treeBranches.mp (hD _ hB)).1.1 x hxB
  obtain ⟨β, hβ, hCount, hBound⟩ := h.countable_height_bound hAC hUT
    (h.countable_branch_union hAC hD hc)
  letI := hβ
  have hs : succ β ∈ hartogs (ω : V) :=
    (IsOrdinal.succ (α := β)).mem_hartogs_of_cardLE (hAC.succ_countable hCount)
  have hsH : succ β ∈ treeHeightSpectrum R T := h.heightSpectrum_eq_hartogs.symm ▸ hs
  obtain ⟨x, hx, hxHeight⟩ := mem_treeHeightSpectrum.mp hsH
  have hxU : x ∉ ⋃ˢ D := by
    intro hxD
    have hb := hBound x hxD
    rw [← hxHeight] at hb
    exact mem_irrefl β (hb β (mem_succ_iff.mpr (Or.inl rfl)))
  refine ⟨x, hx, h.1.branchCone_nonempty hAC hx, ?_⟩
  ext B
  constructor
  · intro hB
    have hh := mem_inter_iff.mp hB
    exact (hxU (mem_sUnion_iff.mpr ⟨B, hh.2, (mem_treeBranchCone.mp hh.1).2⟩)).elim
  · intro hB
    exact (not_mem_empty hB).elim

end LO.FirstOrder.SetTheory
