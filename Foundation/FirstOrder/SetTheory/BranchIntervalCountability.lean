module

public import Foundation.FirstOrder.SetTheory.TreeBranchIntervals
public import Foundation.FirstOrder.SetTheory.SuslinLine

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Disjoint sets containing nonempty branch cones form a countable family. -/
theorem IsSuslinTree.countable_disjoint_family_with_cones {R T H : V}
    (h : IsSuslinTree R T) (hAC : HasChoice V)
    (hCone : ∀ U ∈ H, ∃ x ∈ T, IsNonempty (treeBranchCone R T x) ∧ treeBranchCone R T x ⊆ U)
    (hDisj : ∀ U ∈ H, ∀ W ∈ H, U ≠ W → U ∩ W = ∅) : H ≤# (ω : V) := by
  obtain ⟨g, hg, hs⟩ := hAC.select_definable_relation H T
    (fun U x ↦ IsNonempty (treeBranchCone R T x) ∧ treeBranchCone R T x ⊆ U)
    (by definability) hCone
  have hConeDisj : ∀ U ∈ H, ∀ W ∈ H, U ≠ W →
      treeBranchCone R T (g ‘ U) ∩ treeBranchCone R T (g ‘ W) = ∅ := by
    intro U hU W hW hne
    ext B
    constructor
    · intro hB
      have hh := mem_inter_iff.mp hB
      have hBW := mem_inter_iff.mpr ⟨(hs U hU).2 B hh.1, (hs W hW).2 B hh.2⟩
      rw [hDisj U hU W hW hne] at hBW
      exact (not_mem_empty hBW).elim
    · intro hB
      exact (not_mem_empty hB).elim
  have hInj : Injective g := by
    intro U W x hUx hWx
    have hU := (mem_of_mem_functions hg hUx).1
    have hW := (mem_of_mem_functions hg hWx).1
    have he := (value_eq_of_kpair_mem hg hUx).trans (value_eq_of_kpair_mem hg hWx).symm
    by_contra hn
    obtain ⟨B, hB⟩ := (hs U hU).1
    have hBW : B ∈ treeBranchCone R T (g ‘ U) ∩ treeBranchCone R T (g ‘ W) :=
      mem_inter_iff.mpr ⟨hB, he ▸ hB⟩
    rw [hConeDisj U hU W hW hn] at hBW
    exact not_mem_empty hBW
  have hRange : range g ≤# (ω : V) := by
    apply h.countable_disjoint_branchCone_indices hAC (range_subset_of_mem_function hg)
    intro x hx y hy hne
    obtain ⟨U, hUx⟩ := mem_range_iff.mp hx
    obtain ⟨W, hWy⟩ := mem_range_iff.mp hy
    have hU := (mem_of_mem_functions hg hUx).1
    have hW := (mem_of_mem_functions hg hWy).1
    have hvx := value_eq_of_kpair_mem hg hUx
    have hvy := value_eq_of_kpair_mem hg hWy
    have hUW : U ≠ W := by
      intro he
      subst W
      exact hne (hvx.symm.trans hvy)
    simpa only [hvx, hvy] using hConeDisj U hU W hW hUW
  exact (show H ≤# range g from ⟨g, mem_function_range_of_mem_function hg, hInj⟩).trans hRange

theorem IsSuslinTree.branchOrder_countableIntervalCondition {R T L : V}
    (h : IsSuslinTree R T) (hN : IsNormalTree R T) (hAC : HasChoice V)
    (hL : HasRationalSuccessorLabels R T L) :
    HasCountableIntervalCondition (treeBranchOrder R T L) (treeBranches R T) := by
  intro H hOpen hDisj
  apply h.countable_disjoint_family_with_cones hAC ?_ hDisj
  intro U hU
  obtain ⟨⟨D, hD⟩, B, hB, C, hC, he⟩ := hOpen U hU
  rw [he] at hD ⊢
  have hd := mem_orderOpenInterval.mp hD
  have hBC := (hL.branchOrder_isStrictLinearOrder hN).trans hB hd.1 hC hd.2.1 hd.2.2
  exact hL.cone_between h.1 hAC hB hC (kpair_mem_treeBranchOrder.mp hBC).2.2

end LO.FirstOrder.SetTheory
