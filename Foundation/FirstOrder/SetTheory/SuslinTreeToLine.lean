module

public import Foundation.FirstOrder.SetTheory.BranchIntervalCountability
public import Foundation.FirstOrder.SetTheory.SuslinLineToTree

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsSuslinTree.branchOrder_isSuslinLine {R T L : V}
    (h : IsSuslinTree R T) (hN : IsNormalTree R T) (hAC : HasChoice V)
    (hL : HasRationalSuccessorLabels R T L) :
    IsSuslinLine (treeBranchOrder R T L) (treeBranches R T) := by
  refine ⟨hL.branchOrder_dense hN hAC, h.branchOrder_countableIntervalCondition hN hAC hL, ?_⟩
  intro D hCount hDense
  obtain ⟨x, hx, _hNonempty, hAvoid⟩ := h.exists_branchCone_avoiding_countable hAC hDense.1 hCount
  obtain ⟨B, hB, C, hC, hBC, hSub⟩ := hL.interval_inside_cone hN hAC hx
  obtain ⟨E, hED, hBE, hEC⟩ := hDense.2 B hB C hC hBC
  have hEI := mem_orderOpenInterval.mpr ⟨hDense.1 _ hED, hBE, hEC⟩
  have hECone := mem_inter_iff.mpr ⟨hSub E hEI, hED⟩
  rw [hAvoid] at hECone
  exact not_mem_empty hECone

theorem IsSuslinTree.exists_suslinLine {R T : V}
    (h : IsSuslinTree R T) (hAC : HasChoice V) : ∃ S X : V, IsSuslinLine S X := by
  obtain ⟨R', T', hT', hN'⟩ := h.exists_normal hAC
  obtain ⟨L, hL⟩ := hT'.exists_rational_successor_labels hN' hAC
  exact ⟨treeBranchOrder R' T' L, treeBranches R' T', hT'.branchOrder_isSuslinLine hN' hAC hL⟩

/-- Under AC, a Suslin line exists exactly when a Suslin tree exists. -/
theorem exists_suslinLine_iff_exists_suslinTree (hAC : HasChoice V) :
    (∃ R X : V, IsSuslinLine R X) ↔ ∃ S T : V, IsSuslinTree S T := by
  constructor
  · exact exists_suslinTree_of_exists_suslinLine hAC
  · rintro ⟨S, T, h⟩
    exact h.exists_suslinLine hAC

end LO.FirstOrder.SetTheory
