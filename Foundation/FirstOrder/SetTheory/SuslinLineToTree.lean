module

public import Foundation.FirstOrder.SetTheory.SuslinIntervalAntichains
public import Foundation.FirstOrder.SetTheory.SuslinIntervalChains
public import Foundation.FirstOrder.SetTheory.TreeSuslinCriterion
public import Foundation.FirstOrder.SetTheory.NormalSuslinTree

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The reverse-inclusion interval tree of a Suslin line is a Suslin tree. -/
theorem IsSuslinLine.exists_suslinTree {R X : V}
    (h : IsSuslinLine R X) (hAC : HasChoice V) :
    ∃ S : V, IsSuslinTree S (hartogs (ω : V)) := by
  obtain ⟨F, hF, _, hAvoid, hTree, hAntichains⟩ := h.exists_omegaOne_interval_tree hAC
  refine ⟨intervalSequenceOrder R X F (hartogs (ω : V)),
    hTree.isSuslinTree_of_uncountable hAC (hartogs_not_cardLE _) ?_ hAntichains⟩
  intro C hC
  exact h.intervalOrder_chains_countable hAC (hartogs_isOrdinal _) hF hAvoid hC

theorem exists_suslinTree_of_exists_suslinLine (hAC : HasChoice V)
    (h : ∃ R X : V, IsSuslinLine R X) : ∃ S T : V, IsSuslinTree S T := by
  obtain ⟨R, X, hLine⟩ := h
  obtain ⟨S, hTree⟩ := hLine.exists_suslinTree hAC
  exact ⟨S, hartogs (ω : V), hTree⟩

theorem IsSuslinLine.exists_normal_suslinTree {R X : V}
    (h : IsSuslinLine R X) (hAC : HasChoice V) :
    ∃ S T : V, IsSuslinTree S T ∧ IsNormalTree S T := by
  obtain ⟨S, hTree⟩ := h.exists_suslinTree hAC
  exact hTree.exists_normal hAC

end LO.FirstOrder.SetTheory
