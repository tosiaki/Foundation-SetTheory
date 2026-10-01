module

public import Foundation.FirstOrder.SetTheory.CountableSubsetBounds

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsIdealLevelSystem.nodes_cardLE {F s I X κ : V}
    (h : IsIdealLevelSystem F s I X κ) (hs : IsIdealSplitSelector s I X)
    (hI : IsIdealOn I X) (hcc : HasCountableDisjointPositiveSets I X)
    (hAC : HasChoice V) (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ) :
    ⋃ˢ (range F) ≤# κ := by
  apply hAC.sUnion_cardLE_of_bound hκ hω (hAC.range_cardLE h.2.1)
  intro L hL
  obtain ⟨i, hiL⟩ := mem_range_iff.mp hL
  have hi := (mem_of_mem_functions h.2.1 hiL).1
  have hv := value_eq_of_kpair_mem h.2.1 hiL
  exact hv ▸ ((h.level_countable hs hI hcc hi).trans (cardLE_of_subset hω))

theorem IsIdealLevelSystem.terminalFamily_cardLE_countableSubsets_cardinal {F s I X κ : V}
    (h : IsIdealLevelSystem F s I X κ) (hs : IsIdealSplitSelector s I X)
    (hI : IsIdealOn I X) (hcc : HasCountableDisjointPositiveSets I X)
    (hAC : HasChoice V) (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ)
    (hsmall : ∀ i ∈ κ, i ≤# (ω : V)) :
    idealTerminalFamily F I X κ ≤# countableSubsets κ :=
  (h.terminalFamily_cardLE_countableSubsets hs hI hsmall).trans
    (h.nodes_cardLE hs hI hcc hAC hκ hω).countableSubsets_mono

end LO.FirstOrder.SetTheory
