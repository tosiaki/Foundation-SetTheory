module

public import Foundation.FirstOrder.SetTheory.IdealTerminalCodes

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

noncomputable def countableSubsets (N : V) : V := {C ∈ ℘ N; C ≤# (ω : V)}

@[simp] theorem mem_countableSubsets {N C : V} :
    C ∈ countableSubsets N ↔ C ⊆ N ∧ C ≤# (ω : V) := by
  simp only [countableSubsets, mem_sep_iff, mem_power_iff]

instance countableSubsets.definable : ℒₛₑₜ-function₁[V] countableSubsets := by
  have hd : ℒₛₑₜ-relation[V] (fun H N ↦ ∀ C, C ∈ H ↔ C ⊆ N ∧ C ≤# (ω : V)) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = countableSubsets (v 1) ↔ _
  simp only [mem_ext_iff, mem_countableSubsets]

theorem IsIdealLevelSystem.terminalCode_countable {F s I X θ A : V}
    (h : IsIdealLevelSystem F s I X θ) (hs : IsIdealSplitSelector s I X)
    (hI : IsIdealOn I X) (hsmall : ∀ i ∈ θ, i ≤# (ω : V))
    (hA : A ∈ idealTerminalFamily F I X θ) : idealTerminalCode F A ≤# (ω : V) := by
  obtain ⟨_, hne, hAI, i, hi, hli, hAi⟩ := mem_idealTerminalFamily.mp hA
  obtain ⟨_, b, hb, hbl, he⟩ := mem_idealLimitPieces.mp hAi
  rw [h.terminalCode_eq_range hs hI hi hli hAI hne hb hbl he]
  exact range_cardLE_omega_of_mem_function_of_cardLE_omega (hsmall i hi) hb

/-- Terminal cells inject into countable subsets of the positive-node set. -/
theorem IsIdealLevelSystem.terminalFamily_cardLE_countableSubsets {F s I X θ : V}
    (h : IsIdealLevelSystem F s I X θ) (hs : IsIdealSplitSelector s I X)
    (hI : IsIdealOn I X) (hsmall : ∀ i ∈ θ, i ≤# (ω : V)) :
    idealTerminalFamily F I X θ ≤# countableSubsets (⋃ˢ (range F)) := by
  obtain ⟨e, he, hg⟩ := graph_exists_mem_function_of_definableFunction
    (idealTerminalFamily F I X θ) (countableSubsets (⋃ˢ (range F)))
    (idealTerminalCode F) (by definability) (by
      intro A hA
      exact mem_countableSubsets.mpr ⟨fun B hB ↦ (mem_idealTerminalCode.mp hB).1,
        h.terminalCode_countable hs hI hsmall hA⟩)
  refine ⟨e, he, ?_⟩
  intro A B C hAC hBC
  have hA := (mem_of_mem_functions he hAC).1
  have hB := (mem_of_mem_functions he hBC).1
  have hEA := (hg A hA C).mp hAC
  have hEB := (hg B hB C).mp hBC
  exact h.terminalCode_injective hA hB (hEA.symm.trans hEB)

end LO.FirstOrder.SetTheory
