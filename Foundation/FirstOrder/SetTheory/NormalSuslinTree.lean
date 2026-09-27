module

public import Foundation.FirstOrder.SetTheory.TreeThinningSeparation

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Under AC, every Suslin tree has a normal Suslin replacement, using the
infinitely-many-immediate-successors convention of `IsNormalTree`. -/
theorem IsSuslinTree.exists_normal {R T : V} (h : IsSuslinTree R T) (hAC : HasChoice V) :
    ∃ S U : V, IsSuslinTree S U ∧ IsNormalTree S U := by
  obtain ⟨R₀,T₀,h₀,hRoot,_hLevels,hExt,hSep⟩ := h.exists_rooted_separated_substitute hAC
  obtain ⟨f,hf,hf0,hGap⟩ := h₀.exists_infinite_splitting_sequence hAC hExt
  have hs := hf.2.2.2.1
  have hNew := h₀.selected_isSuslinTree hAC hs
  exact ⟨_,_,hNew,hNew.1,h₀.selected_uniqueRoot hAC hRoot hs hf0,hNew.countable_levels,
    h₀.selected_infiniteSplitting hAC hs hGap,h₀.selected_levelExtensions hAC hExt hs,
    h₀.selected_limitSeparation hAC hSep hf⟩

theorem exists_normal_suslinTree_iff (hAC : HasChoice V) :
    (∃ R T : V, IsSuslinTree R T ∧ IsNormalTree R T) ↔ ∃ R T : V, IsSuslinTree R T := by
  constructor
  · rintro ⟨R,T,h,_⟩
    exact ⟨R,T,h⟩
  · rintro ⟨R,T,h⟩
    exact h.exists_normal hAC

end LO.FirstOrder.SetTheory
