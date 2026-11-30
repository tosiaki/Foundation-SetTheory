module

public import Foundation.FirstOrder.SetTheory.ConstructiblePresentedDefTransfer
public import Foundation.FirstOrder.SetTheory.GodelPresentedHullLookup

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Uniform admission of the original successor order. β is any working
stage containing the seed order and the fixed support; the +5 cost does
not depend on the native arities, expression depths, or comparison rounds. -/
theorem godelDefinablePowerSetOrder_mem_fixed_advance_five {α β Q : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α) (hβ : IsOrdinal β)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ constructibleHierarchy β)
    (hQ : IsWellOrderOn Q (constructibleHierarchy α))
    (hRβ : godelOrderingSeedOrder Q (constructibleHierarchy α) ∈ constructibleHierarchy β) :
    godelDefinablePowerSetOrder Q (constructibleHierarchy α) ∈
      constructibleHierarchy (constructibleStageAdvance β 5) := by
  apply godelDefinablePowerSetOrder_mem_of_fixed_comparison hα hω hβ hBound hRβ godelPresentedHullLookupFormula
  intro p hp q hq
  exact evalInSet_godelPresentedHullLookupFormula_fixed_advance_four hα hω hβ hBound
    (godelOrderingSeedOrder_isWellOrderOn hQ) hRβ
    (constructibleHierarchy_isTransitive (constructibleStageAdvance_isOrdinal hβ 4)) (subset_refl _) hp hq

end LO.FirstOrder.SetTheory
