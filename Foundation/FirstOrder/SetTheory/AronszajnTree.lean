module

public import Foundation.FirstOrder.SetTheory.TreeHeights

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- An omega-one tree with countable levels and no uncountable chains.
Unlike a Suslin tree, its antichains need not be countable. -/
def IsAronszajnTree (R T : V) : Prop :=
  IsSetTree R T ∧ treePredecessorHeightSup R T = hartogs (ω : V) ∧
    HasCountableTreeLevels R T ∧ ∀ C, IsChainOn R T C → C ≤# (ω : V)

instance IsAronszajnTree.definable : ℒₛₑₜ-relation[V] IsAronszajnTree := by
  unfold IsAronszajnTree HasCountableTreeLevels
  definability

theorem IsSuslinTree.isAronszajnTree {R T : V} (h : IsSuslinTree R T) : IsAronszajnTree R T :=
  ⟨h.1, h.2.1, h.countable_levels, h.2.2.1⟩

end LO.FirstOrder.SetTheory
