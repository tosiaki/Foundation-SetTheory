module

public import Foundation.FirstOrder.SetTheory.CardinalTreeCones

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

def HasTreeProperty (κ : V) : Prop :=
  ∀ R T, IsCardinalTree R T κ → ∃ C, IsChainOn R T C ∧ C ≋ κ

instance HasTreeProperty.definable : ℒₛₑₜ-predicate[V] HasTreeProperty := by
  unfold HasTreeProperty
  definability

/-- The final large-cone step for the weakly compact tree-property proof.
The lexicographic homogeneous-set argument must supply hComp. -/
theorem IsWeaklyCompact.tree_chain_of_largeCones_comparable {κ R T H : V}
    (hw : IsWeaklyCompact κ) (hAC : HasChoice V) (hT : IsCardinalTree R T κ)
    (hH : H ⊆ T) (hSize : H ≋ κ)
    (hComp : ∀ x ∈ largeTreeCones R T H κ, ∀ y ∈ largeTreeCones R T H κ,
      ⟨x,y⟩ₖ ∈ R ∨ ⟨y,x⟩ₖ ∈ R) :
    ∃ C, IsChainOn R T C ∧ C ≋ κ :=
  hT.chain_of_largeCones_comparable hAC (hw.isRegular hAC) hw.2.1 hH hSize hComp

end LO.FirstOrder.SetTheory
