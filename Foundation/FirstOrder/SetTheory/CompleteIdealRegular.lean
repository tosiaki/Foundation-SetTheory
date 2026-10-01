module

public import Foundation.FirstOrder.SetTheory.IdealSmallSets

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A proper kappa-complete ideal containing the singletons forces an infinite
cardinal carrier kappa to be regular. No chain condition is needed. -/
theorem IsCardinalCompleteIdealOn.carrier_isRegular {I κ : V}
    (h : IsCardinalCompleteIdealOn I κ κ) (hκ : IsCardinal κ)
    (hω : (ω : V) ⊆ κ) (hs : ∀ x ∈ κ, ({x} : V) ∈ I)
    (hAC : HasChoice V) : IsRegular κ := by
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hω
  have hc := cofinality_isCardinal_of_isLimitOrdinal hl
  by_contra hn
  have hcκ : cofinality κ ∈ κ := by
    letI := hκ.1
    letI := hc.1
    rcases IsOrdinal.subset_iff.mp (cofinality_subset_of_isLimitOrdinal hl) with he | hm
    · exact (hn he).elim
    · exact hm
  have hcle := cardLE_of_subset (hκ.1.transitive _ hcκ)
  have hsmall : cofinality κ <# κ :=
    ⟨hcle, fun hh ↦ hκ.2 _ hcκ ⟨hcle, hh⟩⟩
  have hinit : κ ⊆ I := by
    intro α hα
    have hsub := hκ.1.transitive _ hα
    have hle := cardLE_of_subset hsub
    exact h.small_set_mem hAC hs hsub ⟨hle, fun hh ↦ hκ.2 α hα ⟨hle, hh⟩⟩
  obtain ⟨c, hcf⟩ := cofinality_hasFunction (hasCofinalFunction_of_isLimitOrdinal hl)
  have hf : c ∈ I ^ (cofinality κ) :=
    mem_function_of_mem_function_of_subset hcf.mem_function hinit
  have hu := h.union_range_mem hAC hf hsmall
  exact h.1.space_not_mem (hcf.isCofinal.2 ▸ hu)

end LO.FirstOrder.SetTheory
