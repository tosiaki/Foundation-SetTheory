import Foundation.FirstOrder.SetTheory.EventuallyDifferentFamily

open LO FirstOrder SetTheory

#print axioms exists_eventually_different_extension
#print axioms AreAlmostDisjointOn.ne_of_limit
#print axioms AreAlmostDisjointOn.agreement_cardLT
#print axioms exists_successor_eventuallyDifferentFamily
#print axioms exists_successor_smallAgreementFamily

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

example : ℒₛₑₜ-function₃[V] functionAgreementSet := inferInstance

example (hAC : HasChoice V) {κ : V} (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ) :
    ∃ H, H ⊆ κ ^ κ ∧ H ≋ hartogs κ ∧
      ∀ f ∈ H, ∀ g ∈ H, f ≠ g → {ξ ∈ κ; f ‘ ξ = g ‘ ξ} <# κ :=
  exists_successor_smallAgreementFamily hAC hκ hω

example (hAC : HasChoice V) : ∃ H : V,
    H ⊆ (ω : V) ^ (ω : V) ∧ H ≋ hartogs (ω : V) ∧ IsAlmostDisjointFamilyOn H ω :=
  exists_successor_eventuallyDifferentFamily hAC isCardinal_ω (SetTheory.subset_refl _)
