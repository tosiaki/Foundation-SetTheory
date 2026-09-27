import Foundation.FirstOrder.SetTheory.AlmostDisjointFamily

open LO FirstOrder SetTheory

#print axioms prefixBranch_cardEQ_omega
#print axioms denseSequencePrefixParameters_cardEQ_omega
#print axioms restrict_value_eq_of_mem_function
#print axioms prefixBranch_injective
#print axioms prefixBranch_inter_finite
#print axioms binary_function_mem_omega_function
#print axioms exists_continuum_prefix_family
#print axioms IsCountableAlmostDisjointFamilyOn.pullback
#print axioms exists_continuum_almostDisjointFamily

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

example : ℒₛₑₜ-function₁[V] prefixBranch := inferInstance
example : ℒₛₑₜ-relation[V] IsCountableAlmostDisjointFamilyOn := inferInstance

-- No object-level choice assumption is present in this expanded statement.
example : ∃ A : V, A ⊆ ℘ (ω : V) ∧ A ≋ (2 : V) ^ (ω : V) ∧
    (∀ a ∈ A, a ≋ (ω : V)) ∧ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → IsFinite (a ∩ b) := by
  obtain ⟨A, hA, hAD⟩ := exists_continuum_almostDisjointFamily (V := V)
  exact ⟨A, fun a ha ↦ mem_power_iff.mpr (hAD.1 a ha).1,
    hA, fun a ha ↦ (hAD.1 a ha).2, hAD.2⟩
