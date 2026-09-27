import Foundation.FirstOrder.SetTheory.DeltaSystemLemma

open LO FirstOrder SetTheory

#print axioms IsDeltaSystem.of_subset
#print axioms HasChoice.countable_of_indexed_cover
#print axioms exists_uncountable_finiteSizeSlice
#print axioms countable_meeting_family
#print axioms exists_disjoint_fresh_member
#print axioms exists_uncountable_disjoint_subfamily
#print axioms insert_deleted_point
#print axioms deletedPointFamily_cardEQ
#print axioms lift_deleted_deltaSystem
#print axioms exists_uncountable_deltaSystem_fixedSize
#print axioms exists_uncountable_deltaSystem

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

example : ℒₛₑₜ-relation[V] IsDeltaSystem := inferInstance
example : ℒₛₑₜ-function₂[V] finiteSizeSlice := inferInstance
example : ℒₛₑₜ-function₂[V] pointFamily := inferInstance
example : ℒₛₑₜ-function₂[V] deletedPointFamily := inferInstance

example (hAC : HasChoice V) {A : V} (hFin : ∀ a ∈ A, IsFinite a)
    (hUn : ¬ A ≤# (ω : V)) :
    ∃ H r, H ⊆ A ∧ ¬ H ≤# (ω : V) ∧
      ∀ a ∈ H, ∀ b ∈ H, a ≠ b → a ∩ b = r :=
  exists_uncountable_deltaSystem hAC hFin hUn
