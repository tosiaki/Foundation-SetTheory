module

public import Foundation.FirstOrder.SetTheory.RealPartialSums
public import Foundation.FirstOrder.SetTheory.FiniteDefinableChoice

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Supplied finite families of real sequences admit a family of running
sum witnesses. Finite definable selection suffices; countable choice is not
used even though each row is itself an omega-sequence. -/
theorem exists_realPartialSumRows_of_finite {I T : V} (hI : IsFinite I)
    (hT : T ∈ ((reals : V) ^ (ω : V)) ^ I) :
    ∃ P ∈ ((reals : V) ^ (ω : V)) ^ I,
      ∀ i ∈ I, IsRealPartialSumSequence (T ‘ i) (P ‘ i) := by
  apply exists_function_on_finite_of_definableRelation
    (Y := (reals : V) ^ (ω : V)) hI
    (P := fun i p ↦ IsRealPartialSumSequence (T ‘ i) p) (by definability)
  intro i hi
  obtain ⟨p, hp⟩ := exists_realPartialSumSequence
    (range_subset_of_mem_function hT _ (value_mem_range hT hi))
  exact ⟨p, hp.2.1, hp⟩

end LO.FirstOrder.SetTheory
