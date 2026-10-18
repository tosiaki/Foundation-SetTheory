module

public import Foundation.FirstOrder.SetTheory.ExtendedFiniteIndexedSums
public import Foundation.FirstOrder.SetTheory.ExtendedRealSeriesCompatibility
public import Foundation.FirstOrder.SetTheory.RealPartialSums

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Nonnegative real running sums are also extended-nonnegative running sums. -/
theorem IsRealPartialSumSequence.to_extended_partial {a p : V}
    (hp : IsRealPartialSumSequence a p)
    (hNonneg : ∀ i ∈ (ω : V), realLE realZero (a ‘ i)) :
    IsExtendedNonnegativePartialSumSequence a p := by
  have hpNonneg : ∀ i ∈ (ω : V), realLE realZero (p ‘ i) := by
    apply naturalNumber_induction (fun i ↦ realLE realZero (p ‘ i)) (by unfold realZero; definability)
    · rw [hp.2.2.1]
      exact realLE_refl realZero_mem_reals
    · intro i hi ih
      rw [hp.2.2.2 i hi]
      have hpR := range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hi)
      have hh := realLE_trans (realLE_add_right ih realZero_mem_reals)
        (realLE_add_left hpR (hNonneg i hi))
      simpa only [realAdd_zero_right realZero_mem_reals] using hh
  refine ⟨mem_extendedSequence_of_nonnegative hp.1 hNonneg,
    mem_extendedSequence_of_nonnegative hp.2.1 hpNonneg, hp.2.2.1, ?_⟩
  intro i hi
  rw [extendedNonnegativeRealAdd_eq_realAdd
    (range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hi))
    (range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hi))]
  exact hp.2.2.2 i hi

/-- Finite enumerated sums of nonnegative reals give the indexed extended sum
required by the semiring measure-extension interface. -/
theorem IsRealPartialSumSequence.prefix_to_indexed {a p b N : V}
    (hp : IsRealPartialSumSequence a p)
    (hNonneg : ∀ i ∈ (ω : V), realLE realZero (a ‘ i))
    (hN : N ∈ (ω : V)) (hb : b ∈ (extendedNonnegativeReals : V) ^ N)
    (hTerms : ∀ i ∈ N, b ‘ i = a ‘ i) : HasIndexedExtendedSum b N (p ‘ N) :=
  (hp.to_extended_partial hNonneg).prefix_to_indexed hN hb hTerms

end LO.FirstOrder.SetTheory
