module

public import Foundation.FirstOrder.SetTheory.ExtendedFiniteReindexBounds
public import Foundation.FirstOrder.SetTheory.RealFiniteIndexedSums

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Collapsing repeated zero contributions preserves a finite sum. e maps source
positions to target positions and f selects a representative for every target.
Neither map needs to preserve order, and e need not be injective at zero terms. -/
theorem finite_zero_reindexedPartialSum_eq {a b p q e f N M : V}
    (hp : IsExtendedNonnegativePartialSumSequence b p)
    (hq : IsExtendedNonnegativePartialSumSequence a q)
    (hN : N ∈ (ω : V)) (hM : M ∈ (ω : V))
    (he : e ∈ (ω : V) ^ (ω : V)) (hf : f ∈ (ω : V) ^ (ω : V))
    (heBound : ∀ i ∈ N, e ‘ i ∈ M)
    (hfBound : ∀ j ∈ M, f ‘ j ∈ N)
    (hBack : ∀ j ∈ M, e ‘ (f ‘ j) = j)
    (hInj : ∀ i ∈ N, ∀ j ∈ N, e ‘ i = e ‘ j →
      i = j ∨ b ‘ i = realZero ∨ b ‘ j = realZero)
    (hTerms : ∀ i ∈ N, b ‘ i = a ‘ (e ‘ i)) : p ‘ N = q ‘ M := by
  apply extendedNonnegativeRealLE_antisymm
  · apply finite_dominatedReindexedPartialSum_le hN hM hp hq he heBound hInj
    intro i hi
    rw [hTerms i hi]
    exact extendedNonnegativeRealLE_refl
      (range_subset_of_mem_function hq.1 _ (value_mem_range hq.1
        (IsOrdinal.ω.transitive _ hM _ (heBound i hi))))
  · apply finite_reindexedPartialSum_le hM hN hq hp hf hfBound
    · intro i hi j hj hij
      exact (hBack i hi).symm.trans ((congrArg (fun z ↦ e ‘ z) hij).trans (hBack j hj))
    · intro j hj
      rw [hTerms _ (hfBound j hj), hBack j hj]

/-- The same zero-reindexing identity for nonnegative real running sums. -/
theorem real_finite_zero_reindexedPartialSum_eq {a b p q e f N M : V}
    (hp : IsRealPartialSumSequence b p) (hq : IsRealPartialSumSequence a q)
    (hbNonneg : ∀ i ∈ (ω : V), realLE realZero (b ‘ i))
    (haNonneg : ∀ i ∈ (ω : V), realLE realZero (a ‘ i))
    (hN : N ∈ (ω : V)) (hM : M ∈ (ω : V))
    (he : e ∈ (ω : V) ^ (ω : V)) (hf : f ∈ (ω : V) ^ (ω : V))
    (heBound : ∀ i ∈ N, e ‘ i ∈ M)
    (hfBound : ∀ j ∈ M, f ‘ j ∈ N)
    (hBack : ∀ j ∈ M, e ‘ (f ‘ j) = j)
    (hInj : ∀ i ∈ N, ∀ j ∈ N, e ‘ i = e ‘ j →
      i = j ∨ b ‘ i = realZero ∨ b ‘ j = realZero)
    (hTerms : ∀ i ∈ N, b ‘ i = a ‘ (e ‘ i)) : p ‘ N = q ‘ M :=
  finite_zero_reindexedPartialSum_eq (hp.to_extended_partial hbNonneg)
    (hq.to_extended_partial haNonneg) hN hM he hf heBound hfBound hBack hInj hTerms

end LO.FirstOrder.SetTheory
