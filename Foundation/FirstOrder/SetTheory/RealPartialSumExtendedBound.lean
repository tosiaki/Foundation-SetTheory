module

public import Foundation.FirstOrder.SetTheory.ExtendedRealSeriesCompatibility
public import Foundation.FirstOrder.SetTheory.RealFiniteIndexedSums

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Every ordinary running sum of a nonnegative real series is bounded by
any finite upper bound for its extended total. No choice or finite-total
series reconstruction is required. -/
theorem IsRealPartialSumSequence.le_of_extended_sum_bound {a p s t : V}
    (hp : IsRealPartialSumSequence a p)
    (hNonneg : ∀ n ∈ (ω : V), realLE realZero (a ‘ n))
    (hs : HasExtendedNonnegativeSum a s) (ht : t ∈ (reals : V))
    (hBound : extendedNonnegativeRealLE s t) :
    ∀ n ∈ (ω : V), realLE (p ‘ n) t := by
  obtain ⟨q, hq, hSup⟩ := hs
  have hpq := (hp.to_extended_partial hNonneg).unique hq
  rw [← hpq] at hSup
  intro n hn
  exact (extendedNonnegativeRealLE_trans
    (hSup.1.2 _ (value_mem_range hp.2.1 hn)) hBound).to_realLE ht

end LO.FirstOrder.SetTheory
