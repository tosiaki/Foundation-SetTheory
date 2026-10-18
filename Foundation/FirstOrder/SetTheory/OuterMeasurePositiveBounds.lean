module

public import Foundation.FirstOrder.SetTheory.OuterMeasureNullLevels

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- An extended nonnegative value bounded by every positive real is zero.
This also excludes infinity; no finite-value assumption is hidden. -/
theorem extendedNonnegativeReal_eq_zero_of_le_all_positive {z : V}
    (hz : z ∈ (extendedNonnegativeReals : V))
    (hBound : ∀ ε, realLT realZero ε → extendedNonnegativeRealLE z ε) : z = realZero := by
  classical
  by_contra hNe
  obtain ⟨q, _, hq, hqz⟩ := exists_positive_rational_le_extended_of_ne_zero hz hNe
  obtain ⟨p, _, hp, hpq⟩ := exists_rational_between_reals hq
  have hzSmall := hBound (realOfRational p) hp
  exact realLT_not_reverse_realLE hpq
    ((extendedNonnegativeRealLE_trans hqz hzSmall).to_realLE hp.2.1)

/-- Arbitrarily small outer-measure bounds force a set to be outer-null. -/
theorem IsOuterMeasureOn.value_zero_of_le_all_positive {μ X A : V}
    (hμ : IsOuterMeasureOn μ X) (hA : A ⊆ X)
    (hBound : ∀ ε, realLT realZero ε → extendedNonnegativeRealLE (μ ‘ A) ε) :
    μ ‘ A = realZero :=
  extendedNonnegativeReal_eq_zero_of_le_all_positive (hμ.value_mem hA) hBound

end LO.FirstOrder.SetTheory
