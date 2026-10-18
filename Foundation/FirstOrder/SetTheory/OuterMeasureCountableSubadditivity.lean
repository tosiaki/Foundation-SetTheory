module

public import Foundation.FirstOrder.SetTheory.OuterMeasureSummableErrorBound
public import Foundation.FirstOrder.SetTheory.PositiveSummableBudgetZF

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Remove arbitrarily small finite additive errors, including when the left
side was initially only known to be an extended nonnegative real. -/
theorem extendedNonnegativeRealLE_of_arbitrarily_small_errors {x s : V}
    (hs : s ∈ (reals : V))
    (hApprox : ∀ b, realLT realZero b → ∃ δ, realLT δ b ∧
      extendedNonnegativeRealLE x (extendedNonnegativeRealAdd s δ)) :
    extendedNonnegativeRealLE x s := by
  obtain ⟨n, _, hPositive⟩ := exists_nat_real_gt (V := V) realZero_mem_reals
  obtain ⟨δ, hδ, hBound⟩ := hApprox _ hPositive
  have hx : x ∈ (reals : V) := hBound.finite_of_right_real (by
    rw [extendedNonnegativeRealAdd_eq_realAdd hs hδ.1]
    exact realAdd_mem_reals hs hδ.1)
  have hxs : realLE x s := by
    rcases realLT_trichotomy hx hs with hEq | hLT | hLT
    · subst x; exact realLE_refl hs
    · exact realLE_of_realLT hLT
    · have hb := (realLT_iff_realZero_LT_add_neg hs hx).mp hLT
      obtain ⟨ε, hε, hxe⟩ := hApprox _ hb
      rw [extendedNonnegativeRealAdd_eq_realAdd hs hε.1] at hxe
      have hLess := realLT_add_right hε hs
      have hCancel : realAdd (realAdd x (realNeg s)) s = x := by
        rw [realAdd_assoc hx (realNeg_mem_reals hs) hs,
          realAdd_left_neg hs, realAdd_zero_right hx]
      rw [hCancel, realAdd_comm hε.1 hs] at hLess
      have hEq := realLE_antisymm
        (hxe.to_realLE (realAdd_mem_reals hs hε.1)) (realLE_of_realLT hLess)
      exact False.elim (((ssubset_def).mp hLess.2.2).2 hEq.symm)
  exact ⟨hBound.1, mem_extendedNonnegativeReals.mpr
    (Or.inr (realLE_trans (by
      rcases mem_extendedNonnegativeReals.mp hBound.1 with hInf | hNonneg
      · exact False.elim (ne_nonnegativeRealInfinity_of_real hx hInf)
      · exact hNonneg) hxs)), hxs.2.2⟩

/-- The infimum of countable cover costs is countably subadditive under
countable choice. No full choice or source-measure hypotheses are required. -/
theorem coverOuterMeasureValue_union_le_sum (hCC : HasCountableChoice V)
    {μ B t T v s : V} (ht : t ∈ T ^ (ω : V))
    (hVal : ∀ n ∈ (ω : V), v ‘ n = coverOuterMeasureValue μ B (t ‘ n))
    (hSum : HasExtendedNonnegativeSum v s) :
    extendedNonnegativeRealLE (coverOuterMeasureValue μ B (⋃ˢ (range t))) s := by
  rcases mem_extendedNonnegativeReals.mp hSum.mem_extendedNonnegativeReals with hInf | hs
  · rw [hInf]
    exact extendedNonnegativeRealLE_infinity (coverOuterMeasureValue_mem μ B _)
  · apply extendedNonnegativeRealLE_of_arbitrarily_small_errors hs.2.1
    intro b hb
    obtain ⟨ε, _, δ, hError, hδ, hPositive⟩ := exists_positive_extendedSummable_budget_zf hb
    exact ⟨δ, hδ, coverOuterMeasureValue_union_le_add_error_of_sum_real
      hCC ht hVal hSum hs.2.1 hError hPositive⟩

end LO.FirstOrder.SetTheory
