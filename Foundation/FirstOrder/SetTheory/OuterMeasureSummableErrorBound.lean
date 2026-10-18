module

public import Foundation.FirstOrder.SetTheory.OuterMeasureBoundedCoverFlattening
public import Foundation.FirstOrder.SetTheory.ExtendedSeriesAdditionBounds

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Countable choice and any positive summable error sequence give the
union estimate. Source additivity and sigma-finiteness are not needed. -/
theorem coverOuterMeasureValue_union_le_add_error (hCC : HasCountableChoice V)
    {μ B t T v s ε δ : V} (ht : t ∈ T ^ (ω : V))
    (hVal : ∀ n ∈ (ω : V), v ‘ n = coverOuterMeasureValue μ B (t ‘ n))
    (hSum : HasExtendedNonnegativeSum v s)
    (hFinite : ∀ n ∈ (ω : V), v ‘ n ∈ (reals : V))
    (hError : HasExtendedNonnegativeSum ε δ)
    (hPositive : ∀ n ∈ (ω : V), realLT realZero (ε ‘ n)) :
    extendedNonnegativeRealLE (coverOuterMeasureValue μ B (⋃ˢ (range t)))
      (extendedNonnegativeRealAdd s δ) := by
  obtain ⟨c, hc, F, hF, a, ha, hChosen⟩ := exists_countable_epsilonOptimalCovers hCC
    (μ := μ) (B := B) (t := t) (ε := ε)
    (fun n hn ↦ (hVal n hn) ▸ hFinite n hn) hPositive
  obtain ⟨u, hu⟩ := exists_extendedNonnegativeSum hc
  have hBound : extendedNonnegativeRealLE u (extendedNonnegativeRealAdd s δ) := by
    apply hSum.le_add_of_terms_le hError hu
    intro n hn
    have hLT := (hChosen n hn).2.2.2
    rw [← hVal n hn] at hLT
    have hLE := realLE_of_realLT hLT
    rw [extendedNonnegativeRealAdd_eq_realAdd (hFinite n hn) (hPositive n hn).2.1]
    refine ⟨range_subset_of_mem_function hc _ (value_mem_range hc hn), ?_, hLE.2.2⟩
    have hv := coverOuterMeasureValue_mem μ B (t ‘ n)
    have hε := mem_extendedNonnegativeReals.mpr (Or.inr (realLE_of_realLT (hPositive n hn)))
    have hh := extendedNonnegativeRealAdd_mem ((hVal n hn).symm ▸ hv) hε
    simpa only [extendedNonnegativeRealAdd_eq_realAdd (hFinite n hn) (hPositive n hn).2.1] using hh
  have hUnion := coverOuterMeasureValue_union_le_coverCosts ht hF ha
    (fun n hn ↦ (hChosen n hn).1)
    (fun n hn ↦ (hChosen n hn).2.1)
    (fun n hn ↦ (hChosen n hn).2.2.1) hu
  exact extendedNonnegativeRealLE_trans hUnion hBound

/-- If the target series sum is finite, all of its terms are finite,
so no separate term-finiteness hypothesis is needed. -/
theorem coverOuterMeasureValue_union_le_add_error_of_sum_real (hCC : HasCountableChoice V)
    {μ B t T v s ε δ : V} (ht : t ∈ T ^ (ω : V))
    (hVal : ∀ n ∈ (ω : V), v ‘ n = coverOuterMeasureValue μ B (t ‘ n))
    (hSum : HasExtendedNonnegativeSum v s) (hs : s ∈ (reals : V))
    (hError : HasExtendedNonnegativeSum ε δ)
    (hPositive : ∀ n ∈ (ω : V), realLT realZero (ε ‘ n)) :
    extendedNonnegativeRealLE (coverOuterMeasureValue μ B (⋃ˢ (range t)))
      (extendedNonnegativeRealAdd s δ) :=
  coverOuterMeasureValue_union_le_add_error hCC ht hVal hSum
    (fun n hn ↦ hSum.term_real_of_sum_real hs hn) hError hPositive

end LO.FirstOrder.SetTheory
