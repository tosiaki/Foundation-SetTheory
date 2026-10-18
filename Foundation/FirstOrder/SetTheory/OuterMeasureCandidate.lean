module

public import Foundation.FirstOrder.SetTheory.OuterMeasureSourceAgreement

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

instance countableCoverCosts.definable : ℒₛₑₜ-function₃[V] countableCoverCosts := by
  have h : ℒₛₑₜ-relation₄[V] (fun C μ B A ↦
      ∀ s, s ∈ C ↔ s ∈ (extendedNonnegativeReals : V) ∧ IsCountableCoverCost μ B A s) := by
    definability
  apply h.of_iff
  intro v
  change v 0 = countableCoverCosts (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_countableCoverCosts]

/-- Definability uses the unique infimum specification, not the recursive
construction of extended suprema. -/
instance coverOuterMeasureValue.definable : ℒₛₑₜ-function₃[V] coverOuterMeasureValue := by
  have h : ℒₛₑₜ-relation₄[V] (fun z μ B A ↦
      IsExtendedNonnegativeInfimum (countableCoverCosts μ B A) z) := by
    definability
  apply h.of_iff
  intro v
  change v 0 = coverOuterMeasureValue (v 1) (v 2) (v 3) ↔ _
  have hs := extendedNonnegativeInfimum_spec (A := countableCoverCosts (v 1) (v 2) (v 3))
    (fun s hs ↦ (mem_countableCoverCosts.mp hs).1)
  constructor
  · intro hEq; rw [hEq]; exact hs
  · intro hz; exact hz.unique hs

theorem coverOuterMeasureValue_empty {μ B : V}
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B) (hEmpty : (∅ : V) ∈ B)
    (hZero : μ ‘ (∅ : V) = realZero) :
    coverOuterMeasureValue μ B ∅ = realZero := by
  apply extendedNonnegativeRealLE_antisymm
  · simpa only [hZero] using coverOuterMeasureValue_le_cost
      (countableCoverCost_of_source_member hμ hEmpty hZero hEmpty)
  · exact zero_extendedNonnegativeRealLE (coverOuterMeasureValue_mem μ B ∅)

/-- The candidate is a genuine internal function on the full power set.
Subadditivity, hence the outer-measure assertion, is a separate theorem. -/
theorem exists_coverOuterMeasureCandidate {μ B X : V}
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B) (hEmpty : (∅ : V) ∈ B)
    (hZero : μ ‘ (∅ : V) = realZero) :
    ∃ ν, ν ∈ (extendedNonnegativeReals : V) ^ (℘ X) ∧
      (∀ A ⊆ X, ν ‘ A = coverOuterMeasureValue μ B A) ∧
      ν ‘ (∅ : V) = realZero ∧
      (∀ A ⊆ X, ∀ C ⊆ X, A ⊆ C → extendedNonnegativeRealLE (ν ‘ A) (ν ‘ C)) := by
  obtain ⟨ν, hν, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (℘ X) extendedNonnegativeReals (coverOuterMeasureValue μ B)
    (by definability) (fun A _ ↦ coverOuterMeasureValue_mem μ B A)
  have hVal : ∀ A ⊆ X, ν ‘ A = coverOuterMeasureValue μ B A :=
    fun A hA ↦ value_eq_of_kpair_mem hν ((hGraph A (mem_power_iff.mpr hA) _).mpr rfl)
  refine ⟨ν, hν, hVal, ?_, ?_⟩
  · rw [hVal ∅ (empty_subset X)]
    exact coverOuterMeasureValue_empty hμ hEmpty hZero
  · intro A hA C hC hAC
    rw [hVal A hA, hVal C hC]
    exact coverOuterMeasureValue_mono hAC

end LO.FirstOrder.SetTheory
