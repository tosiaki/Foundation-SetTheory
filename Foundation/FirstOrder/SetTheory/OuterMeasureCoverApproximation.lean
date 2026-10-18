module

public import Foundation.FirstOrder.SetTheory.OuterMeasureCandidate

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A finite strict upper bound for an extended infimum admits a finite
member below it. This also handles empty sets of costs (whose infimum is infinity). -/
theorem IsExtendedNonnegativeInfimum.exists_lt {A l u : V}
    (hA : A ⊆ (extendedNonnegativeReals : V))
    (hl : IsExtendedNonnegativeInfimum A l) (hlu : realLT l u) :
    ∃ s ∈ A, realLT s u := by
  classical
  by_contra hNo
  have hu0 : realLE realZero u :=
    realLE_trans ((zero_extendedNonnegativeRealLE hl.1.1).to_realLE hlu.1)
      (realLE_of_realLT hlu)
  have huE : u ∈ (extendedNonnegativeReals : V) :=
    mem_extendedNonnegativeReals.mpr (Or.inr hu0)
  have hLower : IsExtendedNonnegativeLowerBound A u := by
    refine ⟨huE, ?_⟩
    intro s hs
    rcases mem_extendedNonnegativeReals.mp (hA s hs) with rfl | hs0
    · exact extendedNonnegativeRealLE_infinity huE
    · rcases realLE_total hlu.2.1 hs0.2.1 with hus | hsu
      · exact ⟨huE, hA s hs, hus.2.2⟩
      · by_cases he : s = u
        · rw [he]; exact extendedNonnegativeRealLE_refl huE
        · exact (hNo ⟨s, hs, realLT_of_realLE_of_ne hsu he⟩).elim
  have hul := hl.2 u hLower
  exact ((ssubset_def (x := l) (y := u)).mp hlu.2.2).2
    (subset_antisymm (realLE_of_realLT hlu).2.2 hul.2.2)

/-- Near-optimal countable covers exist without any choice axiom.
Choosing such covers simultaneously for countably many sets is a separate step. -/
theorem exists_countableCoverCost_lt {μ B A u : V}
    (hu : realLT (coverOuterMeasureValue μ B A) u) :
    ∃ s, IsCountableCoverCost μ B A s ∧ realLT s u := by
  obtain ⟨s, hs, hsu⟩ := (extendedNonnegativeInfimum_spec
    (A := countableCoverCosts μ B A)
    (fun t ht ↦ (mem_countableCoverCosts.mp ht).1)).exists_lt
    (fun t ht ↦ (mem_countableCoverCosts.mp ht).1) hu
  exact ⟨s, (mem_countableCoverCosts.mp hs).2, hsu⟩

/-- The usual epsilon approximation, retaining an actual cover and its sum. -/
theorem exists_countableCoverCost_lt_add {μ B A ε : V}
    (hFinite : coverOuterMeasureValue μ B A ∈ (reals : V))
    (hε : realLT realZero ε) :
    ∃ s, IsCountableCoverCost μ B A s ∧
      realLT s (realAdd (coverOuterMeasureValue μ B A) ε) := by
  apply exists_countableCoverCost_lt
  simpa only [realAdd_zero_right hFinite] using realLT_add_left hFinite hε

end LO.FirstOrder.SetTheory
