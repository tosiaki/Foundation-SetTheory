module

public import Foundation.FirstOrder.SetTheory.OuterMeasureCoverConstruction

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- To prove a source set measurable, it suffices to bound its two
localized outer masses by every countable cover cost. Taking the infimum
handles even sets without covers and infinite costs. -/
theorem IsOuterMeasureOn.measurable_of_cover_split {μ B ν X A : V}
    (hν : IsOuterMeasureOn ν X)
    (hVal : ∀ E ⊆ X, ν ‘ E = coverOuterMeasureValue μ B E)
    (hA : A ⊆ X)
    (hSplit : ∀ E ⊆ X, ∀ s, IsCountableCoverCost μ B E s →
      extendedNonnegativeRealLE
        (extendedNonnegativeRealAdd (ν ‘ (E ∩ A)) (ν ‘ (E \ A))) s) :
    IsOuterMeasureMeasurable ν X A := by
  refine ⟨hA, ?_⟩
  intro E hE
  have hEA : E ∩ A ⊆ X := fun x hx ↦ hE x (mem_inter_iff.mp hx).1
  have hDiff : E \ A ⊆ X := fun x hx ↦ hE x (mem_sdiff_iff.mp hx).1
  have hUnion : (E ∩ A) ∪ (E \ A) = E := by
    ext x
    simp only [mem_union_iff, mem_inter_iff, mem_sdiff_iff]
    constructor
    · intro hx; rcases hx with hx | hx <;> exact hx.1
    · intro hx
      by_cases hxA : x ∈ A
      · exact Or.inl ⟨hx, hxA⟩
      · exact Or.inr ⟨hx, hxA⟩
  apply extendedNonnegativeRealLE_antisymm
  · have hBound := hν.2.2.2.1 _ hEA _ hDiff
    simpa only [hUnion] using hBound
  · rw [hVal E hE]
    exact (extendedNonnegativeInfimum_spec
      (fun s hs ↦ (mem_countableCoverCosts.mp hs).1)).2 _
      ⟨extendedNonnegativeRealAdd_mem (hν.value_mem hEA) (hν.value_mem hDiff),
        fun s hs ↦ hSplit E hE s (mem_countableCoverCosts.mp hs).2⟩

/-- Cover subadditivity supplies agreement on the source domain, without
assuming that source unions or differences remain in that domain. -/
theorem exists_coverOuterMeasure_agreeing (hCC : HasCountableChoice V)
    {μ B X : V} (hB : ∀ A ∈ B, A ⊆ X)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B)
    (hEmpty : (∅ : V) ∈ B) (hZero : μ ‘ (∅ : V) = realZero)
    (hSub : IsExtendedCoverSubadditiveOn μ B) :
    ∃ ν, IsOuterMeasureOn ν X ∧
      (∀ E ⊆ X, ν ‘ E = coverOuterMeasureValue μ B E) ∧
      ∀ A ∈ B, ν ‘ A = μ ‘ A := by
  obtain ⟨ν, hν, hVal⟩ := exists_coverOuterMeasure hCC (X := X) hμ hEmpty hZero
  refine ⟨ν, hν, hVal, ?_⟩
  intro A hA
  rw [hVal A (hB A hA)]
  exact coverOuterMeasureValue_eq_source hμ hEmpty hZero hSub hA

end LO.FirstOrder.SetTheory
