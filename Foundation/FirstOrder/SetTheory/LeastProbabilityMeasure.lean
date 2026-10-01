module

public import Foundation.FirstOrder.SetTheory.MeasurePushforward
public import Foundation.FirstOrder.SetTheory.FirstCoverIndex

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsMeasureOn.smaller_probability_of_null_union {μ κ H : V}
    (h : IsMeasureOn μ (℘ κ) κ) (hκ : IsCardinal κ)
    (hH : H ⊆ measureNullIdeal μ κ) (hsmall : H <# κ)
    (hpos : μ ‘ (⋃ˢ H) ≠ realZero) :
    ∃ ν ∈ κ, IsCardinal ν ∧ HasNontrivialProbabilityMeasure ν := by
  obtain ⟨ν, hνκ, hν, e, he⟩ := exists_smaller_cardinal_enumeration hκ hsmall
  obtain ⟨f, hf, hfib⟩ := exists_first_cover_index hν.1 he.mem_function
  rw [he.range_eq] at hf hfib
  have hA : ⋃ˢ H ⊆ κ := by
    intro x hx
    obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
    exact (mem_measureNullIdeal.mp (hH C hC)).1 x hxC
  refine ⟨ν, hνκ, hν, h.nontrivial_probability_pushforward hA hpos hf ?_⟩
  intro i hi
  have hei : e ‘ i ∈ H := range_subset_of_mem_function he.mem_function _ (value_mem_range he.mem_function hi)
  obtain ⟨heκ, hezero⟩ := mem_measureNullIdeal.mp (hH _ hei)
  exact h.null_of_subset (mem_power_iff.mpr heκ)
    (mem_power_iff.mpr (subset_trans (hfib i hi) heκ)) (hfib i hi) hezero

/-- At the least cardinal supporting a singleton-null probability measure,
the null ideal of every probability measure on its power set is kappa-complete. -/
theorem IsLeastProbabilityMeasureCardinal.nullIdeal_cardinalComplete {κ μ : V}
    (hκ : IsLeastProbabilityMeasureCardinal κ) (hp : IsProbabilityMeasureOn μ (℘ κ) κ) :
    IsCardinalCompleteIdealOn (measureNullIdeal μ κ) κ κ := by
  refine ⟨hp.nullIdeal_sigmaComplete.1, ?_⟩
  intro H hH hsmall
  have hA : ⋃ˢ H ⊆ κ := by
    intro x hx
    obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
    exact (mem_measureNullIdeal.mp (hH C hC)).1 x hxC
  apply mem_measureNullIdeal.mpr
  refine ⟨hA, ?_⟩
  by_contra hpos
  obtain ⟨ν, hνκ, hν, hm⟩ := hp.1.smaller_probability_of_null_union hκ.1 hH hsmall hpos
  exact hκ.2.2 ν hνκ hν hm

end LO.FirstOrder.SetTheory
