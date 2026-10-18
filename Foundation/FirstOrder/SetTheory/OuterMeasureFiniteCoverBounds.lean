module

public import Foundation.FirstOrder.SetTheory.OuterMeasure
public import Foundation.FirstOrder.SetTheory.OuterMeasurePartialUnions
public import Foundation.FirstOrder.SetTheory.ExtendedSeriesComparison

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Finite cover bounds require neither disjointness nor measurability
of the covering sets. -/
theorem IsOuterMeasureOn.partialUnion_le_partialSum {ν X f a p : V}
    (hν : IsOuterMeasureOn ν X) (hf : f ∈ (℘ X) ^ (ω : V))
    (hp : IsExtendedNonnegativePartialSumSequence a p)
    (hVal : ∀ n ∈ (ω : V), a ‘ n = ν ‘ (f ‘ n)) :
    ∀ n ∈ (ω : V), extendedNonnegativeRealLE
      (ν ‘ (subsetSequencePartialUnion X f n)) (p ‘ n) := by
  apply naturalNumber_induction (fun n ↦ extendedNonnegativeRealLE
    (ν ‘ (subsetSequencePartialUnion X f n)) (p ‘ n)) (by definability)
  · rw [subsetSequencePartialUnion_zero, hν.2.1, hp.2.2.1]
    exact extendedNonnegativeRealLE_refl zero_mem_extendedNonnegativeReals
  · intro n hn ih
    have hfn : f ‘ n ⊆ X := mem_power_iff.mp
      (range_subset_of_mem_function hf _ (value_mem_range hf hn))
    have hU : subsetSequencePartialUnion X f n ⊆ X :=
      fun x hx ↦ (mem_subsetSequencePartialUnion.mp hx).1
    rw [subsetSequencePartialUnion_succ hfn, hp.2.2.2 n hn, hVal n hn]
    exact extendedNonnegativeRealLE_trans (hν.2.2.2.1 _ hU _ hfn)
      (extendedNonnegativeRealLE_add_right ih (hν.value_mem hfn))

theorem IsOuterMeasureOn.finite_cover_le_partialSum {ν X f a p E n : V}
    (hν : IsOuterMeasureOn ν X) (hf : f ∈ (℘ X) ^ (ω : V))
    (hp : IsExtendedNonnegativePartialSumSequence a p)
    (hVal : ∀ i ∈ (ω : V), a ‘ i = ν ‘ (f ‘ i)) (hn : n ∈ (ω : V))
    (hCover : E ⊆ subsetSequencePartialUnion X f n) :
    extendedNonnegativeRealLE (ν ‘ E) (p ‘ n) := by
  have hU : subsetSequencePartialUnion X f n ⊆ X :=
    fun x hx ↦ (mem_subsetSequencePartialUnion.mp hx).1
  exact extendedNonnegativeRealLE_trans
    (hν.2.2.1 E (subset_trans hCover hU) _ hU hCover)
    (hν.partialUnion_le_partialSum hf hp hVal n hn)

end LO.FirstOrder.SetTheory
