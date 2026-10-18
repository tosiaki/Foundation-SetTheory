module

public import Foundation.FirstOrder.SetTheory.OuterMeasureAlgebra
public import Foundation.FirstOrder.SetTheory.OuterMeasurePartialUnions

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsOuterMeasureOn.partialUnion_measurable {μ X f : V}
    (hμ : IsOuterMeasureOn μ X)
    (hM : ∀ n ∈ (ω : V), IsOuterMeasureMeasurable μ X (f ‘ n)) :
    ∀ n ∈ (ω : V), IsOuterMeasureMeasurable μ X (subsetSequencePartialUnion X f n) := by
  apply naturalNumber_induction (fun n ↦
    IsOuterMeasureMeasurable μ X (subsetSequencePartialUnion X f n)) (by definability)
  · simpa only [subsetSequencePartialUnion_zero] using hμ.empty_measurable
  · intro n hn ih
    rw [subsetSequencePartialUnion_succ (hM n hn).1]
    exact ih.union hμ (hM n hn)

theorem IsOuterMeasureOn.partialSum_eq_partialUnion {μ X f a p : V}
    (hμ : IsOuterMeasureOn μ X)
    (hM : ∀ n ∈ (ω : V), IsOuterMeasureMeasurable μ X (f ‘ n))
    (hD : ∀ i ∈ (ω : V), ∀ j ∈ (ω : V), i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅)
    (hp : IsExtendedNonnegativePartialSumSequence a p)
    (ha : ∀ n ∈ (ω : V), a ‘ n = μ ‘ (f ‘ n)) :
    ∀ n ∈ (ω : V), p ‘ n = μ ‘ (subsetSequencePartialUnion X f n) := by
  apply naturalNumber_induction (fun n ↦
    p ‘ n = μ ‘ (subsetSequencePartialUnion X f n)) (by definability)
  · rw [subsetSequencePartialUnion_zero]
    exact hp.2.2.1.trans hμ.2.1.symm
  · intro n hn ih
    have hDis : subsetSequencePartialUnion X f n ∩ f ‘ n = ∅ := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxU, hxn⟩ := mem_inter_iff.mp hx
        obtain ⟨_, i, hi, hxi⟩ := mem_subsetSequencePartialUnion.mp hxU
        have hiω := IsOrdinal.ω.transitive n hn i hi
        have hine : i ≠ n := fun he ↦ mem_irrefl n (he ▸ hi)
        have hz := mem_inter_iff.mpr ⟨hxi, hxn⟩
        rw [hD i hiω n hn hine] at hz
        exact (not_mem_empty hz).elim
      · intro hx
        exact (not_mem_empty hx).elim
    rw [hp.2.2.2 n hn, ih, ha n hn, subsetSequencePartialUnion_succ (hM n hn).1]
    exact ((hμ.partialUnion_measurable hM n hn).add_disjoint (hM n hn).1 hDis).symm

/-- Countable additivity on disjoint measurable pieces, including infinite
masses and divergent series. No measurability of the union is assumed. -/
theorem IsOuterMeasureOn.sum_disjoint_measurable {μ X f : V}
    (hμ : IsOuterMeasureOn μ X) (hf : f ∈ (℘ X) ^ (ω : V))
    (hM : ∀ n ∈ (ω : V), IsOuterMeasureMeasurable μ X (f ‘ n))
    (hD : ∀ i ∈ (ω : V), ∀ j ∈ (ω : V), i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅) :
    ∃ a ∈ (extendedNonnegativeReals : V) ^ (ω : V),
      (∀ n ∈ (ω : V), a ‘ n = μ ‘ (f ‘ n)) ∧
      HasExtendedNonnegativeSum a (μ ‘ (⋃ˢ (range f))) := by
  obtain ⟨a, ha, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) extendedNonnegativeReals (fun n ↦ μ ‘ (f ‘ n)) (by definability)
    (fun n hn ↦ hμ.value_mem (hM n hn).1)
  have hVal : ∀ n ∈ (ω : V), a ‘ n = μ ‘ (f ‘ n) :=
    fun n hn ↦ value_eq_of_kpair_mem ha ((hGraph n hn _).mpr rfl)
  obtain ⟨s, p, hp, hSup⟩ := exists_extendedNonnegativeSum ha
  let W := ⋃ˢ (range f)
  have hWX : W ⊆ X := by
    intro x hx
    obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
    exact mem_power_iff.mp (range_subset_of_mem_function hf C hC) x hxC
  have hUpper : IsExtendedNonnegativeUpperBound (range p) (μ ‘ W) := by
    refine ⟨hμ.value_mem hWX, ?_⟩
    intro v hv
    obtain ⟨n, hnv⟩ := mem_range_iff.mp hv
    have hn := (mem_of_mem_functions hp.2.1 hnv).1
    rw [← value_eq_of_kpair_mem hp.2.1 hnv, hμ.partialSum_eq_partialUnion hM hD hp hVal n hn]
    apply hμ.2.2.1 _ (hμ.partialUnion_measurable hM n hn).1 W hWX
    intro x hx
    obtain ⟨_, i, hi, hxi⟩ := mem_subsetSequencePartialUnion.mp hx
    exact mem_sUnion_iff.mpr ⟨f ‘ i,
      value_mem_range hf (IsOrdinal.ω.transitive n hn i hi), hxi⟩
  have hsLE := hSup.2 _ hUpper
  have hWS := hμ.2.2.2.2 f hf a s ha hVal ⟨p, hp, hSup⟩
  have he : s = μ ‘ W := extendedNonnegativeRealLE_antisymm hsLE hWS
  exact ⟨a, ha, hVal, he ▸ (show HasExtendedNonnegativeSum a s from ⟨p, hp, hSup⟩)⟩

end LO.FirstOrder.SetTheory
