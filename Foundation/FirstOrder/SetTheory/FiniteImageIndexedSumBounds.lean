module

public import Foundation.FirstOrder.SetTheory.IndexedExtendedSumTransport
public import Foundation.FirstOrder.SetTheory.ExtendedFiniteIndexedSums
public import Foundation.FirstOrder.SetTheory.FiniteDefinableChoice
public import Foundation.FirstOrder.SetTheory.BooleanSubalgebra

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Passing from a finite enumeration to its image discards repetitions and
cannot increase its nonnegative sum. This does not require zero duplicate terms. -/
theorem finite_image_indexed_sum_le_partialSum {B f μ a p N s : V}
    (hf : f ∈ B ^ (ω : V)) (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B)
    (hp : IsExtendedNonnegativePartialSumSequence a p) (hN : N ∈ (ω : V))
    (hTerms : ∀ i ∈ N, a ‘ i = μ ‘ (f ‘ i))
    (hs : HasIndexedExtendedSum (μ ↾ (f “ N)) (f “ N) s) :
    extendedNonnegativeRealLE s (p ‘ N) := by
  have hNω : N ⊆ (ω : V) := IsOrdinal.ω.transitive _ hN
  have hImageFinite : IsFinite (f “ N) :=
    (IsFinite.of_mem_ω hN).image_of_mem_function hf hNω
  have hTotal : ∀ D ∈ f “ N, ∃ i ∈ N, f ‘ i = D := by
    intro D hD
    obtain ⟨i, hi, hiD⟩ := mem_image_iff.mp hD
    exact ⟨i, hi, value_eq_of_kpair_mem hf hiD⟩
  obtain ⟨e, he, hEv⟩ := exists_function_on_finite_of_definableRelation hImageFinite
    (show ℒₛₑₜ-relation[V] (fun D i ↦ f ‘ i = D) from by definability) hTotal
  have heInj : Injective e := by
    intro D E i hDi hEi
    have hD := (mem_of_mem_functions he hDi).1
    have hE := (mem_of_mem_functions he hEi).1
    have hValues : e ‘ D = e ‘ E :=
      (value_eq_of_kpair_mem he hDi).trans (value_eq_of_kpair_mem he hEi).symm
    exact (hEv D hD).symm.trans ((congrArg (fun j ↦ f ‘ j) hValues).trans (hEv E hE))
  have hRestr : a ↾ N ∈ (extendedNonnegativeReals : V) ^ N :=
    restrict_mem_function_of_mapsTo hp.1 hNω (fun i hi ↦
      range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 (hNω i hi)))
  have hPrefix : HasIndexedExtendedSum (a ↾ N) N (p ‘ N) :=
    hp.prefix_to_indexed hN hRestr (fun i hi ↦ restrict_value_eq_on_domain hp.1 hRestr hi)
  apply hs.le_of_injective_relabelling hPrefix he heInj
  intro D hD
  have hi : e ‘ D ∈ N := range_subset_of_mem_function he _ (value_mem_range he hD)
  rw [restrict_value_eq_on_domain hμ hs.1 hD,
    restrict_value_eq_on_domain hp.1 hRestr hi, hTerms _ hi, hEv D hD]

end LO.FirstOrder.SetTheory
