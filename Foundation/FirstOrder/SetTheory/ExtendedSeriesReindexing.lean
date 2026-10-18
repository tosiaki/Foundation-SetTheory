module

public import Foundation.FirstOrder.SetTheory.ExtendedSequentialIndexedSum
public import Foundation.FirstOrder.SetTheory.IndexedExtendedSumInvariance

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Arbitrary injective selection of terms cannot increase a nonnegative
series. Unlike the earlier subseries lemma, the indices need not increase. -/
theorem HasExtendedNonnegativeSum.le_of_injective_reindexing {a b e s t : V}
    (hs : HasExtendedNonnegativeSum a s) (ht : HasExtendedNonnegativeSum b t)
    (he : e ∈ (ω : V) ^ (ω : V)) (hInj : Injective e)
    (hTerms : ∀ i ∈ (ω : V), a ‘ i = b ‘ (e ‘ i)) :
    extendedNonnegativeRealLE s t :=
  hs.to_indexed.le_of_injective_relabelling ht.to_indexed he hInj hTerms

/-- Every permutation of a nonnegative series preserves its extended
sum, including divergent series with value infinity. -/
theorem HasExtendedNonnegativeSum.eq_of_bijective_reindexing {a b e s t : V}
    (hs : HasExtendedNonnegativeSum a s) (ht : HasExtendedNonnegativeSum b t)
    (he : Bijective e (ω : V) (ω : V))
    (hTerms : ∀ i ∈ (ω : V), a ‘ i = b ‘ (e ‘ i)) : s = t :=
  hs.to_indexed.eq_of_bijective_relabelling ht.to_indexed he hTerms

/-- A countable enumeration computes exactly the indexed sum of the
family it enumerates. In particular this applies to natural-number pairs. -/
theorem HasExtendedNonnegativeSum.eq_indexed_of_enumeration {a b Y e s t : V}
    (hs : HasExtendedNonnegativeSum a s) (ht : HasIndexedExtendedSum b Y t)
    (he : Bijective e (ω : V) Y)
    (hTerms : ∀ i ∈ (ω : V), a ‘ i = b ‘ (e ‘ i)) : s = t :=
  hs.to_indexed.eq_of_bijective_relabelling ht he hTerms

/-- An injectively reindexed series can be constructed without choice,
together with its sum and the comparison with the original sum. -/
theorem exists_injectivelyReindexedSeries {b e t : V}
    (hb : b ∈ (extendedNonnegativeReals : V) ^ (ω : V))
    (ht : HasExtendedNonnegativeSum b t)
    (he : e ∈ (ω : V) ^ (ω : V)) (hInj : Injective e) :
    ∃ a s, HasExtendedNonnegativeSum a s ∧
      (∀ i ∈ (ω : V), a ‘ i = b ‘ (e ‘ i)) ∧ extendedNonnegativeRealLE s t := by
  obtain ⟨a, ha, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) extendedNonnegativeReals (fun i ↦ b ‘ (e ‘ i))
    (Language.DefinableFunction₂.comp (F := value) (.const b)
      (Language.DefinableFunction₂.comp (F := value) (.const e) (.projection 0)))
    (fun i hi ↦ range_subset_of_mem_function hb _
      (value_mem_range hb (range_subset_of_mem_function he _ (value_mem_range he hi))))
  have hVal : ∀ i ∈ (ω : V), a ‘ i = b ‘ (e ‘ i) :=
    fun i hi ↦ value_eq_of_kpair_mem ha ((hGraph i hi _).mpr rfl)
  obtain ⟨s, hs⟩ := exists_extendedNonnegativeSum ha
  exact ⟨a, s, hs, hVal, hs.le_of_injective_reindexing ht he hInj hVal⟩

end LO.FirstOrder.SetTheory
