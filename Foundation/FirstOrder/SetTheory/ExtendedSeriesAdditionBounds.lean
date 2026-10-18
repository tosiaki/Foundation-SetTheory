module

public import Foundation.FirstOrder.SetTheory.ExtendedFiniteSumAddition

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The componentwise sum of two nonnegative series is bounded by the
sum of their totals. This includes infinite-valued terms and totals. -/
theorem HasExtendedNonnegativeSum.add_le {a b c s t u : V}
    (hs : HasExtendedNonnegativeSum a s) (ht : HasExtendedNonnegativeSum b t)
    (hu : HasExtendedNonnegativeSum c u)
    (hTerms : ∀ n ∈ (ω : V), c ‘ n = extendedNonnegativeRealAdd (a ‘ n) (b ‘ n)) :
    extendedNonnegativeRealLE u (extendedNonnegativeRealAdd s t) := by
  obtain ⟨p, hp, hS⟩ := hs
  obtain ⟨q, hq, hT⟩ := ht
  obtain ⟨r, hr, hU⟩ := hu
  apply hU.2
  refine ⟨extendedNonnegativeRealAdd_mem hS.1.1 hT.1.1, ?_⟩
  intro x hx
  obtain ⟨n, hnx⟩ := mem_range_iff.mp hx
  have hn := (mem_of_mem_functions hr.2.1 hnx).1
  rw [← value_eq_of_kpair_mem hr.2.1 hnx,
    hp.prefix_add hq hr hn (fun i hi ↦ hTerms i (IsOrdinal.ω.transitive _ hn _ hi))]
  exact extendedNonnegativeRealLE_trans
    (extendedNonnegativeRealLE_add_right
      (hS.1.2 _ (value_mem_range hp.2.1 hn))
      (range_subset_of_mem_function hq.2.1 _ (value_mem_range hq.2.1 hn)))
    (extendedNonnegativeRealLE_add_left hS.1.1
      (hT.1.2 _ (value_mem_range hq.2.1 hn)))

/-- Termwise domination by a sum of two series gives the same total
bound, without requiring equality of terms. -/
theorem HasExtendedNonnegativeSum.le_add_of_terms_le {a b c s t u : V}
    (hs : HasExtendedNonnegativeSum a s) (ht : HasExtendedNonnegativeSum b t)
    (hu : HasExtendedNonnegativeSum c u)
    (hTerms : ∀ n ∈ (ω : V),
      extendedNonnegativeRealLE (c ‘ n) (extendedNonnegativeRealAdd (a ‘ n) (b ‘ n))) :
    extendedNonnegativeRealLE u (extendedNonnegativeRealAdd s t) := by
  obtain ⟨p, hp, hS⟩ := hs
  obtain ⟨q, hq, hT⟩ := ht
  have hs : HasExtendedNonnegativeSum a s := ⟨p, hp, hS⟩
  have ht : HasExtendedNonnegativeSum b t := ⟨q, hq, hT⟩
  obtain ⟨d, r, hr, hVal, hRunning⟩ := exists_extendedSumSequence hp hq
  obtain ⟨v, hv⟩ := exists_extendedNonnegativeSum hr.1
  have huv : extendedNonnegativeRealLE u v := hu.mono hv (by
    intro n hn
    rw [hVal n hn]
    exact hTerms n hn)
  exact extendedNonnegativeRealLE_trans huv (hs.add_le ht hv hVal)

/-- Construct the componentwise series and its bounded total internally. -/
theorem exists_extendedSumSeries {a b s t : V}
    (hs : HasExtendedNonnegativeSum a s) (ht : HasExtendedNonnegativeSum b t) :
    ∃ c u, HasExtendedNonnegativeSum c u ∧
      (∀ n ∈ (ω : V), c ‘ n = extendedNonnegativeRealAdd (a ‘ n) (b ‘ n)) ∧
      extendedNonnegativeRealLE u (extendedNonnegativeRealAdd s t) := by
  obtain ⟨p, hp, hS⟩ := hs
  obtain ⟨q, hq, hT⟩ := ht
  obtain ⟨c, r, hr, hVal, _⟩ := exists_extendedSumSequence hp hq
  obtain ⟨u, hu⟩ := exists_extendedNonnegativeSum hr.1
  exact ⟨c, u, hu, hVal,
    (show HasExtendedNonnegativeSum a s from ⟨p, hp, hS⟩).add_le
      ⟨q, hq, hT⟩ hu hVal⟩

end LO.FirstOrder.SetTheory
