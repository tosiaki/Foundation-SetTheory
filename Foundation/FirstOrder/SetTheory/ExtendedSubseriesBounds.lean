module

public import Foundation.FirstOrder.SetTheory.ExtendedSeriesComparison

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsExtendedNonnegativePartialSumSequence.le_next {a p n : V}
    (hp : IsExtendedNonnegativePartialSumSequence a p) (hn : n ∈ (ω : V)) :
    extendedNonnegativeRealLE (p ‘ n) (p ‘ (succ n)) := by
  have hpn := range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hn)
  have han := range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hn)
  rw [hp.2.2.2 n hn]
  simpa only [extendedNonnegativeRealAdd_zero_right hpn] using
    extendedNonnegativeRealLE_add_left hpn (zero_extendedNonnegativeRealLE han)

/-- Partial sums increase with their natural-number index. -/
theorem IsExtendedNonnegativePartialSumSequence.index_mono {a p : V}
    (hp : IsExtendedNonnegativePartialSumSequence a p) :
    ∀ m ∈ (ω : V), ∀ n ∈ (ω : V), m ⊆ n →
      extendedNonnegativeRealLE (p ‘ m) (p ‘ n) := by
  have h : ∀ n ∈ (ω : V), ∀ m ∈ (ω : V), m ⊆ n →
      extendedNonnegativeRealLE (p ‘ m) (p ‘ n) := by
    apply naturalNumber_induction
      (fun n ↦ ∀ m ∈ (ω : V), m ⊆ n → extendedNonnegativeRealLE (p ‘ m) (p ‘ n))
      (by definability)
    · intro m hm hm0
      have he : m = 0 := subset_antisymm hm0 (empty_subset m)
      rw [he]
      exact extendedNonnegativeRealLE_refl
        (range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 zero_mem_ω))
    · intro n hn ih m hm hmn
      rcases IsOrdinal.ω.trichotomy m hm n hn with hLt | hEq | hGt
      · exact extendedNonnegativeRealLE_trans
          (ih m hm ((IsOrdinal.nat hn).transitive _ hLt)) (hp.le_next hn)
      · subst m; exact hp.le_next hn
      · have he : m = succ n := subset_antisymm hmn
          (by letI := IsOrdinal.nat hm; letI := IsOrdinal.nat hn
              exact IsOrdinal.succ_subset_of_mem hGt)
        rw [he]
        exact extendedNonnegativeRealLE_refl
          (range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 (ω_succ_closed hn)))
  exact fun m hm n hn hmn ↦ h n hn m hm hmn

/-- Deleting terms along increasing indices cannot increase a nonnegative
sum. The stronger partial-sum bound is useful for finite subsums as well. -/
theorem IsExtendedNonnegativePartialSumSequence.subseries_bound {a b p q e : V}
    (hp : IsExtendedNonnegativePartialSumSequence b p)
    (hq : IsExtendedNonnegativePartialSumSequence a q)
    (he : e ∈ (ω : V) ^ (ω : V))
    (hStep : ∀ n ∈ (ω : V), succ (e ‘ n) ⊆ e ‘ (succ n))
    (hTerms : ∀ n ∈ (ω : V), extendedNonnegativeRealLE (b ‘ n) (a ‘ (e ‘ n))) :
    ∀ n ∈ (ω : V), extendedNonnegativeRealLE (p ‘ n) (q ‘ (e ‘ n)) := by
  have hE : ∀ n ∈ (ω : V), e ‘ n ∈ (ω : V) :=
    fun n hn ↦ range_subset_of_mem_function he _ (value_mem_range he hn)
  apply naturalNumber_induction
    (fun n ↦ extendedNonnegativeRealLE (p ‘ n) (q ‘ (e ‘ n))) (by definability)
  · rw [hp.2.2.1]
    exact zero_extendedNonnegativeRealLE
      (range_subset_of_mem_function hq.2.1 _ (value_mem_range hq.2.1 (hE 0 zero_mem_ω)))
  · intro n hn ih
    rw [hp.2.2.2 n hn]
    have hAdd := extendedNonnegativeRealLE_trans
      (extendedNonnegativeRealLE_add_right ih
        (range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hn)))
      (extendedNonnegativeRealLE_add_left
        (range_subset_of_mem_function hq.2.1 _ (value_mem_range hq.2.1 (hE n hn))) (hTerms n hn))
    rw [← hq.2.2.2 (e ‘ n) (hE n hn)] at hAdd
    exact extendedNonnegativeRealLE_trans hAdd
      (hq.index_mono _ (ω_succ_closed (hE n hn)) _ (hE _ (ω_succ_closed hn)) (hStep n hn))

theorem HasExtendedNonnegativeSum.subseries_le {a b s t e : V}
    (hs : HasExtendedNonnegativeSum b s) (ht : HasExtendedNonnegativeSum a t)
    (he : e ∈ (ω : V) ^ (ω : V))
    (hStep : ∀ n ∈ (ω : V), succ (e ‘ n) ⊆ e ‘ (succ n))
    (hTerms : ∀ n ∈ (ω : V), extendedNonnegativeRealLE (b ‘ n) (a ‘ (e ‘ n))) :
    extendedNonnegativeRealLE s t := by
  obtain ⟨p, hp, hSup⟩ := hs
  obtain ⟨q, hq, hTop⟩ := ht
  apply hSup.2
  refine ⟨hTop.1.1, ?_⟩
  intro x hx
  obtain ⟨n, hnx⟩ := mem_range_iff.mp hx
  have hn := (mem_of_mem_functions hp.2.1 hnx).1
  rw [← value_eq_of_kpair_mem hp.2.1 hnx]
  exact extendedNonnegativeRealLE_trans (hp.subseries_bound hq he hStep hTerms n hn)
    (hTop.1.2 _ (value_mem_range hq.2.1
      (range_subset_of_mem_function he _ (value_mem_range he hn))))

end LO.FirstOrder.SetTheory
