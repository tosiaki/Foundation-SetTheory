module

public import Foundation.FirstOrder.SetTheory.ExtendedFiniteSumComparison

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Interchanging two adjacent terms preserves the finite sum through
those terms, including when one of the terms is infinity. -/
theorem IsExtendedNonnegativePartialSumSequence.adjacent_swap {a b p q k : V}
    (hp : IsExtendedNonnegativePartialSumSequence a p)
    (hq : IsExtendedNonnegativePartialSumSequence b q)
    (hk : k ∈ (ω : V)) (hPrefix : ∀ i ∈ k, a ‘ i = b ‘ i)
    (hFirst : b ‘ k = a ‘ (succ k)) (hSecond : b ‘ (succ k) = a ‘ k) :
    p ‘ (succ (succ k)) = q ‘ (succ (succ k)) := by
  have hpk := range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hk)
  have hak := range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hk)
  have has := range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 (ω_succ_closed hk))
  have hEq := hp.prefix_eq hq hk hPrefix
  rw [hp.2.2.2 (succ k) (ω_succ_closed hk), hq.2.2.2 (succ k) (ω_succ_closed hk),
    hp.2.2.2 k hk, hq.2.2.2 k hk, hFirst, hSecond, ← hEq,
    extendedNonnegativeRealAdd_assoc hpk hak has,
    extendedNonnegativeRealAdd_assoc hpk has hak,
    extendedNonnegativeRealAdd_comm hak has]

/-- Once two running sums agree, equal subsequent terms preserve that
agreement. This lets finite reordering arguments ignore all later padding. -/
theorem IsExtendedNonnegativePartialSumSequence.tail_eq {a b p q K : V}
    (hp : IsExtendedNonnegativePartialSumSequence a p)
    (hq : IsExtendedNonnegativePartialSumSequence b q)
    (hK : K ∈ (ω : V)) (hAt : p ‘ K = q ‘ K)
    (hTail : ∀ i ∈ (ω : V), K ⊆ i → a ‘ i = b ‘ i) :
    ∀ n ∈ (ω : V), K ⊆ n → p ‘ n = q ‘ n := by
  apply naturalNumber_induction (fun n ↦ K ⊆ n → p ‘ n = q ‘ n) (by definability)
  · intro hSub
    have hEq : K = 0 := subset_antisymm hSub (empty_subset K)
    exact hEq ▸ hAt
  · intro n hn ih hSub
    rcases IsOrdinal.ω.trichotomy K hK n hn with hLt | hEq | hGt
    · have hKn : K ⊆ n := (IsOrdinal.nat hn).transitive _ hLt
      rw [hp.2.2.2 n hn, hq.2.2.2 n hn, ih hKn, hTail n hn hKn]
    · have hKn : K ⊆ n := hEq ▸ subset_refl K
      rw [hp.2.2.2 n hn, hq.2.2.2 n hn, ih hKn, hTail n hn hKn]
    · have hEq : K = succ n := subset_antisymm hSub
        (by letI := IsOrdinal.nat hK; letI := IsOrdinal.nat hn
            exact IsOrdinal.succ_subset_of_mem hGt)
      exact hEq ▸ hAt

theorem IsExtendedNonnegativePartialSumSequence.adjacent_swap_at_later_index
    {a b p q k N : V}
    (hp : IsExtendedNonnegativePartialSumSequence a p)
    (hq : IsExtendedNonnegativePartialSumSequence b q)
    (hk : k ∈ (ω : V)) (hN : N ∈ (ω : V)) (hBound : succ (succ k) ⊆ N)
    (hPrefix : ∀ i ∈ k, a ‘ i = b ‘ i)
    (hFirst : b ‘ k = a ‘ (succ k)) (hSecond : b ‘ (succ k) = a ‘ k)
    (hTail : ∀ i ∈ (ω : V), succ (succ k) ⊆ i → a ‘ i = b ‘ i) :
    p ‘ N = q ‘ N :=
  hp.tail_eq hq (ω_succ_closed (ω_succ_closed hk))
    (hp.adjacent_swap hq hk hPrefix hFirst hSecond) hTail N hN hBound

end LO.FirstOrder.SetTheory
