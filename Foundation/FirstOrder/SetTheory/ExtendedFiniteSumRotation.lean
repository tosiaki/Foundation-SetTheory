module

public import Foundation.FirstOrder.SetTheory.ExtendedFiniteSumComparison

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Split off the first term of a finite sum. The shifted witness only
needs to agree with the original terms up to the finite endpoint. -/
theorem IsExtendedNonnegativePartialSumSequence.prefix_shift {a b p q N : V}
    (hp : IsExtendedNonnegativePartialSumSequence a p)
    (hq : IsExtendedNonnegativePartialSumSequence b q)
    (hN : N ∈ (ω : V)) (hShift : ∀ i ∈ N, b ‘ i = a ‘ (succ i)) :
    p ‘ (succ N) = extendedNonnegativeRealAdd (a ‘ (0 : V)) (q ‘ N) := by
  have ha0 := range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 zero_mem_ω)
  have h : ∀ n ∈ (ω : V), n ⊆ N →
      p ‘ (succ n) = extendedNonnegativeRealAdd (a ‘ (0 : V)) (q ‘ n) := by
    apply naturalNumber_induction
      (fun n ↦ n ⊆ N → p ‘ (succ n) = extendedNonnegativeRealAdd (a ‘ (0 : V)) (q ‘ n))
      (by definability)
    · intro _
      rw [hp.2.2.2 0 zero_mem_ω, hp.2.2.1, hq.2.2.1,
        extendedNonnegativeRealAdd_comm zero_mem_extendedNonnegativeReals ha0]
    · intro n hn ih hSub
      have hnN : n ∈ N := hSub n (mem_succ_self n)
      have hnSub : n ⊆ N := fun x hx ↦ hSub x (mem_succ_iff.mpr (Or.inr hx))
      rw [hp.2.2.2 (succ n) (ω_succ_closed hn), ih hnSub, hq.2.2.2 n hn, hShift n hnN]
      exact extendedNonnegativeRealAdd_assoc ha0
        (range_subset_of_mem_function hq.2.1 _ (value_mem_range hq.2.1 hn))
        (range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 (ω_succ_closed hn)))
  exact h N hN (subset_refl N)

/-- Moving the first term to the end of a finite nonempty block
preserves the sum, without any finiteness assumption on the values. -/
theorem IsExtendedNonnegativePartialSumSequence.prefix_rotate {a b p q N : V}
    (hp : IsExtendedNonnegativePartialSumSequence a p)
    (hq : IsExtendedNonnegativePartialSumSequence b q)
    (hN : N ∈ (ω : V))
    (hShift : ∀ i ∈ N, b ‘ i = a ‘ (succ i)) (hLast : b ‘ N = a ‘ (0 : V)) :
    p ‘ (succ N) = q ‘ (succ N) := by
  have ha0 := range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 zero_mem_ω)
  have hqN := range_subset_of_mem_function hq.2.1 _ (value_mem_range hq.2.1 hN)
  rw [hp.prefix_shift hq hN hShift, hq.2.2.2 N hN, hLast,
    extendedNonnegativeRealAdd_comm ha0 hqN]

/-- Deleting the first term cannot increase the series sum. -/
theorem HasExtendedNonnegativeSum.shift_le {a b s t : V}
    (hs : HasExtendedNonnegativeSum a s) (ht : HasExtendedNonnegativeSum b t)
    (hShift : ∀ i ∈ (ω : V), b ‘ i = a ‘ (succ i)) :
    extendedNonnegativeRealLE t s := by
  obtain ⟨p, hp, hSup⟩ := hs
  obtain ⟨q, hq, hTop⟩ := ht
  apply hTop.2
  refine ⟨hSup.1.1, ?_⟩
  intro x hx
  obtain ⟨n, hnx⟩ := mem_range_iff.mp hx
  have hn := (mem_of_mem_functions hq.2.1 hnx).1
  rw [← value_eq_of_kpair_mem hq.2.1 hnx]
  have hEq := hp.prefix_shift hq hn (fun i hi ↦ hShift i (IsOrdinal.ω.transitive _ hn _ hi))
  have hqn := range_subset_of_mem_function hq.2.1 _ (value_mem_range hq.2.1 hn)
  have ha0 := range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 zero_mem_ω)
  have hBound := extendedNonnegativeRealLE_add_left hqn (zero_extendedNonnegativeRealLE ha0)
  rw [extendedNonnegativeRealAdd_zero_right hqn,
    extendedNonnegativeRealAdd_comm hqn ha0, ← hEq] at hBound
  exact extendedNonnegativeRealLE_trans hBound
    (hSup.1.2 _ (value_mem_range hp.2.1 (ω_succ_closed hn)))

end LO.FirstOrder.SetTheory
