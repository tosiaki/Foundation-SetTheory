module

public import Foundation.FirstOrder.SetTheory.ExtendedNonnegativeSeries

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem extendedNonnegativeRealLE_add_right {x y z : V}
    (hxy : extendedNonnegativeRealLE x y) (hz : z ∈ (extendedNonnegativeReals : V)) :
    extendedNonnegativeRealLE (extendedNonnegativeRealAdd x z) (extendedNonnegativeRealAdd y z) := by
  rw [extendedNonnegativeRealAdd_comm hxy.1 hz,
    extendedNonnegativeRealAdd_comm hxy.2.1 hz]
  exact extendedNonnegativeRealLE_add_left hz hxy

theorem IsExtendedNonnegativePartialSumSequence.mono {a b p q : V}
    (hp : IsExtendedNonnegativePartialSumSequence a p)
    (hq : IsExtendedNonnegativePartialSumSequence b q)
    (hab : ∀ n ∈ (ω : V), extendedNonnegativeRealLE (a ‘ n) (b ‘ n)) :
    ∀ n ∈ (ω : V), extendedNonnegativeRealLE (p ‘ n) (q ‘ n) := by
  apply naturalNumber_induction (fun n ↦ extendedNonnegativeRealLE (p ‘ n) (q ‘ n))
    (by definability)
  · rw [hp.2.2.1, hq.2.2.1]
    exact extendedNonnegativeRealLE_refl zero_mem_extendedNonnegativeReals
  · intro n hn ih
    rw [hp.2.2.2 n hn, hq.2.2.2 n hn]
    exact extendedNonnegativeRealLE_trans
      (extendedNonnegativeRealLE_add_right ih
        (range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hn)))
      (extendedNonnegativeRealLE_add_left
        (range_subset_of_mem_function hq.2.1 _ (value_mem_range hq.2.1 hn)) (hab n hn))

theorem HasExtendedNonnegativeSum.mono {a b s t : V}
    (hs : HasExtendedNonnegativeSum a s) (ht : HasExtendedNonnegativeSum b t)
    (hab : ∀ n ∈ (ω : V), extendedNonnegativeRealLE (a ‘ n) (b ‘ n)) :
    extendedNonnegativeRealLE s t := by
  obtain ⟨p, hp, hSup⟩ := hs
  obtain ⟨q, hq, hTop⟩ := ht
  apply hSup.2
  refine ⟨hTop.1.1, ?_⟩
  intro z hz
  obtain ⟨n, hnz⟩ := mem_range_iff.mp hz
  have hn := (mem_of_mem_functions hp.2.1 hnz).1
  rw [← value_eq_of_kpair_mem hp.2.1 hnz]
  exact extendedNonnegativeRealLE_trans (hp.mono hq hab n hn)
    (hTop.1.2 _ (value_mem_range hq.2.1 hn))

theorem IsExtendedNonnegativePartialSumSequence.term_le_next {a p n : V}
    (hp : IsExtendedNonnegativePartialSumSequence a p) (hn : n ∈ (ω : V)) :
    extendedNonnegativeRealLE (a ‘ n) (p ‘ (succ n)) := by
  have ha := range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hn)
  have hpn := range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hn)
  rw [hp.2.2.2 n hn, extendedNonnegativeRealAdd_comm hpn ha]
  have hh := extendedNonnegativeRealLE_add_left ha (zero_extendedNonnegativeRealLE hpn)
  simpa only [extendedNonnegativeRealAdd_zero_right ha] using hh

theorem HasExtendedNonnegativeSum.term_le {a s n : V}
    (hs : HasExtendedNonnegativeSum a s) (hn : n ∈ (ω : V)) :
    extendedNonnegativeRealLE (a ‘ n) s := by
  obtain ⟨p, hp, hSup⟩ := hs
  exact extendedNonnegativeRealLE_trans (hp.term_le_next hn)
    (hSup.1.2 _ (value_mem_range hp.2.1 (ω_succ_closed hn)))

theorem HasExtendedNonnegativeSum.term_real_of_sum_real {a s n : V}
    (hs : HasExtendedNonnegativeSum a s) (hFinite : s ∈ (reals : V))
    (hn : n ∈ (ω : V)) : a ‘ n ∈ (reals : V) :=
  (hs.term_le hn).finite_of_right_real hFinite

end LO.FirstOrder.SetTheory
