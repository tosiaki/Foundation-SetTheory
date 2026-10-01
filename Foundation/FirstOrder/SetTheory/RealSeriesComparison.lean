module

public import Foundation.FirstOrder.SetTheory.RealSeries

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsRealPartialSumSequence.mono {a b p q : V}
    (hp : IsRealPartialSumSequence a p) (hq : IsRealPartialSumSequence b q)
    (hab : ∀ n ∈ (ω : V), realLE (a ‘ n) (b ‘ n)) :
    ∀ n ∈ (ω : V), realLE (p ‘ n) (q ‘ n) := by
  apply naturalNumber_induction (fun n ↦ realLE (p ‘ n) (q ‘ n)) (by definability)
  · rw [hp.2.2.1, hq.2.2.1]
    exact realLE_refl realZero_mem_reals
  · intro n hn ih
    rw [hp.2.2.2 n hn, hq.2.2.2 n hn]
    exact realLE_trans
      (realLE_add_right ih (range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hn)))
      (realLE_add_left (range_subset_of_mem_function hq.2.1 _ (value_mem_range hq.2.1 hn)) (hab n hn))

theorem HasNonnegativeRealSum.mono {a b s t : V}
    (ha : HasNonnegativeRealSum a s) (hb : HasNonnegativeRealSum b t)
    (hab : ∀ n ∈ (ω : V), realLE (a ‘ n) (b ‘ n)) : realLE s t := by
  obtain ⟨p, hp, hs⟩ := ha.2
  obtain ⟨q, hq, ht⟩ := hb.2
  apply hs.2
  refine ⟨ht.1.1, ?_⟩
  intro z hz
  obtain ⟨n, hnz⟩ := mem_range_iff.mp hz
  have hn := (mem_of_mem_functions hp.2.1 hnz).1
  rw [← value_eq_of_kpair_mem hp.2.1 hnz]
  exact realLE_trans (hp.mono hq hab n hn) (ht.1.2 _ (value_mem_range hq.2.1 hn))

end LO.FirstOrder.SetTheory
