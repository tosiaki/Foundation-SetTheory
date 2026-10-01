module

public import Foundation.FirstOrder.SetTheory.RealPartialSums

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem hasNonnegativeRealSum_zero {a : V} (ha : a ∈ (reals : V) ^ (ω : V))
    (hz : ∀ n ∈ (ω : V), a ‘ n = realZero) : HasNonnegativeRealSum a realZero := by
  obtain ⟨p, hp⟩ := exists_realPartialSumSequence ha
  have hv : ∀ n ∈ (ω : V), p ‘ n = realZero := by
    apply naturalNumber_induction (fun n ↦ p ‘ n = realZero) (by unfold realZero; definability)
    · exact hp.2.2.1
    · intro n hn ih
      rw [hp.2.2.2 n hn, hz n hn, realAdd_zero_right
        (range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hn)), ih]
  refine ⟨fun n hn ↦ ?_, p, hp, ⟨realZero_mem_reals, ?_⟩, ?_⟩
  · rw [hz n hn]; exact realLE_refl realZero_mem_reals
  · intro z hzR
    obtain ⟨n, hnz⟩ := mem_range_iff.mp hzR
    have hn := (mem_of_mem_functions hp.2.1 hnz).1
    rw [← value_eq_of_kpair_mem hp.2.1 hnz, hv n hn]
    exact realLE_refl realZero_mem_reals
  · intro u hu
    have hh := hu.2 _ (value_mem_range hp.2.1 zero_mem_ω)
    simpa only [hp.2.2.1] using hh

theorem hasNonnegativeRealSum_single_one {a k : V}
    (ha : a ∈ (reals : V) ^ (ω : V)) (hk : k ∈ (ω : V))
    (hak : a ‘ k = realOne)
    (hz : ∀ n ∈ (ω : V), n ≠ k → a ‘ n = realZero) :
    HasNonnegativeRealSum a realOne := by
  classical
  obtain ⟨p, hp⟩ := exists_realPartialSumSequence ha
  have hv : ∀ n ∈ (ω : V),
      (k ∈ n → p ‘ n = realOne) ∧ (k ∉ n → p ‘ n = realZero) := by
    apply naturalNumber_induction (fun n ↦
      (k ∈ n → p ‘ n = realOne) ∧ (k ∉ n → p ‘ n = realZero)) (by
        unfold realOne realZero; definability)
    · exact ⟨fun hh ↦ (not_mem_empty hh).elim, fun _ ↦ hp.2.2.1⟩
    · intro n hn ih
      by_cases hnk : n = k
      · subst n
        have he : p ‘ (succ k) = realOne := by
          rw [hp.2.2.2 k hk, ih.2 (mem_irrefl k), hak, realAdd_zero_left realOne_mem_reals]
        exact ⟨fun _ ↦ he, fun hh ↦ (hh (mem_succ_self k)).elim⟩
      have he : p ‘ (succ n) = p ‘ n := by
        rw [hp.2.2.2 n hn, hz n hn hnk, realAdd_zero_right
          (range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hn))]
      constructor
      · intro hkn
        rw [he]
        exact ih.1 ((mem_succ_iff.mp hkn).resolve_left (Ne.symm hnk))
      · intro hkn
        rw [he]
        exact ih.2 (fun hh ↦ hkn (mem_succ_iff.mpr (Or.inr hh)))
  refine ⟨?_, p, hp, ⟨realOne_mem_reals, ?_⟩, ?_⟩
  · intro n hn
    by_cases he : n = k
    · subst n; rw [hak]; exact realZero_le_realOne
    · rw [hz n hn he]; exact realLE_refl realZero_mem_reals
  · intro z hzR
    obtain ⟨n, hnz⟩ := mem_range_iff.mp hzR
    have hn := (mem_of_mem_functions hp.2.1 hnz).1
    rw [← value_eq_of_kpair_mem hp.2.1 hnz]
    by_cases hkn : k ∈ n
    · rw [(hv n hn).1 hkn]; exact realLE_refl realOne_mem_reals
    · rw [(hv n hn).2 hkn]; exact realZero_le_realOne
  · intro u hu
    have hh := hu.2 _ (value_mem_range hp.2.1 (ω_succ_closed hk))
    simpa only [(hv (succ k) (ω_succ_closed hk)).1 (mem_succ_self k)] using hh

end LO.FirstOrder.SetTheory
