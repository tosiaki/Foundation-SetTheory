module

public import Foundation.FirstOrder.SetTheory.RealSeries
public import Foundation.FirstOrder.SetTheory.NonprincipalMeasure

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

instance realMulNonneg.definable : ℒₛₑₜ-function₂[V] realMulNonneg := by
  have hd : ℒₛₑₜ-relation₃[V] (fun z x y ↦ ∀ p, p ∈ z ↔
      p ∈ (rationals : V) ∧ (rationalLT p (rationalOfNat (0 : V)) ∨
        ∃ a, a ∈ x ∧ rationalPos a ∧ ∃ b, b ∈ y ∧ rationalPos b ∧ rationalLT p (rationalMul a b))) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = realMulNonneg (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_realMulNonneg_iff]

instance realMul.definable : ℒₛₑₜ-function₂[V] realMul := by
  have hd : ℒₛₑₜ-relation₃[V] (fun z x y ↦
      (realLE realZero x ∧ realLE realZero y ∧ z = realMulNonneg x y) ∨
      (realLE realZero x ∧ ¬ realLE realZero y ∧ z = realNeg (realMulNonneg x (realNeg y))) ∨
      (¬ realLE realZero x ∧ realLE realZero y ∧ z = realNeg (realMulNonneg (realNeg x) y)) ∨
      (¬ realLE realZero x ∧ ¬ realLE realZero y ∧ z = realMulNonneg (realNeg x) (realNeg y))) := by
    unfold realZero
    definability
  apply hd.of_iff
  intro v
  change v 0 = realMul (v 1) (v 2) ↔ _
  by_cases hx : realLE realZero (v 1) <;> by_cases hy : realLE realZero (v 2) <;>
    simp [realMul, hx, hy]

theorem realInv_pos {r : V} (hr : realLT realZero r) : realLT realZero (realInv r) := by
  have hne : r ≠ realZero := fun he ↦ (ssubset_def.mp hr.2.2).2 he.symm
  have hle : realLE realZero (realInv r) := by
    rw [realInv_eq_realInvPos_of_nonneg (realLE_of_realLT hr)]
    exact realZero_le_realInvPos hr
  apply realLT_of_realLE_of_ne hle
  intro he
  have hh := realMul_inv_left hr.2.1 hne
  rw [← he, realMul_zero_left hr.2.1] at hh
  exact realOne_ne_realZero hh.symm

/-- Positive multiplication preserves nonnegative series and their sums. -/
theorem HasNonnegativeRealSum.scale {a s r b : V} (h : HasNonnegativeRealSum a s)
    (hr : realLT realZero r) (hb : b ∈ (reals : V) ^ (ω : V))
    (hbv : ∀ n ∈ (ω : V), b ‘ n = realMul r (a ‘ n)) :
    HasNonnegativeRealSum b (realMul r s) := by
  obtain ⟨p, hp, hs⟩ := h.2
  have hpR (n : V) (hn : n ∈ (ω : V)) : p ‘ n ∈ (reals : V) :=
    range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hn)
  obtain ⟨q, hq, hgraph⟩ := graph_exists_mem_function_of_definableFunction (ω : V) reals
    (fun n ↦ realMul r (p ‘ n)) (by definability)
    (fun n hn ↦ realMul_mem_reals hr.2.1 (hpR n hn))
  have hqv (n : V) (hn : n ∈ (ω : V)) : q ‘ n = realMul r (p ‘ n) :=
    value_eq_of_kpair_mem hq ((hgraph n hn _).mpr rfl)
  have hpartials : IsRealPartialSumSequence b q := by
    refine ⟨hb, hq, ?_, ?_⟩
    · rw [hqv 0 zero_mem_ω, hp.2.2.1, realMul_zero_right]
    · intro n hn
      rw [hqv (succ n) (ω_succ_closed hn), hp.2.2.2 n hn, hqv n hn, hbv n hn]
      exact realMul_distrib_right hr.2.1 (hpR n hn) (h.1 n hn).2.1
  have hne : r ≠ realZero := fun he ↦ (ssubset_def.mp hr.2.2).2 he.symm
  have hi := realInv_pos hr
  have hcancel (x : V) (hx : x ∈ (reals : V)) : realMul (realInv r) (realMul r x) = x := by
    rw [← realMul_assoc hi.2.1 hr.2.1 hx, realMul_inv_left hr.2.1 hne, realMul_one_left hx]
  have hcancel' (x : V) (hx : x ∈ (reals : V)) : realMul r (realMul (realInv r) x) = x := by
    rw [← realMul_assoc hr.2.1 hi.2.1 hx, realMul_inv_right hr.2.1 hne, realMul_one_left hx]
  refine ⟨?_, q, hpartials, ⟨realMul_mem_reals hr.2.1 hs.1.1, ?_⟩, ?_⟩
  · intro n hn
    rw [hbv n hn]
    have hh := realLE_mul_left_of_pos hr (h.1 n hn)
    simpa only [realMul_zero_right] using hh
  · intro z hz
    obtain ⟨n, hnz⟩ := mem_range_iff.mp hz
    have hn := (mem_of_mem_functions hq hnz).1
    rw [← value_eq_of_kpair_mem hq hnz, hqv n hn]
    exact realLE_mul_left_of_pos hr (hs.1.2 _ (value_mem_range hp.2.1 hn))
  · intro u hu
    have hup : IsUpperBound (range p) (realMul (realInv r) u) := by
      refine ⟨realMul_mem_reals hi.2.1 hu.1, ?_⟩
      intro z hz
      obtain ⟨n, hnz⟩ := mem_range_iff.mp hz
      have hn := (mem_of_mem_functions hp.2.1 hnz).1
      have hh := realLE_mul_left_of_pos hi (hu.2 _ (value_mem_range hq hn))
      rw [hqv n hn, hcancel _ (hpR n hn), value_eq_of_kpair_mem hp.2.1 hnz] at hh
      exact hh
    have hh := realLE_mul_left_of_pos hr (hs.2 _ hup)
    simpa only [hcancel' u hu.1] using hh

end LO.FirstOrder.SetTheory
