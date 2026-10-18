module

public import Foundation.FirstOrder.SetTheory.OuterMeasurePositiveBounds
public import Foundation.FirstOrder.SetTheory.Topology

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A positive scale makes a nonnegative finite coefficient fit any
positive budget. Adding one to the denominator treats zero coefficients
uniformly and avoids a separate degenerate case. -/
private theorem exists_real_positive_scale_le {L ε : V}
    (hL : realLE realZero L) (hε : realLT realZero ε) :
    ∃ r, realLT realZero r ∧ realLE (realMul r L) ε := by
  let D := realAdd L realOne
  have hDPos : realLT realZero D := by
    apply realLT_of_realLT_of_realLE realZero_lt_realOne
    simpa only [D, realAdd_zero_left realOne_mem_reals] using
      realLE_add_right hL realOne_mem_reals
  have hLD : realLE L D := by
    simpa only [D, realAdd_zero_right hL.2.1] using
      realLE_add_left hL.2.1 realZero_le_realOne
  let r := realMul ε (realInv D)
  have hr : realLT realZero r := realMul_pos hε (realInv_pos hDPos)
  have hCancel : realMul r D = ε := by
    dsimp [r]
    rw [realMul_assoc hε.2.1 (realInv_pos hDPos).2.1 hDPos.2.1,
      realMul_inv_left hDPos.2.1 (real_ne_zero_of_pos hDPos),
      realMul_one_right hε.2.1]
  have hScaled := realLE_mul_left_of_pos hr hLD
  rw [hCancel] at hScaled
  exact ⟨r, hr, hScaled⟩

/-- An extended nonnegative value bounded by two independently shrinkable
finite nonnegative coefficient budgets is zero. This is a scalar order
argument, not an assumed integration or limiting theorem. Infinity is
excluded by the same positive bounds, and zero coefficients need no branch. -/
theorem extendedNonnegativeReal_eq_zero_of_two_parameter_bound {z L M : V}
    (hz : z ∈ (extendedNonnegativeReals : V))
    (hL : realLE realZero L) (hM : realLE realZero M)
    (hBound : ∀ r, realLT realZero r → ∀ t, realLT realZero t →
      extendedNonnegativeRealLE z
        (realAdd (realMul r L) (realMul M t))) : z = realZero := by
  apply extendedNonnegativeReal_eq_zero_of_le_all_positive hz
  intro η hη
  let b := realMul η realHalf
  have hb : realLT realZero b := realMul_pos hη realHalf_pos
  obtain ⟨r, hr, hRB⟩ := exists_real_positive_scale_le hL hb
  obtain ⟨t, ht, hTM⟩ := exists_real_positive_scale_le hM hb
  have hMT : realLE (realMul M t) b := by
    simpa only [realMul_comm ht.2.1 hM.2.1] using hTM
  have hFinal : realLE (realAdd (realMul r L) (realMul M t)) η := by
    have hFirst := realLE_add_right hRB (realMul_mem_reals hM.2.1 ht.2.1)
    have hSecond := realLE_add_left hb.2.1 hMT
    simpa only [b, realMul_half_add_self hη.2.1] using realLE_trans hFirst hSecond
  have hProfile := hBound r hr t ht
  exact extendedNonnegativeRealLE_trans hProfile
    ⟨hProfile.2.1, mem_extendedNonnegativeReals.mpr (Or.inr (realLE_of_realLT hη)), hFinal.2.2⟩

end LO.FirstOrder.SetTheory
