module

public import Foundation.FirstOrder.SetTheory.Topology

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- An upper-factor perturbation with a positive error budget for the other
factor. Using x+1 as denominator treats zero factors uniformly. -/
theorem realMul_upper_factor_approximation {x y ε : V}
    (hx : realLE realZero x) (hy : realLE realZero y) (hε : realLT realZero ε) :
    ∃ z δ : V, realLT realZero z ∧ realLT y z ∧ realLT realZero δ ∧
      ∀ u : V, realLT u (realAdd x δ) →
        realLT (realMul u z) (realAdd (realMul x y) ε) := by
  let e := realMul ε (realHalf : V)
  have he : realLT realZero e := realMul_pos hε realHalf_pos
  have heTwo : realAdd e e = ε := realMul_half_add_self hε.2.1
  let a := realAdd x (realOne : V)
  have hxa : realLT x a := by
    simpa only [a, realAdd_zero_right hx.2.1] using
      realLT_add_left hx.2.1 (realZero_lt_realOne (V := V))
  have ha : realLT realZero a := realLT_of_realLE_of_realLT hx hxa
  have hia := realInv_pos ha
  let t := realMul e (realInv a)
  have ht : realLT realZero t := realMul_pos he hia
  have hat : realMul a t = e := by
    change realMul a (realMul e (realInv a)) = e
    rw [← realMul_assoc ha.2.1 he.2.1 hia.2.1,
      realMul_comm ha.2.1 he.2.1, realMul_assoc he.2.1 ha.2.1 hia.2.1,
      realMul_inv_right ha.2.1 (real_ne_zero_of_pos ha), realMul_one_right he.2.1]
  have hxt : realLE (realMul x t) e := by
    simpa only [hat] using realLE_mul_right_of_pos (realLE_of_realLT hxa) ht
  let z := realAdd y t
  have hyz : realLT y z := by
    simpa only [z, realAdd_zero_right hy.2.1] using realLT_add_left hy.2.1 ht
  have hz : realLT realZero z := realLT_of_realLE_of_realLT hy hyz
  have hiz := realInv_pos hz
  let δ := realMul e (realInv z)
  have hδ : realLT realZero δ := realMul_pos he hiz
  have hδz : realMul δ z = e := by
    change realMul (realMul e (realInv z)) z = e
    rw [realMul_assoc he.2.1 hiz.2.1 hz.2.1,
      realMul_inv_left hz.2.1 (real_ne_zero_of_pos hz), realMul_one_right he.2.1]
  have hxy : realMul x y ∈ (reals : V) := realMul_mem_reals hx.2.1 hy.2.1
  have hxz : realLE (realMul x z) (realAdd (realMul x y) e) := by
    change realLE (realMul x (realAdd y t)) _
    rw [realMul_distrib_right hx.2.1 hy.2.1 ht.2.1]
    exact realLE_add_left hxy hxt
  have hBound : realLE (realMul (realAdd x δ) z) (realAdd (realMul x y) ε) := by
    rw [realMul_distrib_left hx.2.1 hδ.2.1 hz.2.1, hδz]
    simpa only [realAdd_assoc hxy he.2.1 he.2.1, heTwo] using realLE_add_right hxz he.2.1
  refine ⟨z, δ, hz, hyz, hδ, ?_⟩
  intro u hu
  exact realLT_of_realLT_of_realLE (realLT_mul_right_of_pos hu hz) hBound

/-- A lower-factor perturbation leaves a positive error budget for an
approximation from below of the other factor. -/
theorem realMul_lower_factor_approximation {x y ε : V}
    (hx : realLT realZero x) (hy : realLT realZero y) (hε : realLT realZero ε) :
    ∃ z δ : V, realLT realZero z ∧ realLT z y ∧ realLT realZero δ ∧
      ∀ u ∈ (reals : V), realLT x (realAdd u δ) →
        realLT (realMul x y) (realAdd (realMul u z) ε) := by
  let e := realMul ε (realHalf : V)
  have he : realLT realZero e := realMul_pos hε realHalf_pos
  have heTwo : realAdd e e = ε := realMul_half_add_self hε.2.1
  have hix := realInv_pos hx
  let q := realMul e (realInv x)
  have hq : realLT realZero q := realMul_pos he hix
  have hxq : realMul x q = e := by
    change realMul x (realMul e (realInv x)) = e
    rw [← realMul_assoc hx.2.1 he.2.1 hix.2.1,
      realMul_comm hx.2.1 he.2.1, realMul_assoc he.2.1 hx.2.1 hix.2.1,
      realMul_inv_right hx.2.1 (real_ne_zero_of_pos hx), realMul_one_right he.2.1]
  let h := realMul y (realHalf : V)
  have hh : realLT realZero h := realMul_pos hy realHalf_pos
  let t := realMin h q
  have ht : realLT realZero t := realMin_pos hh hq
  have hty : realLT t y := realLT_of_realLE_of_realLT
    (realMin_le_left hh.2.1 hq.2.1) (realMul_half_lt_self hy)
  have hxt : realLE (realMul x t) e := by
    simpa only [hxq] using realLE_mul_left_of_pos hx (realMin_le_right hh.2.1 hq.2.1)
  let z := realAdd y (realNeg t)
  have hzR : z ∈ (reals : V) := realAdd_mem_reals hy.2.1 (realNeg_mem_reals ht.2.1)
  have hz : realLT realZero z := (realLT_iff_realZero_LT_add_neg ht.2.1 hy.2.1).mp hty
  have hneg : realLT (realNeg t) realZero := by
    simpa only [realAdd_zero_left (realNeg_mem_reals ht.2.1),
      realAdd_right_neg ht.2.1] using realLT_add_right ht (realNeg_mem_reals ht.2.1)
  have hzy : realLT z y := by
    simpa only [z, realAdd_zero_right hy.2.1] using realLT_add_left hy.2.1 hneg
  have hiz := realInv_pos hz
  let δ := realMul e (realInv z)
  have hδ : realLT realZero δ := realMul_pos he hiz
  have hδz : realMul δ z = e := by
    change realMul (realMul e (realInv z)) z = e
    rw [realMul_assoc he.2.1 hiz.2.1 hzR,
      realMul_inv_left hzR (real_ne_zero_of_pos hz), realMul_one_right he.2.1]
  have hRecover : realAdd z t = y := realAdd_neg_add_right hy.2.1 ht.2.1
  have hxy : realLE (realMul x y) (realAdd (realMul x z) e) := by
    have h := realLE_add_left (realMul_mem_reals hx.2.1 hzR) hxt
    rw [← realMul_distrib_right hx.2.1 hzR ht.2.1, hRecover] at h
    exact h
  refine ⟨z, δ, hz, hzy, hδ, ?_⟩
  intro u hu hxu
  have hStep := realLT_mul_right_of_pos hxu hz
  rw [realMul_distrib_left hu hδ.2.1 hzR, hδz] at hStep
  have hAdd := realLT_add_right hStep he.2.1
  have huMul : realMul u z ∈ (reals : V) := realMul_mem_reals hu hzR
  have hBound : realLT (realAdd (realMul x z) e) (realAdd (realMul u z) ε) := by
    simpa only [realAdd_assoc huMul he.2.1 he.2.1, heTwo] using hAdd
  exact realLT_of_realLE_of_realLT hxy hBound

end LO.FirstOrder.SetTheory
