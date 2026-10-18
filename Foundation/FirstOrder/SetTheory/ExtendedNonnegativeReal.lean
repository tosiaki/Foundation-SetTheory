module

public import Foundation.FirstOrder.SetTheory.Real

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Positive infinity is the full rational lower cut. Finite values retain
their existing Dedekind-cut representation. -/
noncomputable def nonnegativeRealInfinity : V := rationals

instance nonnegativeRealInfinity.definable :
    ℒₛₑₜ-predicate[V] (· = (nonnegativeRealInfinity : V)) := by
  unfold nonnegativeRealInfinity
  definability

noncomputable def extendedNonnegativeReals : V :=
  {x ∈ ℘ (rationals : V); x = nonnegativeRealInfinity ∨ realLE realZero x}

instance extendedNonnegativeReals.definable :
    ℒₛₑₜ-predicate[V] (· = (extendedNonnegativeReals : V)) := by
  unfold extendedNonnegativeReals realZero
  definability

@[simp] theorem mem_extendedNonnegativeReals {x : V} :
    x ∈ (extendedNonnegativeReals : V) ↔
      x = nonnegativeRealInfinity ∨ realLE realZero x := by
  constructor
  · exact fun hx ↦ (mem_sep_iff.mp hx).2
  · intro hx
    refine mem_sep_iff.mpr ⟨mem_power_iff.mpr ?_, hx⟩
    rcases hx with rfl | hx
    · exact subset_refl _
    · exact subset_rationals_of_mem_reals hx.2.1

theorem nonnegativeRealInfinity_not_real :
    (nonnegativeRealInfinity : V) ∉ (reals : V) := by
  intro h
  obtain ⟨q, hq, hn⟩ := exists_not_mem_of_mem_reals h
  exact hn hq

theorem ne_nonnegativeRealInfinity_of_real {x : V} (hx : x ∈ (reals : V)) :
    x ≠ nonnegativeRealInfinity := fun he ↦ nonnegativeRealInfinity_not_real (he ▸ hx)

@[simp] theorem infinity_mem_extendedNonnegativeReals :
    (nonnegativeRealInfinity : V) ∈ (extendedNonnegativeReals : V) :=
  mem_extendedNonnegativeReals.mpr (Or.inl rfl)

@[simp] theorem zero_mem_extendedNonnegativeReals :
    (realZero : V) ∈ (extendedNonnegativeReals : V) :=
  mem_extendedNonnegativeReals.mpr (Or.inr (realLE_refl realZero_mem_reals))

/-- Extended order agrees with inclusion of lower cuts. -/
def extendedNonnegativeRealLE (x y : V) : Prop :=
  x ∈ (extendedNonnegativeReals : V) ∧ y ∈ (extendedNonnegativeReals : V) ∧ x ⊆ y

instance extendedNonnegativeRealLE.definable : ℒₛₑₜ-relation[V] extendedNonnegativeRealLE := by
  unfold extendedNonnegativeRealLE
  definability

theorem extendedNonnegativeRealLE_refl {x : V} (hx : x ∈ (extendedNonnegativeReals : V)) :
    extendedNonnegativeRealLE x x := ⟨hx, hx, subset_refl x⟩

theorem extendedNonnegativeRealLE_trans {x y z : V}
    (hxy : extendedNonnegativeRealLE x y) (hyz : extendedNonnegativeRealLE y z) :
    extendedNonnegativeRealLE x z := ⟨hxy.1, hyz.2.1, subset_trans hxy.2.2 hyz.2.2⟩

theorem extendedNonnegativeRealLE_antisymm {x y : V}
    (hxy : extendedNonnegativeRealLE x y) (hyx : extendedNonnegativeRealLE y x) : x = y :=
  subset_antisymm hxy.2.2 hyx.2.2

theorem extendedNonnegativeRealLE_infinity {x : V} (hx : x ∈ (extendedNonnegativeReals : V)) :
    extendedNonnegativeRealLE x nonnegativeRealInfinity :=
  ⟨hx, infinity_mem_extendedNonnegativeReals, mem_power_iff.mp (mem_sep_iff.mp hx).1⟩

theorem zero_extendedNonnegativeRealLE {x : V} (hx : x ∈ (extendedNonnegativeReals : V)) :
    extendedNonnegativeRealLE realZero x := by
  refine ⟨zero_mem_extendedNonnegativeReals, hx, ?_⟩
  rcases mem_extendedNonnegativeReals.mp hx with rfl | hx
  · exact subset_rationals_of_mem_reals realZero_mem_reals
  · exact hx.2.2

/-- Addition has infinity absorbing and otherwise uses existing real addition. -/
noncomputable def extendedNonnegativeRealAdd (x y : V) : V := by
  classical
  exact if x = nonnegativeRealInfinity ∨ y = nonnegativeRealInfinity
    then nonnegativeRealInfinity else realAdd x y

instance extendedNonnegativeRealAdd.definable : ℒₛₑₜ-function₂[V] extendedNonnegativeRealAdd := by
  have h : ℒₛₑₜ-relation₃[V] (fun z x y ↦
    ((x = nonnegativeRealInfinity ∨ y = nonnegativeRealInfinity) ∧ z = nonnegativeRealInfinity) ∨
    (¬(x = nonnegativeRealInfinity ∨ y = nonnegativeRealInfinity) ∧ z = realAdd x y)) := by definability
  apply h.of_iff
  intro v
  change v 0 = extendedNonnegativeRealAdd (v 1) (v 2) ↔ _
  unfold extendedNonnegativeRealAdd
  split_ifs <;> simp_all

@[simp] theorem extendedNonnegativeRealAdd_infinity_left (y : V) :
    extendedNonnegativeRealAdd nonnegativeRealInfinity y = nonnegativeRealInfinity := by
  simp [extendedNonnegativeRealAdd]

@[simp] theorem extendedNonnegativeRealAdd_infinity_right (x : V) :
    extendedNonnegativeRealAdd x nonnegativeRealInfinity = nonnegativeRealInfinity := by
  simp [extendedNonnegativeRealAdd]

theorem extendedNonnegativeRealAdd_eq_realAdd {x y : V}
    (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) :
    extendedNonnegativeRealAdd x y = realAdd x y := by
  simp [extendedNonnegativeRealAdd, ne_nonnegativeRealInfinity_of_real hx,
    ne_nonnegativeRealInfinity_of_real hy]

theorem extendedNonnegativeRealAdd_mem {x y : V}
    (hx : x ∈ (extendedNonnegativeReals : V)) (hy : y ∈ (extendedNonnegativeReals : V)) :
    extendedNonnegativeRealAdd x y ∈ (extendedNonnegativeReals : V) := by
  rcases mem_extendedNonnegativeReals.mp hx with rfl | hx
  · simpa using infinity_mem_extendedNonnegativeReals (V := V)
  rcases mem_extendedNonnegativeReals.mp hy with rfl | hy
  · simpa using infinity_mem_extendedNonnegativeReals (V := V)
  rw [extendedNonnegativeRealAdd_eq_realAdd hx.2.1 hy.2.1]
  apply mem_extendedNonnegativeReals.mpr
  apply Or.inr
  have hh := realLE_trans (realLE_add_right hx realZero_mem_reals)
    (realLE_add_left hx.2.1 hy)
  simpa only [realAdd_zero_right realZero_mem_reals] using hh

theorem extendedNonnegativeRealAdd_comm {x y : V}
    (hx : x ∈ (extendedNonnegativeReals : V)) (hy : y ∈ (extendedNonnegativeReals : V)) :
    extendedNonnegativeRealAdd x y = extendedNonnegativeRealAdd y x := by
  rcases mem_extendedNonnegativeReals.mp hx with rfl | hx
  · simp
  rcases mem_extendedNonnegativeReals.mp hy with rfl | hy
  · simp
  rw [extendedNonnegativeRealAdd_eq_realAdd hx.2.1 hy.2.1,
    extendedNonnegativeRealAdd_eq_realAdd hy.2.1 hx.2.1]
  exact realAdd_comm hx.2.1 hy.2.1

theorem extendedNonnegativeRealAdd_zero_right {x : V}
    (hx : x ∈ (extendedNonnegativeReals : V)) : extendedNonnegativeRealAdd x realZero = x := by
  rcases mem_extendedNonnegativeReals.mp hx with rfl | hx
  · simp
  rw [extendedNonnegativeRealAdd_eq_realAdd hx.2.1 realZero_mem_reals,
    realAdd_zero_right hx.2.1]

theorem extendedNonnegativeRealAdd_assoc {x y z : V}
    (hx : x ∈ (extendedNonnegativeReals : V)) (hy : y ∈ (extendedNonnegativeReals : V))
    (hz : z ∈ (extendedNonnegativeReals : V)) :
    extendedNonnegativeRealAdd (extendedNonnegativeRealAdd x y) z =
      extendedNonnegativeRealAdd x (extendedNonnegativeRealAdd y z) := by
  rcases mem_extendedNonnegativeReals.mp hx with rfl | hx
  · simp
  rcases mem_extendedNonnegativeReals.mp hy with rfl | hy
  · simp
  rcases mem_extendedNonnegativeReals.mp hz with rfl | hz
  · simp
  rw [extendedNonnegativeRealAdd_eq_realAdd hx.2.1 hy.2.1,
    extendedNonnegativeRealAdd_eq_realAdd hy.2.1 hz.2.1,
    extendedNonnegativeRealAdd_eq_realAdd (realAdd_mem_reals hx.2.1 hy.2.1) hz.2.1,
    extendedNonnegativeRealAdd_eq_realAdd hx.2.1 (realAdd_mem_reals hy.2.1 hz.2.1)]
  exact realAdd_assoc hx.2.1 hy.2.1 hz.2.1

theorem extendedNonnegativeRealLE_add_left {x y z : V}
    (hz : z ∈ (extendedNonnegativeReals : V)) (hxy : extendedNonnegativeRealLE x y) :
    extendedNonnegativeRealLE (extendedNonnegativeRealAdd z x) (extendedNonnegativeRealAdd z y) := by
  have hx := hxy.1
  have hy := hxy.2.1
  rcases mem_extendedNonnegativeReals.mp hz with rfl | hzFinite
  · simp only [extendedNonnegativeRealAdd_infinity_left]
    exact extendedNonnegativeRealLE_refl infinity_mem_extendedNonnegativeReals
  rcases mem_extendedNonnegativeReals.mp hy with rfl | hyFinite
  · rw [extendedNonnegativeRealAdd_infinity_right]
    exact extendedNonnegativeRealLE_infinity (extendedNonnegativeRealAdd_mem hz hx)
  have hxFinite : realLE realZero x := by
    rcases mem_extendedNonnegativeReals.mp hx with hxTop | hxFinite
    · have hTopSub : (rationals : V) ⊆ y := by
        simpa only [hxTop, nonnegativeRealInfinity] using hxy.2.2
      have he := subset_antisymm (subset_rationals_of_mem_reals hyFinite.2.1) hTopSub
      exact (ne_nonnegativeRealInfinity_of_real hyFinite.2.1 he).elim
    · exact hxFinite
  rw [extendedNonnegativeRealAdd_eq_realAdd hzFinite.2.1 hxFinite.2.1,
    extendedNonnegativeRealAdd_eq_realAdd hzFinite.2.1 hyFinite.2.1]
  have hh := realLE_add_left hzFinite.2.1 ⟨hxFinite.2.1, hyFinite.2.1, hxy.2.2⟩
  exact ⟨by simpa only [extendedNonnegativeRealAdd_eq_realAdd hzFinite.2.1 hxFinite.2.1]
      using extendedNonnegativeRealAdd_mem hz hx,
    by simpa only [extendedNonnegativeRealAdd_eq_realAdd hzFinite.2.1 hyFinite.2.1]
      using extendedNonnegativeRealAdd_mem hz hy, hh.2.2⟩

/-- Every extended value bounded by a finite value is finite. -/
theorem extendedNonnegativeRealLE.finite_of_right_real {x y : V}
    (hxy : extendedNonnegativeRealLE x y) (hy : y ∈ (reals : V)) : x ∈ (reals : V) := by
  rcases mem_extendedNonnegativeReals.mp hxy.1 with hxTop | hxFinite
  · have hTopSub : (rationals : V) ⊆ y := by
      simpa only [hxTop, nonnegativeRealInfinity] using hxy.2.2
    have he := subset_antisymm (subset_rationals_of_mem_reals hy) hTopSub
    exact (ne_nonnegativeRealInfinity_of_real hy he).elim
  · exact hxFinite.2.1

theorem extendedNonnegativeRealLE.to_realLE {x y : V}
    (hxy : extendedNonnegativeRealLE x y) (hy : y ∈ (reals : V)) : realLE x y :=
  ⟨hxy.finite_of_right_real hy, hy, hxy.2.2⟩

end LO.FirstOrder.SetTheory
