module

public import Foundation.FirstOrder.SetTheory.RealBoxVolume

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A zero factor makes the whole finite product zero. -/
theorem IsRealPartialProductSequence.prefix_zero_factor {a p N k : V}
    (hp : IsRealPartialProductSequence a p) (hN : N ∈ (ω : V))
    (hk : k ∈ N) (hZero : a ‘ k = realZero) : p ‘ N = realZero := by
  have h : ∀ n ∈ (ω : V), k ∈ n → p ‘ n = realZero := by
    apply naturalNumber_induction (fun n ↦ k ∈ n → p ‘ n = realZero) (by definability)
    · intro hk0
      exact False.elim (not_mem_empty hk0)
    · intro n hn ih hks
      rw [hp.2.2.2 n hn]
      rcases mem_succ_iff.mp hks with he | hkn
      · rw [← he, hZero, realMul_zero_right]
      · rw [ih hkn, realMul_zero_left
          (range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hn))]
  exact h N hN hk

theorem HasRealFiniteProduct.eq_zero_of_zero_factor {a N r k : V}
    (hr : HasRealFiniteProduct a N r) (hk : k ∈ N)
    (hZero : a ‘ k = realZero) : r = realZero := by
  obtain ⟨hN, p, hp, hpr⟩ := hr
  exact hpr.symm.trans (hp.prefix_zero_factor hN hk hZero)

/-- The length of [a,b), including empty intervals and reversed endpoints. -/
noncomputable def realHalfOpenSideLength (a b : V) : V := by
  classical
  exact if realLT a b then realAdd b (realNeg a) else realZero

instance realHalfOpenSideLength.definable : ℒₛₑₜ-function₂[V] realHalfOpenSideLength := by
  classical
  have hd : ℒₛₑₜ-relation₃[V] (fun z a b ↦
    (realLT a b ∧ z = realAdd b (realNeg a)) ∨ (¬ realLT a b ∧ z = realZero)) := by
    unfold realZero
    definability
  apply hd.of_iff
  intro v
  change v 0 = realHalfOpenSideLength (v 1) (v 2) ↔ _
  dsimp [realHalfOpenSideLength]
  split <;> simp_all

theorem realHalfOpenSideLength_mem_reals {a b : V}
    (ha : a ∈ (reals : V)) (hb : b ∈ (reals : V)) :
    realHalfOpenSideLength a b ∈ (reals : V) := by
  classical
  unfold realHalfOpenSideLength
  split
  · exact realAdd_mem_reals hb (realNeg_mem_reals ha)
  · exact realZero_mem_reals

/-- Uniform product formula for box volume: empty boxes need no separate
formula, since at least one clipped side length is zero. -/
theorem realBoxVolume_eq_of_sideLength_product {n a b f r : V}
    (hn : n ∈ (ω : V)) (ha : a ∈ realCoordinateSpace n)
    (hf : f ∈ (reals : V) ^ (ω : V))
    (hTerms : ∀ i ∈ n, f ‘ i = realHalfOpenSideLength (a ‘ i) (b ‘ i))
    (hProduct : HasRealFiniteProduct f n r) : realBoxVolume n a b = r := by
  classical
  have hr : r ∈ (reals : V) := by
    obtain ⟨_, p, hp, hpr⟩ := hProduct
    exact hpr ▸ range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hn)
  by_cases hBounds : ∀ i ∈ n, realLT (a ‘ i) (b ‘ i)
  · have hne : realHalfOpenBox n a b ≠ ∅ := by
      obtain ⟨x, hx⟩ := (realHalfOpenBox_nonempty_iff ha).mpr hBounds
      intro he
      exact not_mem_empty (he ▸ hx)
    apply HasRealBoxVolume.value_eq (Or.inr ⟨hne, f, hf, ?_, hProduct⟩) hr
    intro i hi
    rw [hTerms i hi, realHalfOpenSideLength, if_pos (hBounds i hi)]
  · push_neg at hBounds
    obtain ⟨i, hin, hbad⟩ := hBounds
    have he := realHalfOpenBox_eq_empty_of_bad_coordinate hin hbad
    have hz : f ‘ i = realZero := by
      rw [hTerms i hin, realHalfOpenSideLength, if_neg hbad]
    rw [realBoxVolume_empty he, hProduct.eq_zero_of_zero_factor hin hz]

/-- An internal sequence of clipped side lengths and its running products
exists in ZF; its n-th product is the volume. -/
theorem exists_realBoxSideLengthSequence {n a b : V}
    (hn : n ∈ (ω : V)) (ha : a ∈ realCoordinateSpace n)
    (hb : b ∈ realCoordinateSpace n) :
    ∃ f p, IsRealPartialProductSequence f p ∧
      (∀ i ∈ n, f ‘ i = realHalfOpenSideLength (a ‘ i) (b ‘ i)) ∧
      p ‘ n = realBoxVolume n a b := by
  classical
  let F := fun i : V ↦ if i ∈ n then realHalfOpenSideLength (a ‘ i) (b ‘ i) else realZero
  have hF : ℒₛₑₜ-function₁[V] F := by
    have hd : ℒₛₑₜ-relation[V] (fun z i ↦
      (i ∈ n ∧ z = realHalfOpenSideLength (a ‘ i) (b ‘ i)) ∨
      (i ∉ n ∧ z = realZero)) := by unfold realZero; definability
    apply hd.of_iff
    intro v
    change v 0 = F (v 1) ↔ _
    dsimp [F]
    split <;> simp_all
  obtain ⟨f, hf, hfg⟩ := graph_exists_mem_function_of_definableFunction ω reals F hF (by
    intro i _
    dsimp [F]
    split
    · next hi =>
        exact realHalfOpenSideLength_mem_reals
          (range_subset_of_mem_function ha _ (value_mem_range ha hi))
          (range_subset_of_mem_function hb _ (value_mem_range hb hi))
    · exact realZero_mem_reals)
  have hfv : ∀ i ∈ n, f ‘ i = realHalfOpenSideLength (a ‘ i) (b ‘ i) := by
    intro i hi
    simpa only [F, if_pos hi] using value_eq_of_kpair_mem hf
      ((hfg i (IsOrdinal.ω.transitive _ hn _ hi) (F i)).mpr rfl)
  obtain ⟨p, hp⟩ := exists_realPartialProductSequence hf
  exact ⟨f, p, hp, hfv,
    (realBoxVolume_eq_of_sideLength_product hn ha hf hfv ⟨hn, p, hp, rfl⟩).symm⟩

/-- Extending a box by one coordinate multiplies its volume by the clipped
length of that coordinate. This also holds when either box is empty. -/
theorem realBoxVolume_successor_of_prefix {n a b c d : V}
    (hn : n ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace (succ n)) (hb : b ∈ realCoordinateSpace (succ n))
    (hc : c ∈ realCoordinateSpace n)
    (hLower : ∀ i ∈ n, c ‘ i = a ‘ i) (hUpper : ∀ i ∈ n, d ‘ i = b ‘ i) :
    realBoxVolume (succ n) a b =
      realMul (realBoxVolume n c d) (realHalfOpenSideLength (a ‘ n) (b ‘ n)) := by
  obtain ⟨f, p, hp, hfv, hVolume⟩ := exists_realBoxSideLengthSequence (ω_succ_closed hn) ha hb
  have hPrefix : realBoxVolume n c d = p ‘ n :=
    realBoxVolume_eq_of_sideLength_product hn hc hp.1 (by
      intro i hi
      rw [hLower i hi, hUpper i hi]
      exact hfv i (mem_succ_iff.mpr (Or.inr hi))) ⟨hn, p, hp, rfl⟩
  rw [← hVolume, hp.2.2.2 n hn, hPrefix, hfv n (mem_succ_self n)]

end LO.FirstOrder.SetTheory
