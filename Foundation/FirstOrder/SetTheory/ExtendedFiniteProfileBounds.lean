module

public import Foundation.FirstOrder.SetTheory.FiniteGridCoverMarkov
public import Foundation.FirstOrder.SetTheory.RealFiniteSumAddition

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Termwise comparison of ordinary real finite prefixes. Neither the
prefix terms nor the unused tail need be nonnegative. -/
theorem IsRealPartialSumSequence.prefix_mono {a b p q N : V}
    (hp : IsRealPartialSumSequence a p) (hq : IsRealPartialSumSequence b q)
    (hN : N ∈ (ω : V)) (hTerms : ∀ i ∈ N, realLE (a ‘ i) (b ‘ i)) :
    realLE (p ‘ N) (q ‘ N) := by
  have h : ∀ n ∈ (ω : V), n ⊆ N → realLE (p ‘ n) (q ‘ n) := by
    apply naturalNumber_induction
      (fun n ↦ n ⊆ N → realLE (p ‘ n) (q ‘ n)) (by definability)
    · intro _
      rw [hp.2.2.1, hq.2.2.1]
      exact realLE_refl realZero_mem_reals
    · intro n hn ih hSub
      have hnN : n ∈ N := hSub n (mem_succ_self n)
      have hnSub : n ⊆ N := fun i hi ↦ hSub i (mem_succ_iff.mpr (Or.inr hi))
      rw [hp.2.2.2 n hn, hq.2.2.2 n hn]
      exact realLE_trans
        (realLE_add_right (ih hnSub)
          (range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hn)))
        (realLE_add_left
          (range_subset_of_mem_function hq.2.1 _ (value_mem_range hq.2.1 hn))
          (hTerms n hnN))
  exact h N hN (subset_refl N)

/-- Scaling an internally given sequence needs only definable graph
construction and recursion, not a choice of infinitely many witnesses. -/
theorem exists_realScaledPartialSumSequence {a p ρ : V}
    (hp : IsRealPartialSumSequence a p) (hρ : ρ ∈ (reals : V)) :
    ∃ b q, IsRealPartialSumSequence b q ∧
      (∀ i ∈ (ω : V), b ‘ i = realMul ρ (a ‘ i)) ∧
      ∀ n ∈ (ω : V), q ‘ n = realMul ρ (p ‘ n) := by
  obtain ⟨b, hb, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) reals (fun i ↦ realMul ρ (a ‘ i)) (by definability)
    (fun i hi ↦ realMul_mem_reals hρ
      (range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hi)))
  have hVal i hi : b ‘ i = realMul ρ (a ‘ i) :=
    value_eq_of_kpair_mem hb ((hGraph i hi _).mpr rfl)
  obtain ⟨q, hq⟩ := exists_realPartialSumSequence hb
  exact ⟨b, q, hq, hVal, fun n hn ↦ hp.prefix_scale hq hn hρ
    (fun i hi ↦ hVal i (IsOrdinal.ω.transitive _ hn _ hi))⟩

/-- A finite termwise upper bound by two scaled sequences gives the
corresponding bound on their running sums. Scalars and tails are unrestricted. -/
theorem IsRealPartialSumSequence.prefix_two_scale_le {d q b p c s N ρ σ : V}
    (hq : IsRealPartialSumSequence d q) (hp : IsRealPartialSumSequence b p)
    (hs : IsRealPartialSumSequence c s) (hN : N ∈ (ω : V))
    (hρ : ρ ∈ (reals : V)) (hσ : σ ∈ (reals : V))
    (hTerms : ∀ i ∈ N, realLE (d ‘ i)
      (realAdd (realMul ρ (b ‘ i)) (realMul σ (c ‘ i)))) :
    realLE (q ‘ N) (realAdd (realMul ρ (p ‘ N)) (realMul σ (s ‘ N))) := by
  obtain ⟨u, t, ht, hUVal, hTVal⟩ := exists_realScaledPartialSumSequence hp hρ
  obtain ⟨v, z, hz, hVVal, hZVal⟩ := exists_realScaledPartialSumSequence hs hσ
  obtain ⟨w, hw, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) reals (fun i ↦ realAdd (u ‘ i) (v ‘ i)) (by definability)
    (fun i hi ↦ realAdd_mem_reals
      (range_subset_of_mem_function ht.1 _ (value_mem_range ht.1 hi))
      (range_subset_of_mem_function hz.1 _ (value_mem_range hz.1 hi)))
  have hWVal i hi : w ‘ i = realAdd (u ‘ i) (v ‘ i) :=
    value_eq_of_kpair_mem hw ((hGraph i hi _).mpr rfl)
  obtain ⟨l, hl⟩ := exists_realPartialSumSequence hw
  have hSum := ht.prefix_add hz hl hN
    (fun i hi ↦ hWVal i (IsOrdinal.ω.transitive _ hN _ hi))
  have hBound := hq.prefix_mono hl hN (by
    intro i hi
    have hiω := IsOrdinal.ω.transitive _ hN _ hi
    rw [hWVal i hiω, hUVal i hiω, hVVal i hiω]
    exact hTerms i hi)
  simpa only [hSum, hTVal N hN, hZVal N hN] using hBound

/-- The weighted cost of a finite disjoint measurable profile is at most
the threshold times its total mass plus the coefficient cap times the mass
of its threshold-selected cells. The cap is required only on nonempty
cells; empty cells may carry arbitrary nonnegative real coefficients. -/
theorem IsOuterMeasureOn.finite_weighted_profile_upperBound
    {μ X f a d q K r M : V} (hμ : IsOuterMeasureOn μ X)
    (hf : f ∈ (℘ X) ^ (ω : V)) (hq : IsRealPartialSumSequence d q)
    (hK : K ∈ (ω : V))
    (hMeas : ∀ i ∈ K, IsOuterMeasureMeasurable μ X (f ‘ i))
    (hDisjoint : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅)
    (hFinite : ∀ i ∈ K, μ ‘ (f ‘ i) ∈ (reals : V))
    (hNonneg : ∀ i ∈ K, realLE realZero (a ‘ i))
    (hCosts : ∀ i ∈ K, d ‘ i = realMul (a ‘ i) (μ ‘ (f ‘ i)))
    (hr : realLT realZero r) (hM : realLE realZero M)
    (hCap : ∀ i ∈ K, IsNonempty (f ‘ i) → realLE (a ‘ i) M) :
    realLE (q ‘ K)
      (realAdd (realMul r (μ ‘ (⋃ˢ (f “ K))))
        (realMul M (μ ‘ (⋃ˢ (f “ {i ∈ K; realLE r (a ‘ i)}))))) := by
  classical
  let J : V := {i ∈ K; realLE r (a ‘ i)}
  obtain ⟨b, p, hp, hAllTerms, hAllMass⟩ :=
    hμ.exists_partialSum_of_finite_disjoint_subfamily hf hK hMeas hDisjoint
      hFinite (subset_refl K)
  obtain ⟨c, s, hs, hSelectedTerms, hSelectedMass⟩ :=
    hμ.exists_partialSum_of_finite_disjoint_subfamily hf hK hMeas hDisjoint
      hFinite (J := J) sep_subset
  have hTerms : ∀ i ∈ K, realLE (d ‘ i)
      (realAdd (realMul r (b ‘ i)) (realMul M (c ‘ i))) := by
    intro i hi
    have hiω := IsOrdinal.ω.transitive _ hK _ hi
    have hMassNonneg : realLE realZero (μ ‘ (f ‘ i)) :=
      (zero_extendedNonnegativeRealLE (hμ.value_mem (hMeas i hi).1)).to_realLE
        (hFinite i hi)
    rw [hCosts i hi, hAllTerms i hiω, if_pos hi, hSelectedTerms i hiω]
    by_cases hiJ : i ∈ J
    · rw [if_pos hiJ]
      have hCellBound : realLE (realMul (a ‘ i) (μ ‘ (f ‘ i)))
          (realMul M (μ ‘ (f ‘ i))) := by
        rcases eq_empty_or_isNonempty (f ‘ i) with hEmpty | hNonempty
        · rw [hEmpty, hμ.2.1, realMul_zero_right, realMul_zero_right]
          exact realLE_refl realZero_mem_reals
        · exact realLE_mul_right_of_nonneg (hCap i hi hNonempty) hMassNonneg
      apply realLE_trans hCellBound
      have hh := realLE_add_right
        (realZero_le_realMul_of_nonneg (realLE_of_realLT hr) hMassNonneg)
        (realMul_mem_reals hM.2.1 (hFinite i hi))
      simpa only [realAdd_zero_left (realMul_mem_reals hM.2.1 (hFinite i hi))] using hh
    · have hNotThreshold : ¬ realLE r (a ‘ i) :=
        fun h ↦ hiJ (mem_sep_iff.mpr ⟨hi, h⟩)
      have hCoeffBound : realLE (a ‘ i) r :=
        (realLE_total (hNonneg i hi).2.1 hr.2.1).resolve_right hNotThreshold
      rw [if_neg hiJ, realMul_zero_right,
        realAdd_zero_right (realMul_mem_reals hr.2.1 (hFinite i hi))]
      exact realLE_mul_right_of_nonneg hCoeffBound hMassNonneg
  have hBound := hq.prefix_two_scale_le hp hs hK hr.2.1 hM.2.1 hTerms
  simpa only [hAllMass, hSelectedMass, J] using hBound

end LO.FirstOrder.SetTheory
