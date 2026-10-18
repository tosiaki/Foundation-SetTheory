module

public import Foundation.FirstOrder.SetTheory.OuterMeasureAlgebra
public import Foundation.FirstOrder.SetTheory.RealSeriesScaling
public import Foundation.FirstOrder.SetTheory.RealFiniteIndexedSums

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Multiplication by a nonnegative real preserves weak inequalities,
including multiplication by zero. -/
theorem realLE_mul_right_of_nonneg {x y z : V}
    (hxy : realLE x y) (hz : realLE realZero z) :
    realLE (realMul x z) (realMul y z) := by
  classical
  by_cases hZero : realZero = z
  · rw [← hZero, realMul_zero_right, realMul_zero_right]
    exact realLE_refl realZero_mem_reals
  · exact realLE_mul_right_of_pos hxy (realLT_of_realLE_of_ne hz hZero)

/-- The product of two nonnegative finite reals is nonnegative. -/
theorem realZero_le_realMul_of_nonneg {x y : V}
    (hx : realLE realZero x) (hy : realLE realZero y) :
    realLE realZero (realMul x y) := by
  rw [realMul_eq_realMulNonneg_of_nonneg hx hy]
  exact realZero_le_realMulNonneg hx hy

/-- For finitely many disjoint measurable cells, a threshold times the mass
of selected cells is bounded by the weighted total. Only terms before N
are constrained. Finite mass of the cells implies finite mass of their
selected union, so no finite-total assumption or integration is required. -/
theorem IsOuterMeasureOn.finite_weighted_subfamily_le_partialSum
    {μ X f a c p N J r : V} (hμ : IsOuterMeasureOn μ X)
    (hf : f ∈ (℘ X) ^ (ω : V)) (hp : IsRealPartialSumSequence c p)
    (hN : N ∈ (ω : V))
    (hMeas : ∀ i ∈ N, IsOuterMeasureMeasurable μ X (f ‘ i))
    (hDisjoint : ∀ i ∈ N, ∀ j ∈ N, i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅)
    (hFinite : ∀ i ∈ N, μ ‘ (f ‘ i) ∈ (reals : V))
    (hNonneg : ∀ i ∈ N, realLE realZero (a ‘ i))
    (hCosts : ∀ i ∈ N, c ‘ i = realMul (a ‘ i) (μ ‘ (f ‘ i)))
    (hr : realLT realZero r) (hJN : J ⊆ N)
    (hThreshold : ∀ i ∈ J, realLE r (a ‘ i)) :
    realLE (realMul r (μ ‘ (⋃ˢ (f “ J)))) (p ‘ N) := by
  classical
  let E : V → V := fun n ↦ ⋃ˢ (f “ (J ∩ n))
  have hEd : ℒₛₑₜ-function₁[V] E := by dsimp [E]; definability
  letI := hEd
  have hMem {n x : V} (hn : n ⊆ (ω : V)) :
      x ∈ E n ↔ ∃ i ∈ J, i ∈ n ∧ x ∈ f ‘ i := by
    constructor
    · intro hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
      obtain ⟨i, hi, hiA⟩ := mem_image_iff.mp hA
      obtain ⟨hiJ, hin⟩ := mem_inter_iff.mp hi
      exact ⟨i, hiJ, hin, (value_eq_of_kpair_mem hf hiA).symm ▸ hxA⟩
    · rintro ⟨i, hiJ, hin, hxi⟩
      obtain ⟨A, _, hiA⟩ := exists_of_mem_function hf i (hn i hin)
      exact mem_sUnion_iff.mpr ⟨A,
        mem_image_iff.mpr ⟨i, mem_inter_iff.mpr ⟨hiJ, hin⟩, hiA⟩,
        value_eq_of_kpair_mem hf hiA ▸ hxi⟩
  have hEZero : E 0 = ∅ := by
    ext x
    rw [zero_def, hMem (empty_subset (ω : V))]
    simp only [not_mem_empty, false_and, exists_false, and_false]
  have hBound : ∀ n ∈ (ω : V), n ⊆ N →
      μ ‘ (E n) ∈ (reals : V) ∧ IsOuterMeasureMeasurable μ X (E n) ∧
        realLE (realMul r (μ ‘ (E n))) (p ‘ n) := by
    apply naturalNumber_induction (fun n ↦ n ⊆ N →
      μ ‘ (E n) ∈ (reals : V) ∧ IsOuterMeasureMeasurable μ X (E n) ∧
        realLE (realMul r (μ ‘ (E n))) (p ‘ n)) (by definability)
    · intro _
      rw [hEZero, hμ.2.1, hp.2.2.1, realMul_zero_right]
      exact ⟨realZero_mem_reals, hμ.empty_measurable, realLE_refl realZero_mem_reals⟩
    · intro n hn ih hSucc
      have hnN : n ∈ N := hSucc n (mem_succ_self n)
      have hnSub : n ⊆ N := fun i hi ↦ hSucc i (mem_succ_iff.mpr (Or.inr hi))
      have hnω : n ⊆ (ω : V) := IsOrdinal.ω.transitive _ hn
      have hSuccω : succ n ⊆ (ω : V) := IsOrdinal.ω.transitive _ (ω_succ_closed hn)
      obtain ⟨hOldReal, hOldMeas, hOldBound⟩ := ih hnSub
      have hMassNonneg : realLE realZero (μ ‘ (f ‘ n)) :=
        (zero_extendedNonnegativeRealLE (hμ.value_mem (hMeas n hnN).1)).to_realLE
          (hFinite n hnN)
      have hCostNonneg : realLE realZero (c ‘ n) := by
        rw [hCosts n hnN]
        exact realZero_le_realMul_of_nonneg (hNonneg n hnN) hMassNonneg
      by_cases hnJ : n ∈ J
      · have hStep : E (succ n) = E n ∪ (f ‘ n) := by
          ext x
          rw [hMem hSuccω, mem_union_iff, hMem hnω]
          constructor
          · rintro ⟨i, hiJ, hiSucc, hxi⟩
            rcases mem_succ_iff.mp hiSucc with heq | hin
            · exact Or.inr (heq ▸ hxi)
            · exact Or.inl ⟨i, hiJ, hin, hxi⟩
          · rintro (⟨i, hiJ, hin, hxi⟩ | hxn)
            · exact ⟨i, hiJ, mem_succ_iff.mpr (Or.inr hin), hxi⟩
            · exact ⟨n, hnJ, mem_succ_self n, hxn⟩
        have hDis : E n ∩ (f ‘ n) = ∅ := by
          ext x
          constructor
          · intro hx
            obtain ⟨hxOld, hxn⟩ := mem_inter_iff.mp hx
            obtain ⟨i, _, hin, hxi⟩ := (hMem hnω).mp hxOld
            have hne : i ≠ n := fun heq ↦ mem_irrefl n (heq ▸ hin)
            have hxBad := mem_inter_iff.mpr ⟨hxi, hxn⟩
            rw [hDisjoint i (hnSub i hin) n hnN hne] at hxBad
            exact (not_mem_empty hxBad).elim
          · intro hx; exact (not_mem_empty hx).elim
        have hMassStep : μ ‘ (E (succ n)) = realAdd (μ ‘ (E n)) (μ ‘ (f ‘ n)) := by
          rw [hStep, hOldMeas.add_disjoint (hMeas n hnN).1 hDis,
            extendedNonnegativeRealAdd_eq_realAdd hOldReal (hFinite n hnN)]
        refine ⟨hMassStep.symm ▸ realAdd_mem_reals hOldReal (hFinite n hnN),
          hStep.symm ▸ hOldMeas.union hμ (hMeas n hnN), ?_⟩
        rw [hMassStep, realMul_distrib_right hr.2.1 hOldReal (hFinite n hnN),
          hp.2.2.2 n hn, hCosts n hnN]
        exact realLE_trans
          (realLE_add_right hOldBound (realMul_mem_reals hr.2.1 (hFinite n hnN)))
          (realLE_add_left
            (range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hn))
            (realLE_mul_right_of_nonneg (hThreshold n hnJ) hMassNonneg))
      · have hStep : E (succ n) = E n := by
          ext x
          rw [hMem hSuccω, hMem hnω]
          constructor
          · rintro ⟨i, hiJ, hiSucc, hxi⟩
            rcases mem_succ_iff.mp hiSucc with heq | hin
            · exact (hnJ (heq ▸ hiJ)).elim
            · exact ⟨i, hiJ, hin, hxi⟩
          · rintro ⟨i, hiJ, hin, hxi⟩
            exact ⟨i, hiJ, mem_succ_iff.mpr (Or.inr hin), hxi⟩
        refine ⟨hStep.symm ▸ hOldReal, hStep.symm ▸ hOldMeas, ?_⟩
        rw [hStep, hp.2.2.2 n hn]
        apply realLE_trans hOldBound
        have hh := realLE_add_left
          (range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hn)) hCostNonneg
        simpa only [realAdd_zero_right
          (range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hn))] using hh
  have hInter : J ∩ N = J := by
    ext x
    exact ⟨fun hx ↦ (mem_inter_iff.mp hx).1,
      fun hx ↦ mem_inter_iff.mpr ⟨hx, hJN x hx⟩⟩
  simpa only [E, hInter] using (hBound N hN (subset_refl N)).2.2

/-- Elementary Markov inequality for a finite nonnegative simple function:
the union of cells with coefficient at least r has mass at most total/r.
The multiplicative formulation avoids division and extended arithmetic. -/
theorem IsOuterMeasureOn.finite_simple_markov
    {μ X f a c p N r : V} (hμ : IsOuterMeasureOn μ X)
    (hf : f ∈ (℘ X) ^ (ω : V)) (hp : IsRealPartialSumSequence c p)
    (hN : N ∈ (ω : V))
    (hMeas : ∀ i ∈ N, IsOuterMeasureMeasurable μ X (f ‘ i))
    (hDisjoint : ∀ i ∈ N, ∀ j ∈ N, i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅)
    (hFinite : ∀ i ∈ N, μ ‘ (f ‘ i) ∈ (reals : V))
    (hNonneg : ∀ i ∈ N, realLE realZero (a ‘ i))
    (hCosts : ∀ i ∈ N, c ‘ i = realMul (a ‘ i) (μ ‘ (f ‘ i)))
    (hr : realLT realZero r) :
    realLE (realMul r (μ ‘ (⋃ˢ (f “ {i ∈ N; realLE r (a ‘ i)})))) (p ‘ N) :=
  hμ.finite_weighted_subfamily_le_partialSum hf hp hN hMeas hDisjoint hFinite hNonneg
    hCosts hr sep_subset (fun _ hi ↦ (mem_sep_iff.mp hi).2)

/-- Indexed-cost version of the finite weighted subfamily bound. Padding the
finite cost function with zero gives an ordinary real partial-sum witness. -/
theorem IsOuterMeasureOn.finite_weighted_subfamily_le_indexedSum
    {μ X f a c N J r t : V} (hμ : IsOuterMeasureOn μ X)
    (hf : f ∈ (℘ X) ^ (ω : V)) (hN : N ∈ (ω : V))
    (hMeas : ∀ i ∈ N, IsOuterMeasureMeasurable μ X (f ‘ i))
    (hDisjoint : ∀ i ∈ N, ∀ j ∈ N, i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅)
    (hFinite : ∀ i ∈ N, μ ‘ (f ‘ i) ∈ (reals : V))
    (hNonneg : ∀ i ∈ N, realLE realZero (a ‘ i))
    (hCosts : ∀ i ∈ N, c ‘ i = realMul (a ‘ i) (μ ‘ (f ‘ i)))
    (hs : HasIndexedExtendedSum c N t)
    (hr : realLT realZero r) (hJN : J ⊆ N)
    (hThreshold : ∀ i ∈ J, realLE r (a ‘ i)) :
    realLE (realMul r (μ ‘ (⋃ˢ (f “ J)))) t := by
  classical
  let F : V → V := fun i ↦ if i ∈ N then c ‘ i else realZero
  have hFd : ℒₛₑₜ-function₁[V] F := by
    have hd : ℒₛₑₜ-relation[V] (fun z i ↦
      (i ∈ N ∧ z = c ‘ i) ∨ (i ∉ N ∧ z = realZero)) := by definability
    apply hd.of_iff
    intro v
    change v 0 = F (v 1) ↔ _
    dsimp [F]
    split <;> simp_all
  obtain ⟨b, hb, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) reals F hFd (by
      intro i _
      dsimp [F]
      split
      · next hi => rw [hCosts i hi]; exact realMul_mem_reals (hNonneg i hi).2.1 (hFinite i hi)
      · exact realZero_mem_reals)
  have hv (i : V) (hi : i ∈ (ω : V)) : b ‘ i = F i :=
    value_eq_of_kpair_mem hb ((hGraph i hi _).mpr rfl)
  have hPrefix (i : V) (hi : i ∈ N) : b ‘ i = c ‘ i := by
    rw [hv i (IsOrdinal.ω.transitive _ hN _ hi)]
    exact if_pos hi
  have hBNonneg : ∀ i ∈ (ω : V), realLE realZero (b ‘ i) := by
    intro i hi
    rw [hv i hi]
    dsimp [F]
    split
    · next hiN =>
      rw [hCosts i hiN]
      exact realZero_le_realMul_of_nonneg (hNonneg i hiN)
        ((zero_extendedNonnegativeRealLE (hμ.value_mem (hMeas i hiN).1)).to_realLE
          (hFinite i hiN))
    · exact realLE_refl realZero_mem_reals
  obtain ⟨p, hp⟩ := exists_realPartialSumSequence hb
  have hIndexed := hp.prefix_to_indexed hBNonneg hN hs.1
    (fun i hi ↦ (hPrefix i hi).symm)
  have hBound := hμ.finite_weighted_subfamily_le_partialSum hf hp hN hMeas hDisjoint
    hFinite hNonneg (fun i hi ↦ (hPrefix i hi).trans (hCosts i hi)) hr hJN hThreshold
  simpa only [hIndexed.unique hs] using hBound

/-- Finite simple-function Markov inequality with an indexed weighted cost. -/
theorem IsOuterMeasureOn.finite_simple_markov_indexed
    {μ X f a c N r t : V} (hμ : IsOuterMeasureOn μ X)
    (hf : f ∈ (℘ X) ^ (ω : V)) (hN : N ∈ (ω : V))
    (hMeas : ∀ i ∈ N, IsOuterMeasureMeasurable μ X (f ‘ i))
    (hDisjoint : ∀ i ∈ N, ∀ j ∈ N, i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅)
    (hFinite : ∀ i ∈ N, μ ‘ (f ‘ i) ∈ (reals : V))
    (hNonneg : ∀ i ∈ N, realLE realZero (a ‘ i))
    (hCosts : ∀ i ∈ N, c ‘ i = realMul (a ‘ i) (μ ‘ (f ‘ i)))
    (hs : HasIndexedExtendedSum c N t) (hr : realLT realZero r) :
    realLE (realMul r (μ ‘ (⋃ˢ (f “ {i ∈ N; realLE r (a ‘ i)})))) t :=
  hμ.finite_weighted_subfamily_le_indexedSum hf hN hMeas hDisjoint hFinite hNonneg
    hCosts hs hr sep_subset (fun _ hi ↦ (mem_sep_iff.mp hi).2)

end LO.FirstOrder.SetTheory
