module

public import Foundation.FirstOrder.SetTheory.ExtendedFiniteMeasureMarkov
public import Foundation.FirstOrder.SetTheory.OuterMeasureContinuityBelow
public import Foundation.FirstOrder.SetTheory.ExtendedSeriesComparison
public import Foundation.FirstOrder.SetTheory.FiniteSetInduction

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A finite union of finite-mass measurable sets is measurable and has
finite mass. Overlap is permitted; binary subadditivity suffices. -/
theorem IsOuterMeasureOn.finite_measurable_sUnion_value_real
    {μ X H : V} (hμ : IsOuterMeasureOn μ X) (hH : IsFinite H)
    (hEach : ∀ A ∈ H, IsOuterMeasureMeasurable μ X A ∧ μ ‘ A ∈ (reals : V)) :
    IsOuterMeasureMeasurable μ X (⋃ˢ H) ∧ μ ‘ (⋃ˢ H) ∈ (reals : V) := by
  have h := finiteSet_induction
    (P := fun H : V ↦
      (∀ A ∈ H, IsOuterMeasureMeasurable μ X A ∧ μ ‘ A ∈ (reals : V)) →
        IsOuterMeasureMeasurable μ X (⋃ˢ H) ∧ μ ‘ (⋃ˢ H) ∈ (reals : V))
    (by definability) (by
      intro _
      have he : ⋃ˢ (∅ : V) = ∅ := by ext x; simp
      rw [he, hμ.2.1]
      exact ⟨hμ.empty_measurable, realZero_mem_reals⟩) (by
      intro A H ih hEach
      obtain ⟨hAM, hAR⟩ := hEach A (mem_insert.mpr (Or.inl rfl))
      obtain ⟨hHM, hHR⟩ := ih (fun C hC ↦ hEach C (mem_insert.mpr (Or.inr hC)))
      have he : ⋃ˢ insert A H = A ∪ ⋃ˢ H := by ext x; simp [mem_sUnion_iff]
      rw [he]
      refine ⟨hAM.union hμ hHM, ?_⟩
      have hBound := hμ.2.2.2.1 A hAM.1 (⋃ˢ H) hHM.1
      rw [extendedNonnegativeRealAdd_eq_realAdd hAR hHR] at hBound
      exact hBound.finite_of_right_real (realAdd_mem_reals hAR hHR)) hH
  exact h hEach

/-- Countable elementary weighted Markov bound. The supports are disjoint
measurable sets, each of finite mass. A finite bound on their nonnegative
weighted extended sum bounds every selected union whose coefficients are
at least the positive threshold. No countable-choice hypothesis is used. -/
theorem IsOuterMeasureOn.countable_weighted_subfamily_markov
    {μ X f a c s t J r : V} (hμ : IsOuterMeasureOn μ X)
    (hf : f ∈ (℘ X) ^ (ω : V))
    (hMeas : ∀ i ∈ (ω : V), IsOuterMeasureMeasurable μ X (f ‘ i))
    (hDisjoint : ∀ i ∈ (ω : V), ∀ j ∈ (ω : V),
      i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅)
    (hFinite : ∀ i ∈ (ω : V), μ ‘ (f ‘ i) ∈ (reals : V))
    (hNonneg : ∀ i ∈ (ω : V), realLE realZero (a ‘ i))
    (hCosts : ∀ i ∈ (ω : V), c ‘ i = realMul (a ‘ i) (μ ‘ (f ‘ i)))
    (hs : HasExtendedNonnegativeSum c s) (ht : t ∈ (reals : V))
    (hBound : extendedNonnegativeRealLE s t)
    (hr : realLT realZero r) (hJ : J ⊆ (ω : V))
    (hThreshold : ∀ i ∈ J, realLE r (a ‘ i)) :
    μ ‘ (⋃ˢ (f “ J)) ∈ (reals : V) ∧
      realLE (μ ‘ (⋃ˢ (f “ J))) (realMul t (realInv r)) := by
  classical
  obtain ⟨q, hq, hSup⟩ := hs
  have hcR : c ∈ (reals : V) ^ (ω : V) := by
    apply mem_function.intro
    · intro z hz
      obtain ⟨i, hi, y, _, rfl⟩ :=
        mem_prod_iff.mp (subset_prod_of_mem_function hq.1 z hz)
      have hVal := value_eq_of_kpair_mem hq.1 hz
      have hReal : c ‘ i ∈ (reals : V) := by
        rw [hCosts i hi]
        exact realMul_mem_reals (hNonneg i hi).2.1 (hFinite i hi)
      exact kpair_mem_iff.mpr ⟨hi, hVal ▸ hReal⟩
    · exact exists_unique_of_mem_function hq.1
  have hcNonneg : ∀ i ∈ (ω : V), realLE realZero (c ‘ i) := by
    intro i hi
    rw [hCosts i hi]
    exact realZero_le_realMul_of_nonneg (hNonneg i hi)
      ((zero_extendedNonnegativeRealLE (hμ.value_mem (hMeas i hi).1)).to_realLE
        (hFinite i hi))
  obtain ⟨p, hp⟩ := exists_realPartialSumSequence hcR
  have hPQ := (hp.to_extended_partial hcNonneg).unique hq
  rw [← hPQ] at hSup
  have hpBound : ∀ n ∈ (ω : V), realLE (p ‘ n) t := by
    intro n hn
    exact (extendedNonnegativeRealLE_trans
      (hSup.1.2 _ (value_mem_range hp.2.1 hn)) hBound).to_realLE ht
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
  have hEMass : ∀ n ∈ (ω : V),
      IsOuterMeasureMeasurable μ X (E n) ∧ μ ‘ (E n) ∈ (reals : V) := by
    intro n hn
    have hIFinite : IsFinite (J ∩ n) := (IsFinite.of_mem_ω hn).of_subset
      (fun i hi ↦ (mem_inter_iff.mp hi).2)
    apply hμ.finite_measurable_sUnion_value_real
      (hIFinite.image_of_mem_function hf (fun i hi ↦ hJ i (mem_inter_iff.mp hi).1))
    intro A hA
    obtain ⟨i, hi, hiA⟩ := mem_image_iff.mp hA
    have hiω := hJ i (mem_inter_iff.mp hi).1
    have he := value_eq_of_kpair_mem hf hiA
    exact he ▸ ⟨hMeas i hiω, hFinite i hiω⟩
  obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) (℘ X) E hEd (fun n hn ↦ mem_power_iff.mpr (hEMass n hn).1.1)
  have hEV (n : V) (hn : n ∈ (ω : V)) : g ‘ n = E n :=
    value_eq_of_kpair_mem hg ((hGraph n hn _).mpr rfl)
  have hUnion : ⋃ˢ (range g) = ⋃ˢ (f “ J) := by
    ext x
    constructor
    · intro hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
      obtain ⟨n, hnA⟩ := mem_range_iff.mp hA
      have hn := (mem_of_mem_functions hg hnA).1
      have hxE : x ∈ E n := by
        rw [← hEV n hn, value_eq_of_kpair_mem hg hnA]
        exact hxA
      obtain ⟨i, hiJ, _, hxi⟩ := (hMem (IsOrdinal.ω.transitive _ hn)).mp hxE
      obtain ⟨C, _, hiC⟩ := exists_of_mem_function hf i (hJ i hiJ)
      exact mem_sUnion_iff.mpr ⟨C, mem_image_iff.mpr ⟨i, hiJ, hiC⟩,
        value_eq_of_kpair_mem hf hiC ▸ hxi⟩
    · intro hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
      obtain ⟨i, hiJ, hiA⟩ := mem_image_iff.mp hA
      have hi := hJ i hiJ
      have hsi := ω_succ_closed hi
      have hxE : x ∈ E (succ i) :=
        (hMem (IsOrdinal.ω.transitive _ hsi)).mpr
          ⟨i, hiJ, mem_succ_self i, (value_eq_of_kpair_mem hf hiA).symm ▸ hxA⟩
      exact mem_sUnion_iff.mpr ⟨g ‘ (succ i), value_mem_range hg hsi,
        (hEV (succ i) hsi).symm ▸ hxE⟩
  have hInv := realInv_pos hr
  have hrNe : r ≠ realZero := fun he ↦ (ssubset_def.mp hr.2.2).2 he.symm
  have htNonneg : realLE realZero t :=
    (zero_extendedNonnegativeRealLE hBound.2.1).to_realLE ht
  have huR := realMul_mem_reals ht hInv.2.1
  have huNonneg := realZero_le_realMul_of_nonneg htNonneg (realLE_of_realLT hInv)
  have hPrefix : ∀ n ∈ (ω : V),
      extendedNonnegativeRealLE (μ ‘ (g ‘ n)) (realMul t (realInv r)) := by
    intro n hn
    have hnω := IsOrdinal.ω.transitive _ hn
    have hFiniteBound := hμ.finite_weighted_subfamily_le_partialSum hf hp hn
      (fun i hi ↦ hMeas i (hnω i hi))
      (fun i hi j hj ↦ hDisjoint i (hnω i hi) j (hnω j hj))
      (fun i hi ↦ hFinite i (hnω i hi))
      (fun i hi ↦ hNonneg i (hnω i hi))
      (fun i hi ↦ hCosts i (hnω i hi)) hr
      (fun i hi ↦ (mem_inter_iff.mp hi).2)
      (fun i hi ↦ hThreshold i (mem_inter_iff.mp hi).1)
    have hRaw : realLE (realMul r (μ ‘ (E n))) t :=
      realLE_trans hFiniteBound (hpBound n hn)
    have hDiv := realLE_mul_left_of_pos hInv hRaw
    rw [← realMul_assoc hInv.2.1 hr.2.1 (hEMass n hn).2,
      realMul_inv_left hr.2.1 hrNe,
      realMul_one_left (hEMass n hn).2,
      realMul_comm hInv.2.1 ht] at hDiv
    rw [hEV n hn]
    exact ⟨hμ.value_mem (hEMass n hn).1.1,
      mem_extendedNonnegativeReals.mpr (Or.inr huNonneg), hDiv.2.2⟩
  have hTotal := hμ.increasingUnion_le_of_upper_bound hg
    (fun n hn ↦ (hEV n hn).symm ▸ (hEMass n hn).1) (by
      intro n hn m hm hnm x hx
      rw [hEV n hn] at hx
      rw [hEV m hm]
      obtain ⟨i, hiJ, hin, hxi⟩ := (hMem (IsOrdinal.ω.transitive _ hn)).mp hx
      exact (hMem (IsOrdinal.ω.transitive _ hm)).mpr
        ⟨i, hiJ, (IsOrdinal.nat hm).transitive _ hnm _ hin, hxi⟩)
    (mem_extendedNonnegativeReals.mpr (Or.inr huNonneg)) hPrefix
  rw [hUnion] at hTotal
  exact ⟨hTotal.finite_of_right_real huR, hTotal.to_realLE huR⟩

/-- Threshold-selected version of the countable weighted Markov inequality. -/
theorem IsOuterMeasureOn.countable_simple_markov
    {μ X f a c s t r : V} (hμ : IsOuterMeasureOn μ X)
    (hf : f ∈ (℘ X) ^ (ω : V))
    (hMeas : ∀ i ∈ (ω : V), IsOuterMeasureMeasurable μ X (f ‘ i))
    (hDisjoint : ∀ i ∈ (ω : V), ∀ j ∈ (ω : V),
      i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅)
    (hFinite : ∀ i ∈ (ω : V), μ ‘ (f ‘ i) ∈ (reals : V))
    (hNonneg : ∀ i ∈ (ω : V), realLE realZero (a ‘ i))
    (hCosts : ∀ i ∈ (ω : V), c ‘ i = realMul (a ‘ i) (μ ‘ (f ‘ i)))
    (hs : HasExtendedNonnegativeSum c s) (ht : t ∈ (reals : V))
    (hBound : extendedNonnegativeRealLE s t) (hr : realLT realZero r) :
    μ ‘ (⋃ˢ (f “ {i ∈ (ω : V); realLE r (a ‘ i)})) ∈ (reals : V) ∧
      realLE (μ ‘ (⋃ˢ (f “ {i ∈ (ω : V); realLE r (a ‘ i)})))
        (realMul t (realInv r)) :=
  hμ.countable_weighted_subfamily_markov hf hMeas hDisjoint hFinite hNonneg hCosts
    hs ht hBound hr sep_subset (fun _ hi ↦ (mem_sep_iff.mp hi).2)

end LO.FirstOrder.SetTheory
