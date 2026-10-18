module

public import Foundation.FirstOrder.SetTheory.ExtendedFiniteOverlapMarkov
public import Foundation.FirstOrder.SetTheory.ExtendedMeasureSeriesMarkov
public import Foundation.FirstOrder.SetTheory.RealFiniteSumScaling
public import Foundation.FirstOrder.SetTheory.FiniteDefinableChoice

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

open Classical

/-- A nonnegative finite prefix has a nonnegative real running sum, without
any condition on the unused tail. -/
theorem IsRealPartialSumSequence.prefix_nonnegative_sum {a p N : V}
    (hp : IsRealPartialSumSequence a p) (hN : N ∈ (ω : V))
    (hTerms : ∀ i ∈ N, realLE realZero (a ‘ i)) : realLE realZero (p ‘ N) := by
  have h : ∀ n ∈ (ω : V), n ⊆ N → realLE realZero (p ‘ n) := by
    apply naturalNumber_induction (fun n ↦ n ⊆ N → realLE realZero (p ‘ n))
      (by unfold realZero; definability)
    · intro _
      rw [hp.2.2.1]
      exact realLE_refl realZero_mem_reals
    · intro n hn ih hs
      have hnN := hs n (mem_succ_self n)
      have hnSub : n ⊆ N := fun i hi ↦ hs i (mem_succ_iff.mpr (Or.inr hi))
      rw [hp.2.2.2 n hn]
      have hh := realLE_trans (realLE_add_right (ih hnSub) realZero_mem_reals)
        (realLE_add_left
          (range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hn))
          (hTerms n hnN))
      simpa only [realAdd_zero_right realZero_mem_reals] using hh
  exact h N hN (subset_refl N)

/-- Simultaneously construct real running sums for a finite definable family
of sequences. Only finite witness selection is used internally. -/
theorem exists_realPartialSumSequence_family_on_finite
    {I : V} {F : V → V → V} (hI : IsFinite I)
    (hF : ℒₛₑₜ-function₂[V] F)
    (hReal : ∀ i ∈ I, ∀ j ∈ (ω : V), F i j ∈ (reals : V)) :
    ∃ T P, T ∈ ((reals : V) ^ (ω : V)) ^ I ∧
      P ∈ ((reals : V) ^ (ω : V)) ^ I ∧
      (∀ i ∈ I, IsRealPartialSumSequence (T ‘ i) (P ‘ i)) ∧
      (∀ i ∈ I, ∀ j ∈ (ω : V), (T ‘ i) ‘ j = F i j) := by
  letI := hF
  let S : V := (reals : V) ^ (ω : V)
  let R : V → V → Prop := fun i z ↦
    IsRealPartialSumSequence (kpair.π₁ z) (kpair.π₂ z) ∧
      ∀ j ∈ (ω : V), (kpair.π₁ z) ‘ j = F i j
  have hR : ℒₛₑₜ-relation[V] R := by dsimp [R]; definability
  obtain ⟨Z, hZ, hSpec⟩ := exists_function_on_finite_of_definableRelation
    (Y := S ×ˢ S) hI hR (by
      intro i hi
      obtain ⟨b, hb, hGraph⟩ := graph_exists_mem_function_of_definableFunction
        (ω : V) reals (F i) (by definability) (hReal i hi)
      obtain ⟨p, hp⟩ := exists_realPartialSumSequence hb
      refine ⟨⟨b, p⟩ₖ, kpair_mem_iff.mpr ⟨hb, hp.2.1⟩, ?_⟩
      dsimp [R]
      simp only [kpair.π₁_kpair, kpair.π₂_kpair]
      exact ⟨hp, fun j hj ↦ value_eq_of_kpair_mem hb ((hGraph j hj _).mpr rfl)⟩)
  have hProjReal (i : V) (hi : i ∈ I) :
      kpair.π₁ (Z ‘ i) ∈ S ∧ kpair.π₂ (Z ‘ i) ∈ S := by
    obtain ⟨x, hx, y, hy, he⟩ := mem_prod_iff.mp
      (range_subset_of_mem_function hZ _ (value_mem_range hZ hi))
    rw [he, kpair.π₁_kpair, kpair.π₂_kpair]
    exact ⟨hx, hy⟩
  obtain ⟨T, hT, hTG⟩ := graph_exists_mem_function_of_definableFunction I S
    (fun i ↦ kpair.π₁ (Z ‘ i)) (by definability) (fun i hi ↦ (hProjReal i hi).1)
  obtain ⟨P, hP, hPG⟩ := graph_exists_mem_function_of_definableFunction I S
    (fun i ↦ kpair.π₂ (Z ‘ i)) (by definability) (fun i hi ↦ (hProjReal i hi).2)
  have hTV i hi : T ‘ i = kpair.π₁ (Z ‘ i) :=
    value_eq_of_kpair_mem hT ((hTG i hi _).mpr rfl)
  have hPV i hi : P ‘ i = kpair.π₂ (Z ‘ i) :=
    value_eq_of_kpair_mem hP ((hPG i hi _).mpr rfl)
  refine ⟨T, P, hT, hP, ?_, ?_⟩
  · intro i hi
    rw [hTV i hi, hPV i hi]
    exact (hSpec i hi).1
  · intro i hi j hj
    rw [hTV i hi]
    exact (hSpec i hi).2 j hj

/-- The finite mass of a selected disjoint family is an ordinary real
prefix sum of the selected cell masses, padded by zero. -/
theorem IsOuterMeasureOn.exists_partialSum_of_finite_disjoint_subfamily
    {μ X f K J : V} (hμ : IsOuterMeasureOn μ X)
    (hf : f ∈ (℘ X) ^ (ω : V)) (hK : K ∈ (ω : V))
    (hMeas : ∀ i ∈ K, IsOuterMeasureMeasurable μ X (f ‘ i))
    (hDisjoint : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅)
    (hFinite : ∀ i ∈ K, μ ‘ (f ‘ i) ∈ (reals : V)) (hJK : J ⊆ K) :
    ∃ b p, IsRealPartialSumSequence b p ∧
      (∀ i ∈ (ω : V), b ‘ i = if i ∈ J then μ ‘ (f ‘ i) else realZero) ∧
      p ‘ K = μ ‘ (⋃ˢ (f “ J)) := by
  classical
  let F : V → V := fun i ↦ if i ∈ J then f ‘ i else ∅
  have hFd : ℒₛₑₜ-function₁[V] F := by
    have hd : ℒₛₑₜ-relation[V] (fun z i ↦
      (i ∈ J ∧ z = f ‘ i) ∨ (i ∉ J ∧ z = ∅)) := by definability
    apply hd.of_iff
    intro v
    change v 0 = F (v 1) ↔ _
    dsimp [F]
    split <;> simp_all
  obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) (℘ X) F hFd (by
      intro i hi
      dsimp [F]
      split
      · exact range_subset_of_mem_function hf _ (value_mem_range hf hi)
      · exact mem_power_iff.mpr (empty_subset X))
  have hGV i hi : g ‘ i = F i :=
    value_eq_of_kpair_mem hg ((hGraph i hi _).mpr rfl)
  have hGM : ∀ i ∈ (ω : V), IsOuterMeasureMeasurable μ X (g ‘ i) := by
    intro i hi
    rw [hGV i hi]
    dsimp [F]
    split
    · next hiJ => exact hMeas i (hJK i hiJ)
    · exact hμ.empty_measurable
  have hGR : ∀ i ∈ (ω : V), μ ‘ (g ‘ i) ∈ (reals : V) := by
    intro i hi
    rw [hGV i hi]
    dsimp [F]
    split
    · next hiJ => exact hFinite i (hJK i hiJ)
    · rw [hμ.2.1]; exact realZero_mem_reals
  have hGD : ∀ i ∈ (ω : V), ∀ j ∈ (ω : V),
      i ≠ j → (g ‘ i) ∩ (g ‘ j) = ∅ := by
    intro i hi j hj hne
    rw [hGV i hi, hGV j hj]
    by_cases hiJ : i ∈ J <;> by_cases hjJ : j ∈ J
    · simpa only [F, if_pos hiJ, if_pos hjJ] using
        hDisjoint i (hJK i hiJ) j (hJK j hjJ) hne
    · simp only [F, if_pos hiJ, if_neg hjJ, inter_empty]
    · simp only [F, if_neg hiJ, if_pos hjJ, empty_inter]
    · simp only [F, if_neg hiJ, if_neg hjJ, empty_inter]
  obtain ⟨b, hb, hBG⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) reals (fun i ↦ μ ‘ (g ‘ i)) (by definability) hGR
  have hBV i hi : b ‘ i = μ ‘ (g ‘ i) :=
    value_eq_of_kpair_mem hb ((hBG i hi _).mpr rfl)
  have hBNonneg : ∀ i ∈ (ω : V), realLE realZero (b ‘ i) := by
    intro i hi
    rw [hBV i hi]
    exact (zero_extendedNonnegativeRealLE (hμ.value_mem (hGM i hi).1)).to_realLE
      (hGR i hi)
  obtain ⟨p, hp⟩ := exists_realPartialSumSequence hb
  have hUnion : subsetSequencePartialUnion X g K = ⋃ˢ (f “ J) := by
    ext x
    constructor
    · intro hx
      obtain ⟨_, i, hiK, hxi⟩ := mem_subsetSequencePartialUnion.mp hx
      have hiω := IsOrdinal.ω.transitive _ hK _ hiK
      rw [hGV i hiω] at hxi
      by_cases hiJ : i ∈ J
      · have hxf : x ∈ f ‘ i := by simpa only [F, if_pos hiJ] using hxi
        obtain ⟨A, _, hiA⟩ := exists_of_mem_function hf i hiω
        exact mem_sUnion_iff.mpr ⟨A, mem_image_iff.mpr ⟨i, hiJ, hiA⟩,
          value_eq_of_kpair_mem hf hiA ▸ hxf⟩
      · have hxe : x ∈ (∅ : V) := by simpa only [F, if_neg hiJ] using hxi
        exact (not_mem_empty hxe).elim
    · intro hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
      obtain ⟨i, hiJ, hiA⟩ := mem_image_iff.mp hA
      have hiK := hJK i hiJ
      have hiω := IsOrdinal.ω.transitive _ hK _ hiK
      have hxf : x ∈ f ‘ i := (value_eq_of_kpair_mem hf hiA).symm ▸ hxA
      have hxi : x ∈ g ‘ i := by rw [hGV i hiω]; simpa only [F, if_pos hiJ] using hxf
      exact mem_subsetSequencePartialUnion.mpr ⟨(hGM i hiω).1 x hxi, i, hiK, hxi⟩
  refine ⟨b, p, hp, ?_, ?_⟩
  · intro i hi
    rw [hBV i hi, hGV i hi]
    dsimp [F]
    split <;> simp_all only [hμ.2.1]
  · rw [← hUnion]
    exact hμ.partialSum_eq_partialUnion hGM hGD (hp.to_extended_partial hBNonneg) hBV K hK

/-- Zero-padded incident column cost, as a definable internal operation. -/
noncomputable def finiteGridColumnEntry (R K w μ f j i : V) : V :=
  if i ∈ K ∧ ⟨i, j⟩ₖ ∈ R then realMul (w ‘ j) (μ ‘ (f ‘ i)) else realZero

instance finiteGridColumnEntry.definable (R K w μ f : V) :
    ℒₛₑₜ-function₂[V] (finiteGridColumnEntry R K w μ f) := by
  have hd : ℒₛₑₜ-relation₃[V] (fun z j i ↦
    ((i ∈ K ∧ ⟨i, j⟩ₖ ∈ R) ∧ z = realMul (w ‘ j) (μ ‘ (f ‘ i))) ∨
    (¬ (i ∈ K ∧ ⟨i, j⟩ₖ ∈ R) ∧ z = realZero)) := by definability
  apply hd.of_iff
  intro v
  change v 0 = finiteGridColumnEntry R K w μ f (v 1) (v 2) ↔ _
  unfold finiteGridColumnEntry
  split <;> simp_all

/-- Zero-padded weighted cell cost, as a definable internal operation. -/
noncomputable def finiteGridCellCostEntry (K a μ f i : V) : V :=
  if i ∈ K then realMul (a ‘ i) (μ ‘ (f ‘ i)) else realZero

instance finiteGridCellCostEntry.definable (K a μ f : V) :
    ℒₛₑₜ-function₁[V] (finiteGridCellCostEntry K a μ f) := by
  have hd : ℒₛₑₜ-relation[V] (fun z i ↦
    (i ∈ K ∧ z = realMul (a ‘ i) (μ ‘ (f ‘ i))) ∨
    (i ∉ K ∧ z = realZero)) := by definability
  apply hd.of_iff
  intro v
  change v 0 = finiteGridCellCostEntry K a μ f (v 1) ↔ _
  unfold finiteGridCellCostEntry
  split <;> simp_all

/-- Scaled row entries used in finite-grid accounting. -/
noncomputable def finiteGridRowEntry (T μ f i j : V) : V := realMul ((T ‘ i) ‘ j) (μ ‘ (f ‘ i))

instance finiteGridRowEntry.definable (T μ f : V) :
    ℒₛₑₜ-function₂[V] (finiteGridRowEntry T μ f) := by
  unfold finiteGridRowEntry
  definability

/-- A column of the automatically constructed grid cost matrix sums to
weight times support mass, by finite disjoint additivity and scaling. -/
theorem IsOuterMeasureOn.finite_grid_column_sum
    {μ X f R K w g j b q : V} (hμ : IsOuterMeasureOn μ X)
    (hf : f ∈ (℘ X) ^ (ω : V)) (hK : K ∈ (ω : V))
    (hMeas : ∀ i ∈ K, IsOuterMeasureMeasurable μ X (f ‘ i))
    (hDisjoint : ∀ i ∈ K, ∀ l ∈ K, i ≠ l → (f ‘ i) ∩ (f ‘ l) = ∅)
    (hFinite : ∀ i ∈ K, μ ‘ (f ‘ i) ∈ (reals : V))
    (hw : w ‘ j ∈ (reals : V)) (hb : IsRealPartialSumSequence b q)
    (hTerms : ∀ i ∈ K, b ‘ i = finiteGridColumnEntry R K w μ f j i)
    (hSupport : g ‘ j = ⋃ˢ (f “ {i ∈ K; ⟨i, j⟩ₖ ∈ R})) :
    q ‘ K = realMul (w ‘ j) (μ ‘ (g ‘ j)) := by
  obtain ⟨d, s, hd, hMassTerms, hMass⟩ :=
    hμ.exists_partialSum_of_finite_disjoint_subfamily hf hK hMeas hDisjoint hFinite
      (J := {i ∈ K; ⟨i, j⟩ₖ ∈ R}) sep_subset
  have hScale := hd.prefix_scale hb hK hw (by
    intro i hi
    rw [hTerms i hi, hMassTerms i (IsOrdinal.ω.transitive _ hK _ hi)]
    by_cases hInc : ⟨i, j⟩ₖ ∈ R
    · have hYes : i ∈ K ∧ ⟨i, j⟩ₖ ∈ R := ⟨hi, hInc⟩
      have hSel : i ∈ {i ∈ K; ⟨i, j⟩ₖ ∈ R} := mem_sep_iff.mpr hYes
      simp only [finiteGridColumnEntry, if_pos hYes, if_pos hSel]
    · have hNot : ¬ (i ∈ K ∧ ⟨i, j⟩ₖ ∈ R) := fun h ↦ hInc h.2
      have hSel : i ∉ {i ∈ K; ⟨i, j⟩ₖ ∈ R} := fun h ↦ hInc (mem_sep_iff.mp h).2
      simp only [finiteGridColumnEntry, if_neg hNot, if_neg hSel, realMul_zero_right])
  rw [hMass, ← hSupport] at hScale
  exact hScale

/-- Automatic finite-grid cost accounting. Each original support is represented
by its incident disjoint cells, and each cell coefficient is the finite sum
of the incident nonnegative weights. Multiplication, finite additivity, and
row/column exchange construct a real cell-cost sequence whose finite total
equals the original total. No column-sum or total-cost comparison is assumed. -/
theorem IsOuterMeasureOn.exists_finite_grid_cost_accounting
    {μ X f g w a c p T P R K N : V} (hμ : IsOuterMeasureOn μ X)
    (hf : f ∈ (℘ X) ^ (ω : V)) (hc : IsRealPartialSumSequence c p)
    (hK : K ∈ (ω : V)) (hN : N ∈ (ω : V))
    (hMeas : ∀ i ∈ K, IsOuterMeasureMeasurable μ X (f ‘ i))
    (hDisjoint : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅)
    (hFinite : ∀ i ∈ K, μ ‘ (f ‘ i) ∈ (reals : V))
    (hWeightNonneg : ∀ j ∈ N, realLE realZero (w ‘ j))
    (hRows : ∀ i ∈ K, IsRealPartialSumSequence (T ‘ i) (P ‘ i))
    (hEntries : ∀ i ∈ K, ∀ j ∈ N,
      (T ‘ i) ‘ j = if ⟨i, j⟩ₖ ∈ R then w ‘ j else realZero)
    (hTotals : ∀ i ∈ K, a ‘ i = (P ‘ i) ‘ N)
    (hSupports : ∀ j ∈ N, g ‘ j = ⋃ˢ (f “ {i ∈ K; ⟨i, j⟩ₖ ∈ R}))
    (hCosts : ∀ j ∈ N, c ‘ j = realMul (w ‘ j) (μ ‘ (g ‘ j))) :
    ∃ d q, IsRealPartialSumSequence d q ∧
      (∀ i ∈ K, d ‘ i = realMul (a ‘ i) (μ ‘ (f ‘ i))) ∧ q ‘ K = p ‘ N := by
  classical
  have hKω := IsOrdinal.ω.transitive _ hK
  have hNω := IsOrdinal.ω.transitive _ hN
  have hCoeffReal : ∀ i ∈ K, a ‘ i ∈ (reals : V) := by
    intro i hi
    rw [hTotals i hi]
    exact range_subset_of_mem_function (hRows i hi).2.1 _
      (value_mem_range (hRows i hi).2.1 hN)
  obtain ⟨M, S, _, _, hRowPS, hRowVal⟩ :=
    exists_realPartialSumSequence_family_on_finite (IsFinite.of_mem_ω hK)
      (finiteGridRowEntry.definable T μ f) (by
      intro i hi j hj
      exact realMul_mem_reals
        (range_subset_of_mem_function (hRows i hi).1 _
          (value_mem_range (hRows i hi).1 hj)) (hFinite i hi))
  let C := finiteGridColumnEntry R K w μ f
  have hCF : ℒₛₑₜ-function₂[V] C := finiteGridColumnEntry.definable R K w μ f
  obtain ⟨U, Q, _, _, hColPS, hColVal⟩ :=
    exists_realPartialSumSequence_family_on_finite (IsFinite.of_mem_ω hN) hCF (by
      intro j hj i _
      dsimp [C, finiteGridColumnEntry]
      split
      · next hInc =>
          exact realMul_mem_reals (hWeightNonneg j hj).2.1 (hFinite i hInc.1)
      · exact realZero_mem_reals)
  let D := finiteGridCellCostEntry K a μ f
  have hDF : ℒₛₑₜ-function₁[V] D := finiteGridCellCostEntry.definable K a μ f
  obtain ⟨d, hd, hDG⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) reals D hDF (by
      intro i _
      dsimp [D, finiteGridCellCostEntry]
      split
      · next hi => exact realMul_mem_reals (hCoeffReal i hi) (hFinite i hi)
      · exact realZero_mem_reals)
  have hDVal i hi : d ‘ i = D i :=
    value_eq_of_kpair_mem hd ((hDG i hi _).mpr rfl)
  have hCellCosts : ∀ i ∈ K, d ‘ i = realMul (a ‘ i) (μ ‘ (f ‘ i)) := by
    intro i hi
    rw [hDVal i (hKω i hi)]
    exact if_pos hi
  obtain ⟨q, hq⟩ := exists_realPartialSumSequence hd
  have hRowTotals : ∀ i ∈ K, d ‘ i = (S ‘ i) ‘ N := by
    intro i hi
    have hScale := (hRows i hi).prefix_scale_right (hRowPS i hi) hN
      (hFinite i hi) (fun j hj ↦ hRowVal i hi j (hNω j hj))
    rw [← hTotals i hi] at hScale
    exact (hCellCosts i hi).trans hScale.symm
  have hTranspose : ∀ i ∈ K, ∀ j ∈ N, (M ‘ i) ‘ j = (U ‘ j) ‘ i := by
    intro i hi j hj
    rw [hRowVal i hi j (hNω j hj), hColVal j hj i (hKω i hi)]
    unfold finiteGridRowEntry
    rw [hEntries i hi j hj]
    by_cases hInc : ⟨i, j⟩ₖ ∈ R
    · have hYes : i ∈ K ∧ ⟨i, j⟩ₖ ∈ R := ⟨hi, hInc⟩
      simp only [C, finiteGridColumnEntry, if_pos hInc, if_pos hYes]
    · have hNot : ¬ (i ∈ K ∧ ⟨i, j⟩ₖ ∈ R) := fun h ↦ hInc h.2
      simp only [C, finiteGridColumnEntry, if_neg hInc, if_neg hNot,
        realMul_zero_left (hFinite i hi)]
  have hColTotals : ∀ j ∈ N, c ‘ j = (Q ‘ j) ‘ K := by
    intro j hj
    have hScale := hμ.finite_grid_column_sum hf hK hMeas hDisjoint hFinite
      (hWeightNonneg j hj).2.1 (hColPS j hj)
      (fun i hi ↦ hColVal j hj i (hKω i hi)) (hSupports j hj)
    exact (hCosts j hj).trans hScale.symm
  exact ⟨d, q, hq, hCellCosts,
    real_finite_sum_exchange hq hc hK hN hRowPS hColPS hTranspose hRowTotals hColTotals⟩

/-- Automatic finite-grid accounting followed by the elementary finite
weighted Markov estimate. The common accounting theorem supplies the exact
equality of the cell-cost and original-cost totals. -/
theorem IsOuterMeasureOn.finite_grid_weighted_subfamily_markov
    {μ X f g w a c p T P R K N J r : V} (hμ : IsOuterMeasureOn μ X)
    (hf : f ∈ (℘ X) ^ (ω : V)) (hc : IsRealPartialSumSequence c p)
    (hK : K ∈ (ω : V)) (hN : N ∈ (ω : V))
    (hMeas : ∀ i ∈ K, IsOuterMeasureMeasurable μ X (f ‘ i))
    (hDisjoint : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅)
    (hFinite : ∀ i ∈ K, μ ‘ (f ‘ i) ∈ (reals : V))
    (hWeightNonneg : ∀ j ∈ N, realLE realZero (w ‘ j))
    (hRows : ∀ i ∈ K, IsRealPartialSumSequence (T ‘ i) (P ‘ i))
    (hEntries : ∀ i ∈ K, ∀ j ∈ N,
      (T ‘ i) ‘ j = if ⟨i, j⟩ₖ ∈ R then w ‘ j else realZero)
    (hTotals : ∀ i ∈ K, a ‘ i = (P ‘ i) ‘ N)
    (hSupports : ∀ j ∈ N, g ‘ j = ⋃ˢ (f “ {i ∈ K; ⟨i, j⟩ₖ ∈ R}))
    (hCosts : ∀ j ∈ N, c ‘ j = realMul (w ‘ j) (μ ‘ (g ‘ j)))
    (hr : realLT realZero r) (hJK : J ⊆ K)
    (hThreshold : ∀ i ∈ J, realLE r (a ‘ i)) :
    realLE (realMul r (μ ‘ (⋃ˢ (f “ J)))) (p ‘ N) := by
  obtain ⟨d, q, hq, hCellCosts, hAccounting⟩ :=
    hμ.exists_finite_grid_cost_accounting hf hc hK hN hMeas hDisjoint hFinite
      hWeightNonneg hRows hEntries hTotals hSupports hCosts
  have hCoeffNonneg : ∀ i ∈ K, realLE realZero (a ‘ i) := by
    intro i hi
    rw [hTotals i hi]
    apply (hRows i hi).prefix_nonnegative_sum hN
    intro j hj
    rw [hEntries i hi j hj]
    split
    · exact hWeightNonneg j hj
    · exact realLE_refl realZero_mem_reals
  have hBound := hμ.finite_weighted_subfamily_le_partialSum hf hq hK hMeas
    hDisjoint hFinite hCoeffNonneg hCellCosts hr hJK hThreshold
  simpa only [hAccounting] using hBound

/-- Threshold-selected version of automatic finite-grid Markov accounting. -/
theorem IsOuterMeasureOn.finite_grid_simple_markov
    {μ X f g w a c p T P R K N r : V} (hμ : IsOuterMeasureOn μ X)
    (hf : f ∈ (℘ X) ^ (ω : V)) (hc : IsRealPartialSumSequence c p)
    (hK : K ∈ (ω : V)) (hN : N ∈ (ω : V))
    (hMeas : ∀ i ∈ K, IsOuterMeasureMeasurable μ X (f ‘ i))
    (hDisjoint : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅)
    (hFinite : ∀ i ∈ K, μ ‘ (f ‘ i) ∈ (reals : V))
    (hWeightNonneg : ∀ j ∈ N, realLE realZero (w ‘ j))
    (hRows : ∀ i ∈ K, IsRealPartialSumSequence (T ‘ i) (P ‘ i))
    (hEntries : ∀ i ∈ K, ∀ j ∈ N,
      (T ‘ i) ‘ j = if ⟨i, j⟩ₖ ∈ R then w ‘ j else realZero)
    (hTotals : ∀ i ∈ K, a ‘ i = (P ‘ i) ‘ N)
    (hSupports : ∀ j ∈ N, g ‘ j = ⋃ˢ (f “ {i ∈ K; ⟨i, j⟩ₖ ∈ R}))
    (hCosts : ∀ j ∈ N, c ‘ j = realMul (w ‘ j) (μ ‘ (g ‘ j)))
    (hr : realLT realZero r) :
    realLE (realMul r (μ ‘ (⋃ˢ (f “ {i ∈ K; realLE r (a ‘ i)})))) (p ‘ N) :=
  hμ.finite_grid_weighted_subfamily_markov hf hc hK hN hMeas hDisjoint hFinite
    hWeightNonneg hRows hEntries hTotals hSupports hCosts hr sep_subset
    (fun _ hi ↦ (mem_sep_iff.mp hi).2)

end LO.FirstOrder.SetTheory
