module

public import Foundation.FirstOrder.SetTheory.AlmostDisjointSuccessorBound

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsNormalOrdinalFunction.exists_cofinal_restriction {c μ κ δ : V}
    (hc : IsNormalOrdinalFunction c μ κ) (hδ : δ ∈ μ) (hl : IsLimitOrdinal δ) :
    ∃ g, IsCofinalFunction g δ (c ‘ δ) := by
  have hf := hc.2.2.1.1
  have hv (i : V) (hi : i ∈ μ) : c ‘ i ∈ κ :=
    range_subset_of_mem_function hf _ (value_mem_range hf hi)
  obtain ⟨g, hg, hs⟩ := graph_exists_mem_function_of_definableFunction δ (c ‘ δ)
    (fun i ↦ c ‘ i) (by definability)
    (fun i hi ↦ hc.2.2.1.2 i (hc.1.transitive δ hδ i hi) δ hδ hi)
  have he (i : V) (hi : i ∈ δ) : g ‘ i = c ‘ i :=
    value_eq_of_kpair_mem hg ((hs i hi _).mpr rfl)
  have hcf : IsCofinalFunction g δ (c ‘ δ) := by
    refine ⟨⟨hg, ?_⟩, range_subset_of_mem_function hg, subset_antisymm ?_ ?_⟩
    · intro i hi j hj hij
      rw [he i hi, he j hj]
      exact hc.2.2.1.2 i (hc.1.transitive δ hδ i hi) j (hc.1.transitive δ hδ j hj) hij
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
      exact (hc.2.1.of_mem (hv δ hδ)).transitive y (range_subset_of_mem_function hg y hy) x hxy
    · intro x hx
      rw [hc.2.2.2 δ hδ hl] at hx
      obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
      obtain ⟨i, hi, hiy⟩ := mem_image_iff.mp hy
      have hci := value_eq_of_kpair_mem hf hiy
      exact mem_sUnion_iff.mpr ⟨g ‘ i, value_mem_range hg hi, (he i hi).symm ▸ hci.symm ▸ hxy⟩
  exact ⟨g, hcf⟩

theorem IsNormalOrdinalFunction.cofinality_value_subset {c μ κ δ : V}
    (hc : IsNormalOrdinalFunction c μ κ) (hδ : δ ∈ μ) (hl : IsLimitOrdinal δ) :
    cofinality (c ‘ δ) ⊆ δ := by
  obtain ⟨g, hg⟩ := hc.exists_cofinal_restriction hδ hl
  exact cofinality_least ⟨δ, hl.1, g, hg⟩ hl.1 ⟨g, hg⟩

theorem IsNormalOrdinalFunction.isLimitOrdinal_value {c μ κ δ : V}
    (hc : IsNormalOrdinalFunction c μ κ) (hδ : δ ∈ μ) (hl : IsLimitOrdinal δ) :
    IsLimitOrdinal (c ‘ δ) := by
  obtain ⟨g, hg⟩ := hc.exists_cofinal_restriction hδ hl
  have ho := hc.2.1.of_mem (range_subset_of_mem_function hc.2.2.1.1 _
    (value_mem_range hc.2.2.1.1 hδ))
  have hn : c ‘ δ ≠ 0 := by
    intro he
    have hh := hc.2.2.1.index_subset_value hc.1 hc.2.1 hδ _
      (omega_subset_of_isLimitOrdinal hl _ zero_mem_ω)
    rw [he] at hh
    exact not_mem_empty hh
  have he : range g ∩ c ‘ δ = range g := by
    apply mem_ext
    intro x
    exact ⟨fun h ↦ (mem_inter_iff.mp h).1,
      fun h ↦ mem_inter_iff.mpr ⟨h, hg.2.1 x h⟩⟩
  exact (show IsOrdinalLimitPoint (range g) (c ‘ δ) from
    ⟨ho, hn, by rw [he]; exact hg.2.2⟩).isLimitOrdinal

theorem IsNormalOrdinalFunction.cofinality_value_eq {c μ κ δ : V}
    (hc : IsNormalOrdinalFunction c μ κ) (hδ : δ ∈ μ) (hl : IsLimitOrdinal δ) :
    cofinality (c ‘ δ) = cofinality δ := by
  obtain ⟨g, hg⟩ := hc.exists_cofinal_restriction hδ hl
  have hlim := hc.isLimitOrdinal_value hδ hl
  exact (cofinality_eq_of_isNondecreasingFunction_of_isCofinal hl.1 hlim
    ⟨hg.1.1, fun i hi j hj hij ↦
      (hlim.1.of_mem (range_subset_of_mem_function hg.1.1 _ (value_mem_range hg.1.1 hj))).transitive _
        (hg.1.2 i hi j hj hij)⟩ hg.2).symm

/-- Closure points in the index cardinal give a club of terms closed under
smaller-base μ-powers, even though the supremum κ is singular. -/
theorem normal_sequence_small_powers_club (hAC : HasChoice V) {c μ κ : V}
    (hκ : IsCardinal κ) (hμ : IsCardinal μ) (hreg : IsRegular μ) (hωμ : (ω : V) ∈ μ)
    (hc : IsNormalOrdinalFunction c μ κ) (hcof : IsCofinal (range c) κ)
    (hcard : ∀ i ∈ μ, IsCardinal (c ‘ i)) (hs : SmallBasePowers κ μ) :
    ∃ C, IsClubInOrdinal C μ ∧ ∀ i ∈ C,
      IsLimitOrdinal i ∧ (ω : V) ∈ i ∧ SmallBasePowers (c ‘ i) μ := by
  have hf := hc.2.2.1.1
  have hv (i : V) (hi : i ∈ μ) : c ‘ i ∈ κ :=
    range_subset_of_mem_function hf _ (value_mem_range hf hi)
  obtain ⟨q, hq, hqSpec⟩ := hAC.select_definable_relation μ μ
    (fun i j ↦ card ((c ‘ i) ^ μ) ∈ c ‘ j) (by definability) (by
      intro i hi
      have hsmall := hs _ (hv i hi) (hcard i hi)
      have hp : card ((c ‘ i) ^ μ) ∈ κ :=
        (cardLT_iff_mem_of_isCardinal (hAC.card_spec _).1 hκ).mp
          ⟨(hAC.card_spec _).2.le.trans hsmall.1, fun h ↦ hsmall.2 (h.trans (hAC.card_spec _).2.le)⟩
      obtain ⟨y, hy, hpy⟩ := mem_sUnion_iff.mp (hcof.2.symm ▸ hp)
      obtain ⟨j, hjy⟩ := mem_range_iff.mp hy
      refine ⟨j, (mem_of_mem_functions hf hjy).1, ?_⟩
      change card ((c ‘ i) ^ μ) ∈ (c ‘ j)
      exact (value_eq_of_kpair_mem hf hjy).symm ▸ hpy)
  obtain ⟨_, D, hD, hd⟩ := mem_nonstationaryIdeal_iff.mp
    (bounded_nonstationary hμ hωμ hωμ (subset_refl (succ (ω : V))))
  let C := (ordinalFunctionClosurePoints q μ ∩ limitOrdinalsBelow μ) ∩ D
  have hC : IsClubInOrdinal C μ :=
    ((ordinalFunctionClosurePoints_club hAC hμ hreg hωμ hq).inter
      (limitOrdinalsBelow_club hμ hωμ) hμ hreg hωμ).inter hD hμ hreg hωμ
  refine ⟨C, hC, ?_⟩
  intro δ hδ
  obtain ⟨hδ1, hδD⟩ := mem_inter_iff.mp hδ
  obtain ⟨hδQ, hδL⟩ := mem_inter_iff.mp hδ1
  obtain ⟨hδμ, hlim⟩ := mem_limitOrdinalsBelow.mp hδL
  have hωδ := (ordinal_not_mem_succ_iff hlim.1 isCardinal_ω.1).mp
    (fun h ↦ not_mem_empty (hd ▸ mem_inter_iff.mpr ⟨hδD, h⟩))
  refine ⟨hlim, hωδ, ?_⟩
  intro ν hνδ hν
  have hh := hνδ
  rw [hc.2.2.2 δ hδμ hlim] at hh
  obtain ⟨y, hy, hνy⟩ := mem_sUnion_iff.mp hh
  obtain ⟨i, hiδ, hiy⟩ := mem_image_iff.mp hy
  have hiμ := hμ.1.transitive δ hδμ i hiδ
  have hνci : ν ∈ c ‘ i := (value_eq_of_kpair_mem hf hiy).symm ▸ hνy
  have hqiδ := (mem_ordinalFunctionClosurePoints.mp hδQ).2 i hiδ
  have hqiμ := hμ.1.transitive δ hδμ _ hqiδ
  have hpδ : card ((c ‘ i) ^ μ) ∈ c ‘ δ :=
    (hcard δ hδμ).1.transitive _ (hc.2.2.1.2 _ hqiμ δ hδμ hqiδ) _ (hqSpec i hiμ)
  have hlt := (cardLT_iff_mem_of_isCardinal (hAC.card_spec _).1 (hcard δ hδμ)).mpr hpδ
  have hle : ν ^ μ ≤# card ((c ‘ i) ^ μ) :=
    ((cardLE_of_subset ((hcard i hiμ).1.transitive _ hνci)).function_base μ).trans (hAC.card_spec _).2.ge
  exact ⟨hle.trans hlt.1, fun h ↦ hlt.2 (h.trans hle)⟩

theorem normal_sequence_successor_powers_club (hAC : HasChoice V) {c μ κ : V}
    (hκ : IsCardinal κ) (hμ : IsCardinal μ) (hreg : IsRegular μ) (hωμ : (ω : V) ∈ μ)
    (hc : IsNormalOrdinalFunction c μ κ) (hcof : IsCofinal (range c) κ)
    (hcard : ∀ i ∈ μ, IsCardinal (c ‘ i)) (hs : SmallBasePowers κ μ)
    (hlocal : ∀ i ∈ μ, (c ‘ i) ^ cofinality (c ‘ i) ≋ hartogs (c ‘ i)) :
    ∃ C, IsClubInOrdinal C μ ∧ ∀ i ∈ C, (c ‘ i) ^ μ ≋ hartogs (c ‘ i) := by
  obtain ⟨C, hC, hGood⟩ := normal_sequence_small_powers_club hAC hκ hμ hreg hωμ hc hcof hcard hs
  refine ⟨C, hC, fun i hi ↦ ?_⟩
  obtain ⟨hlim, hωi, hsi⟩ := hGood i hi
  have hiμ := hC.1.2.1 i hi
  have hωci : (ω : V) ⊆ c ‘ i := subset_trans (hlim.1.transitive _ hωi)
    (hc.2.2.1.index_subset_value hc.1 hc.2.1 hiμ)
  have hcf := subset_trans (hc.cofinality_value_subset hiμ hlim) (hμ.1.transitive _ hiμ)
  have he := hAC.card_power_eq_gimel_of_small_powers_of_cofinality_le (hcard i hiμ) hωci hμ hsi hcf
  apply (hAC.card_spec ((c ‘ i) ^ μ)).2.symm.trans
  rw [he]
  exact (hAC.gimel_spec _).2.trans (hlocal i hiμ)

end LO.FirstOrder.SetTheory
