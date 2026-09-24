module

public import Foundation.FirstOrder.SetTheory.NormalSequencePowerClub
public import Foundation.FirstOrder.SetTheory.TruncationFamily

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem normal_sequence_power_cardLE_successor_of_stationary (hAC : HasChoice V) {c μ κ S : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hμ : IsCardinal μ) (hreg : IsRegular μ) (hωμ : (ω : V) ∈ μ)
    (hc : IsNormalOrdinalFunction c μ κ) (hcof : IsCofinal (range c) κ)
    (hcard : ∀ i ∈ μ, IsCardinal (c ‘ i)) (hs : SmallBasePowers κ μ)
    (hS : IsStationaryInOrdinal S μ)
    (hlocal : ∀ i ∈ S, (c ‘ i) ^ cofinality (c ‘ i) ≋ hartogs (c ‘ i)) :
    κ ^ μ ≤# hartogs κ := by
  obtain ⟨C, hC, hGood⟩ := normal_sequence_small_powers_club hAC hκ hμ hreg hωμ hc hcof hcard hs
  obtain ⟨E, hE⟩ := exists_truncation_encoders hAC hκ hωκ hc.2.2.1.1 hs
  obtain ⟨q, hq, hinj, hAD, hv⟩ := exists_truncation_family hAC hκ.1
    (isLimitOrdinal_of_isCardinal_of_ω_subset hμ (hμ.1.transitive _ hωμ))
    ⟨hc.2.2.1, hcof⟩ (fun i hi ↦ (hE i hi).1)
  have hQ : range q ≤# hartogs κ := by
    apply almostDisjoint_cardLE_successor_of_uniform_stationary_bounds hAC hκ hωκ hμ hreg hωμ hs hAD
      (hS.inter_club hC hμ hreg hωμ)
    intro a ha
    obtain ⟨f, hfa⟩ := mem_range_iff.mp ha
    have hf := (mem_of_mem_functions hq hfa).1
    refine ⟨c, hc, hcof, ?_⟩
    intro i hi
    obtain ⟨hiS, hiC⟩ := mem_inter_iff.mp hi
    have hiμ := hC.1.2.1 i hiC
    obtain ⟨hlim, hωi, hsi⟩ := hGood i hiC
    have hiOrd := hlim.1
    have hωci : (ω : V) ⊆ c ‘ i := subset_trans (hiOrd.transitive _ hωi)
      (hc.2.2.1.index_subset_value hc.1 hc.2.1 hiμ)
    have hcf := subset_trans (hc.cofinality_value_subset hiμ hlim) (hμ.1.transitive _ hiμ)
    have he := hAC.card_power_eq_gimel_of_small_powers_of_cofinality_le
      (hcard i hiμ) hωci hμ hsi hcf
    have hCP : (c ‘ i) ^ μ ≋ hartogs (c ‘ i) := by
      apply (hAC.card_spec ((c ‘ i) ^ μ)).2.symm.trans
      rw [he]
      exact (hAC.gimel_spec _).2.trans (hlocal i hiS)
    have h0ci : (0 : V) ∈ c ‘ i := hc.2.2.1.index_subset_value hc.1 hc.2.1 hiμ
      0 (hiOrd.transitive _ hωi _ zero_mem_ω)
    have hAi : c ‘ i ∪ {0} = c ‘ i := by
      apply mem_ext
      intro x
      simp only [mem_union_iff, mem_singleton_iff]
      exact ⟨fun h ↦ h.elim id (fun he ↦ he.symm ▸ h0ci), Or.inl⟩
    have hCardEq : card ((c ‘ i) ^ μ) = hartogs (c ‘ i) :=
      IsCardinal.eq_of_cardEQ (hAC.card_spec _).1 (hartogs_isCardinal _)
        ((hAC.card_spec _).2.trans hCP)
    rw [← value_eq_of_kpair_mem hq hfa, hv f hf i hiμ]
    have hout := range_subset_of_mem_function (hE i hiμ).2 _
      (value_mem_range (hE i hiμ).2 (truncatedFunction_mem f (c ‘ i) μ))
    rwa [hAi, hCardEq] at hout
  exact (CardEQ.of_bijective ⟨mem_function_range_of_mem_function hq, hinj, rfl⟩).le.trans hQ

theorem normal_sequence_power_cardLE_successor (hAC : HasChoice V) {c μ κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hμ : IsCardinal μ) (hreg : IsRegular μ) (hωμ : (ω : V) ∈ μ)
    (hc : IsNormalOrdinalFunction c μ κ) (hcof : IsCofinal (range c) κ)
    (hcard : ∀ i ∈ μ, IsCardinal (c ‘ i)) (hs : SmallBasePowers κ μ)
    (hlocal : ∀ i ∈ μ, (c ‘ i) ^ cofinality (c ‘ i) ≋ hartogs (c ‘ i)) :
    κ ^ μ ≤# hartogs κ := by
  obtain ⟨C, hC, _⟩ := normal_sequence_small_powers_club hAC hκ hμ hreg hωμ hc hcof hcard hs
  exact normal_sequence_power_cardLE_successor_of_stationary hAC hκ hωκ hμ hreg hωμ
    hc hcof hcard hs (hC.stationary hμ hreg hωμ) (fun i hi ↦ hlocal i (hC.1.2.1 i hi))

/-- A stationary set of local successor values suffices for the transfer. -/
theorem power_cofinality_cardEQ_successor_of_stationary_normal_sequence
    (hAC : HasChoice V) {κ c S : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hωcf : (ω : V) ∈ cofinality κ)
    (hs : SmallBasePowers κ (cofinality κ))
    (hc : IsNormalOrdinalFunction c (cofinality κ) κ) (hcof : IsCofinal (range c) κ)
    (hcard : ∀ i ∈ cofinality κ, IsCardinal (c ‘ i))
    (hS : IsStationaryInOrdinal S (cofinality κ))
    (hlocal : ∀ i ∈ S, (c ‘ i) ^ cofinality (c ‘ i) ≋ hartogs (c ‘ i)) :
    κ ^ cofinality κ ≋ hartogs κ := by
  have hlim := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ
  have hu := normal_sequence_power_cardLE_successor_of_stationary hAC hκ hωκ
    (cofinality_isCardinal_of_isLimitOrdinal hlim) (cofinality_isRegular_of_isLimitOrdinal hlim)
    hωcf hc hcof hcard hs hS hlocal
  have hp := hAC.card_spec (κ ^ cofinality κ)
  have hlow := hartogs_least κ (card (κ ^ cofinality κ)) hp.1.1
    (fun h ↦ not_cardLE_power_cofinality_of_isCardinal_of_ω_subset hκ hωκ (hp.2.ge.trans h))
  exact ⟨hu, (cardLE_of_subset hlow).trans hp.2.le⟩

/-- Local successor values of gimel along a normal cardinal sequence imply
gimel κ = κ⁺. The small-power hypothesis itself forces cf κ < κ, so
singularity need not be repeated as an independent assumption. -/
theorem power_cofinality_cardEQ_successor_of_normal_sequence (hAC : HasChoice V) {κ c : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hωcf : (ω : V) ∈ cofinality κ)
    (hs : SmallBasePowers κ (cofinality κ))
    (hc : IsNormalOrdinalFunction c (cofinality κ) κ) (hcof : IsCofinal (range c) κ)
    (hcard : ∀ i ∈ cofinality κ, IsCardinal (c ‘ i))
    (hlocal : ∀ i ∈ cofinality κ, (c ‘ i) ^ cofinality (c ‘ i) ≋ hartogs (c ‘ i)) :
    κ ^ cofinality κ ≋ hartogs κ := by
  have hlim := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ
  have hu := normal_sequence_power_cardLE_successor hAC hκ hωκ
    (cofinality_isCardinal_of_isLimitOrdinal hlim) (cofinality_isRegular_of_isLimitOrdinal hlim)
    hωcf hc hcof hcard hs hlocal
  have hp := hAC.card_spec (κ ^ cofinality κ)
  have hlow := hartogs_least κ (card (κ ^ cofinality κ)) hp.1.1
    (fun h ↦ not_cardLE_power_cofinality_of_isCardinal_of_ω_subset hκ hωκ (hp.2.ge.trans h))
  exact ⟨hu, (cardLE_of_subset hlow).trans hp.2.le⟩

theorem gimel_eq_successor_of_stationary_normal_sequence
    (hAC : HasChoice V) {κ c S : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hωcf : (ω : V) ∈ cofinality κ)
    (hs : SmallBasePowers κ (cofinality κ))
    (hc : IsNormalOrdinalFunction c (cofinality κ) κ) (hcof : IsCofinal (range c) κ)
    (hcard : ∀ i ∈ cofinality κ, IsCardinal (c ‘ i))
    (hS : IsStationaryInOrdinal S (cofinality κ))
    (hlocal : ∀ i ∈ S, (c ‘ i) ^ cofinality (c ‘ i) ≋ hartogs (c ‘ i)) :
    gimel κ = hartogs κ :=
  IsCardinal.eq_of_cardEQ (hAC.gimel_spec κ).1 (hartogs_isCardinal κ)
    ((hAC.gimel_spec κ).2.trans
      (power_cofinality_cardEQ_successor_of_stationary_normal_sequence
        hAC hκ hωκ hωcf hs hc hcof hcard hS hlocal))

theorem gimel_eq_successor_of_normal_sequence (hAC : HasChoice V) {κ c : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hωcf : (ω : V) ∈ cofinality κ)
    (hs : SmallBasePowers κ (cofinality κ))
    (hc : IsNormalOrdinalFunction c (cofinality κ) κ) (hcof : IsCofinal (range c) κ)
    (hcard : ∀ i ∈ cofinality κ, IsCardinal (c ‘ i))
    (hlocal : ∀ i ∈ cofinality κ, (c ‘ i) ^ cofinality (c ‘ i) ≋ hartogs (c ‘ i)) :
    gimel κ = hartogs κ :=
  IsCardinal.eq_of_cardEQ (hAC.gimel_spec κ).1 (hartogs_isCardinal κ)
    ((hAC.gimel_spec κ).2.trans
      (power_cofinality_cardEQ_successor_of_normal_sequence hAC hκ hωκ hωcf hs hc hcof hcard hlocal))

end LO.FirstOrder.SetTheory
