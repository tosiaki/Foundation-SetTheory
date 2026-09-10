module

public import Foundation.FirstOrder.SetTheory.SingularPowerPlateau

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Cardinal-valued gimel. As with `card`, the ZF definition is totalized;
AC supplies its intended cardinal representative. -/
noncomputable def gimel (κ : V) : V := card (κ ^ cofinality κ)

instance gimel.definable : ℒₛₑₜ-function₁[V] gimel := by unfold gimel; definability

lemma HasChoice.gimel_spec (hAC : HasChoice V) (κ : V) :
    IsCardinal (gimel κ) ∧ gimel κ ≋ κ ^ cofinality κ := hAC.card_spec _

/-- Eventual constancy on the cardinals strictly below κ. -/
def HasPowerPlateauBelow (X κ : V) : Prop :=
  ∃ θ ∈ κ, IsCardinal θ ∧
    ∀ μ ∈ κ, IsCardinal μ → θ ⊆ μ → card (X ^ μ) = card (X ^ θ)

instance HasPowerPlateauBelow.definable : ℒₛₑₜ-relation[V] HasPowerPlateauBelow := by
  unfold HasPowerPlateauBelow
  definability

lemma HasChoice.power_mem_powerBelow_of_no_plateau (hAC : HasChoice V)
    {X κ μ : V} (hX : IsNonempty X) (hμ : IsCardinal μ) (hμκ : μ ∈ κ)
    (hNo : ¬ HasPowerPlateauBelow X κ) : card (X ^ μ) ∈ cardinalPowerBelow X κ := by
  have hSub := power_subset_cardinalPowerBelow (X := X) hμ hμκ
  letI : IsOrdinal (card (X ^ μ)) := (hAC.card_spec _).1.1
  letI : IsOrdinal (cardinalPowerBelow X κ) := (hAC.cardinalPowerBelow_isCardinal X κ).1
  rcases IsOrdinal.subset_iff.mp hSub with he | hm
  · apply False.elim
    apply hNo
    refine ⟨μ, hμκ, hμ, ?_⟩
    intro ν hνκ hν hμν
    apply subset_antisymm
    · rw [he]
      exact power_subset_cardinalPowerBelow hν hνκ
    · exact hAC.card_mono (function_cardLE_of_domain_subset hX hμν)
  · exact hm

/-- Without a plateau the strict-bound supremum has exactly the original
cofinality. The map on all ordinal indices is α ↦ |X ^ |α||. -/
theorem HasChoice.cofinality_powerBelow_of_no_plateau (hAC : HasChoice V)
    {X κ : V} (hX : IsNonempty X) (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hNo : ¬ HasPowerPlateauBelow X κ) :
    cofinality (cardinalPowerBelow X κ) = cofinality κ := by
  let S := cardinalPowerBelow X κ
  let T : V → V := fun α ↦ card (X ^ card α)
  have hT : ∀ α ∈ κ, T α ∈ S := by
    intro α hα
    have ho := hκ.1.of_mem hα
    exact hAC.power_mem_powerBelow_of_no_plateau hX (card_isCardinal_of_isOrdinal ho)
      (card_mem_of_mem_of_isCardinal hκ ho hα) hNo
  obtain ⟨f, hf, hg⟩ := graph_exists_mem_function_of_definableFunction κ S T
    (by dsimp [T]; definability) hT
  have hv : ∀ α ∈ κ, f ‘ α = T α := by
    intro α hα
    exact value_eq_of_kpair_mem hf ((hg α hα _).mpr rfl)
  have hNondec : IsNondecreasingFunction f κ S := by
    refine ⟨hf, ?_⟩
    intro α hα β hβ hαβ
    rw [hv α hα, hv β hβ]
    exact hAC.card_mono (function_cardLE_of_domain_subset hX
      (hAC.card_mono (cardLE_of_subset ((hκ.1.of_mem hβ).transitive _ hαβ))))
  have hUnion : ⋃ˢ range f = S := by
    apply subset_antisymm
    · intro x hx
      obtain ⟨Y, hY, hxY⟩ := mem_sUnion_iff.mp hx
      obtain ⟨α, hαY⟩ := mem_range_iff.mp hY
      have hα := (mem_of_mem_functions hf hαY).1
      rw [(hg α hα Y).mp hαY] at hxY
      exact power_subset_cardinalPowerBelow (card_isCardinal_of_isOrdinal (hκ.1.of_mem hα))
        (card_mem_of_mem_of_isCardinal hκ (hκ.1.of_mem hα) hα) x hxY
    · intro x hx
      obtain ⟨Y, hY, hxY⟩ := mem_sUnion_iff.mp hx
      obtain ⟨μ, hμκ, hμ, rfl⟩ := mem_cardinalPowerSpectrum.mp hY
      have he : T μ = card (X ^ μ) := by dsimp [T]; rw [card_eq_self_of_isCardinal hμ]
      exact mem_sUnion_iff.mpr ⟨_, mem_range_of_kpair_mem
        ((hg μ hμκ _).mpr he.symm), hxY⟩
  have hSord : IsOrdinal S := (hAC.cardinalPowerBelow_isCardinal X κ).1
  have hLim : IsLimitOrdinal S := by
    refine ⟨hSord, ?_, ?_⟩
    · intro hz
      have hm := hT 0 (hωκ _ zero_mem_ω)
      rw [hz] at hm
      exact not_mem_empty hm
    · rintro ⟨η, hη⟩
      have hm : η ∈ ⋃ˢ range f := by rw [hUnion, hη]; simp
      obtain ⟨Y, hY, hηY⟩ := mem_sUnion_iff.mp hm
      have hYS := range_subset_of_mem_function hf Y hY
      rw [hη] at hYS
      rcases mem_succ_iff.mp hYS with he | hm
      · exact mem_irrefl η (he ▸ hηY)
      · exact mem_asymm hm hηY
  exact (cofinality_eq_of_isNondecreasingFunction_of_isCofinal hκ.1 hLim
    hNondec ⟨range_subset_of_mem_function hf, hUnion⟩).symm

theorem HasChoice.card_power_eq_gimel_powerBelow_of_no_plateau (hAC : HasChoice V)
    {X κ : V} (hX : IsNonempty X) (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hNo : ¬ HasPowerPlateauBelow X κ) :
    card (X ^ κ) = gimel (cardinalPowerBelow X κ) := by
  have h := hAC.power_cardEQ_powerBelow_cofinality hX hκ hωκ
  have he := subset_antisymm (hAC.card_mono h.le) (hAC.card_mono h.ge)
  rw [← hAC.cofinality_powerBelow_of_no_plateau hX hκ hωκ hNo] at he
  exact he

lemma HasChoice.cardinal_subset_gimel (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) : κ ⊆ gimel κ := by
  have hωC := omega_subset_of_isLimitOrdinal (cofinality_isLimitOrdinal_of_isLimitOrdinal
    (isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ))
  have hOne : (1 : V) ⊆ cofinality κ := subset_trans
    ((inferInstance : IsOrdinal (ω : V)).transitive _ one_mem_ω) hωC
  have hInj := (base_cardLE_function_one κ).trans
    (function_cardLE_of_domain_subset ⟨0, hωκ _ zero_mem_ω⟩ hOne)
  have h := hAC.card_mono hInj
  rwa [card_eq_self_of_isCardinal hκ] at h

lemma HasChoice.gimel_subset_two_power (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) : gimel κ ⊆ card ((2 : V) ^ κ) :=
  hAC.card_mono (function_cardLE_two_pow_base hκ hωκ
    (cofinality_subset_of_isLimitOrdinal (isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ)))

lemma HasChoice.twoPowerBelow_subset_two_power (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) : cardinalPowerBelow (2 : V) κ ⊆ card ((2 : V) ^ κ) := by
  apply cardinalPowerBelow_subset
  intro μ hμ _
  exact hAC.card_mono (function_cardLE_of_domain_subset ⟨0, by simp⟩ (hκ.1.transitive _ hμ))

theorem HasChoice.card_two_power_eq_gimel_of_regular (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hReg : IsRegular κ) :
    card ((2 : V) ^ κ) = gimel κ := by
  have h := function_cardEQ_two_pow_of_subset hκ hωκ
    (subset_trans ((inferInstance : IsOrdinal (ω : V)).transitive _ two_mem_ω) hωκ)
    (subset_refl κ)
  change card ((2 : V) ^ κ) = card (κ ^ cofinality κ)
  rw [hReg]
  exact subset_antisymm (hAC.card_mono h.ge) (hAC.card_mono h.le)

theorem HasChoice.card_two_power_eq_powerBelow_of_singular_plateau (hAC : HasChoice V)
    {κ : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hSing : cofinality κ ∈ κ)
    (hPlateau : HasPowerPlateauBelow (2 : V) κ) :
    card ((2 : V) ^ κ) = cardinalPowerBelow (2 : V) κ := by
  obtain ⟨θ, hθκ, hθ, hStable⟩ := hPlateau
  rw [hAC.cardinalPowerBelow_eq_of_eventually_constant ⟨0, by simp⟩ hθ hθκ hStable]
  exact hAC.card_power_eq_of_eventually_constant ⟨0, by simp⟩ hκ hωκ hSing hθ hθκ hStable

/-- The plateau formula combines the regular and singular cases. -/
theorem HasChoice.card_two_power_eq_powerBelow_mul_gimel_of_plateau (hAC : HasChoice V)
    {κ : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hPlateau : HasPowerPlateauBelow (2 : V) κ) :
    card ((2 : V) ^ κ) = cardMul (cardinalPowerBelow (2 : V) κ) (gimel κ) := by
  let S := cardinalPowerBelow (2 : V) κ
  have hS : IsCardinal S := hAC.cardinalPowerBelow_isCardinal _ _
  have hG := (hAC.gimel_spec κ).1
  have hωG : (ω : V) ⊆ gimel κ := subset_trans hωκ (hAC.cardinal_subset_gimel hκ hωκ)
  have hG0 : gimel κ ≠ 0 := by
    intro hz
    have hm := hωG _ zero_mem_ω
    rw [hz] at hm
    exact not_mem_empty hm
  by_cases hReg : IsRegular κ
  · have hEq := hAC.card_two_power_eq_gimel_of_regular hκ hωκ hReg
    have hSG : S ⊆ gimel κ := hEq ▸ hAC.twoPowerBelow_subset_two_power hκ
    have hTwo : (2 : V) ≤# S := (base_cardLE_function_one (2 : V)).trans
      ((hAC.card_spec _).2.ge.trans (cardLE_of_subset
        (power_subset_cardinalPowerBelow (isCardinal_of_mem_ω one_mem_ω) (hωκ _ one_mem_ω))))
    have hTwoS := (cardLE_iff_subset_of_isCardinal (isCardinal_of_mem_ω two_mem_ω) hS).mp hTwo
    have hS0 : S ≠ 0 := by
      intro hz
      have hm : (0 : V) ∈ S := hTwoS _ (by simp)
      rw [hz] at hm
      exact not_mem_empty hm
    rw [hEq]
    change gimel κ = cardMul S (gimel κ)
    rw [cardMul_comm_of_isCardinal hS hG,
      cardMul_eq_self_of_isCardinal_of_ω_subset_of_subset_of_ne_zero hG hS hωG hSG hS0]
  · have hLim := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ
    letI : IsOrdinal κ := hκ.1
    letI : IsOrdinal (cofinality κ) := (cofinality_isCardinal_of_isLimitOrdinal hLim).1
    have hSing : cofinality κ ∈ κ := by
      rcases IsOrdinal.subset_iff.mp (cofinality_subset_of_isLimitOrdinal hLim) with he | hm
      · exact (hReg he).elim
      · exact hm
    have hEq := hAC.card_two_power_eq_powerBelow_of_singular_plateau hκ hωκ hSing hPlateau
    have hGS : gimel κ ⊆ S := by
      change gimel κ ⊆ cardinalPowerBelow (2 : V) κ
      rw [← hEq]
      exact hAC.gimel_subset_two_power hκ hωκ
    have hωS : (ω : V) ⊆ S := subset_trans hωG hGS
    rw [hEq]
    exact (cardMul_eq_self_of_isCardinal_of_ω_subset_of_subset_of_ne_zero hS hG hωS hGS hG0).symm

theorem HasChoice.card_two_power_hartogs_eq_gimel (hAC : HasChoice V)
    {κ : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) :
    card ((2 : V) ^ hartogs κ) = gimel (hartogs κ) := by
  have hH := hartogs_least_cardinal_above_of_isCardinal hκ
  exact hAC.card_two_power_eq_gimel_of_regular hH.1
    (subset_trans hωκ (hH.1.1.transitive _ hH.2.1)) (hAC.hartogs_isRegular hκ hωκ)

section ZFC
variable [V ⊧ₘ* 𝗔𝗖]

theorem cofinality_twoPowerBelow_of_no_plateau {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hNo : ¬ HasPowerPlateauBelow (2 : V) κ) :
    cofinality (cardinalPowerBelow (2 : V) κ) = cofinality κ :=
  (models_AC_iff.mp inferInstance).cofinality_powerBelow_of_no_plateau ⟨0, by simp⟩ hκ hωκ hNo

theorem card_two_power_eq_gimel_of_regular {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hReg : IsRegular κ) :
    card ((2 : V) ^ κ) = gimel κ :=
  (models_AC_iff.mp inferInstance).card_two_power_eq_gimel_of_regular hκ hωκ hReg

theorem card_two_power_hartogs_eq_gimel {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) :
    card ((2 : V) ^ hartogs κ) = gimel (hartogs κ) :=
  (models_AC_iff.mp inferInstance).card_two_power_hartogs_eq_gimel hκ hωκ

theorem card_two_power_eq_gimel_powerBelow_of_no_plateau {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hNo : ¬ HasPowerPlateauBelow (2 : V) κ) :
    card ((2 : V) ^ κ) = gimel (cardinalPowerBelow (2 : V) κ) :=
  (models_AC_iff.mp inferInstance).card_power_eq_gimel_powerBelow_of_no_plateau
    ⟨0, by simp⟩ hκ hωκ hNo

theorem card_two_power_eq_powerBelow_mul_gimel_of_plateau {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hPlateau : HasPowerPlateauBelow (2 : V) κ) :
    card ((2 : V) ^ κ) = cardMul (cardinalPowerBelow (2 : V) κ) (gimel κ) :=
  (models_AC_iff.mp inferInstance).card_two_power_eq_powerBelow_mul_gimel_of_plateau
    hκ hωκ hPlateau

open Classical in
/-- Unified formula; in particular it gives both requested limit-cardinal cases. -/
theorem card_two_power_eq_gimel_cases {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) :
    card ((2 : V) ^ κ) =
      if HasPowerPlateauBelow (2 : V) κ then
        cardMul (cardinalPowerBelow (2 : V) κ) (gimel κ)
      else gimel (cardinalPowerBelow (2 : V) κ) := by
  classical
  have hAC : HasChoice V := models_AC_iff.mp inferInstance
  split
  · exact hAC.card_two_power_eq_powerBelow_mul_gimel_of_plateau hκ hωκ ‹_›
  · exact hAC.card_power_eq_gimel_powerBelow_of_no_plateau ⟨0, by simp⟩ hκ hωκ ‹_›

end ZFC
end LO.FirstOrder.SetTheory
