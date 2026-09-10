module

public import Foundation.FirstOrder.SetTheory.LimitCardinalPower
public import Foundation.FirstOrder.SetTheory.Gimel

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A smaller base whose power already dominates the larger base determines
the larger power. This absorption argument is entirely in ZF. -/
theorem power_cardEQ_of_base_cardLE_power {A B μ : V}
    (hμ : IsCardinal μ) (hωμ : (ω : V) ⊆ μ)
    (hAB : A ≤# B) (hBA : B ≤# A ^ μ) : B ^ μ ≋ A ^ μ :=
  ⟨(hBA.function_base μ).trans (iterated_power_cardLE_self hμ hωμ A), hAB.function_base μ⟩

theorem power_cardEQ_smaller_base_of_large_power {κ ν μ : V}
    (hκ : IsCardinal κ) (hνκ : ν ∈ κ) (hμ : IsCardinal μ) (hωμ : (ω : V) ⊆ μ)
    (hLarge : κ ≤# ν ^ μ) : κ ^ μ ≋ ν ^ μ :=
  power_cardEQ_of_base_cardLE_power hμ hωμ
    (cardLE_of_subset (hκ.1.transitive _ hνκ)) hLarge

/-- Every smaller cardinal base has power strictly below κ. -/
def SmallBasePowers (κ μ : V) : Prop :=
  ∀ ν ∈ κ, IsCardinal ν → ν ^ μ <# κ

instance SmallBasePowers.definable : ℒₛₑₜ-relation[V] SmallBasePowers := by
  unfold SmallBasePowers
  definability

/-- The small-power alternative forces the exponent itself below κ. -/
lemma SmallBasePowers.exponent_mem {κ μ : V} (hSmall : SmallBasePowers κ μ)
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hμ : IsCardinal μ) : μ ∈ κ := by
  have hNo : ¬ κ ≤# μ := by
    intro h
    exact (hSmall 2 (hωκ _ two_mem_ω) (isCardinal_of_mem_ω two_mem_ω)).2
      (h.trans ((cardLT_power μ).1.trans (two_pow_cardEQ_power μ).ge))
  letI : IsOrdinal μ := hμ.1
  letI : IsOrdinal κ := hκ.1
  rcases IsOrdinal.mem_trichotomy (α := μ) (β := κ) with hm | he | hm
  · exact hm
  · have hle : κ ≤# μ := by rw [he]
    exact (hNo hle).elim
  · exact (hNo (cardLE_of_subset (hμ.1.transitive _ hm))).elim

lemma HasChoice.smallBasePowers_of_no_large_power (hAC : HasChoice V) {κ μ : V}
    (hκ : IsCardinal κ)
    (hNo : ¬ ∃ ν ∈ κ, IsCardinal ν ∧ κ ≤# ν ^ μ) : SmallBasePowers κ μ := by
  intro ν hνκ hν
  have hNot : ¬ κ ≤# ν ^ μ := fun h ↦ hNo ⟨ν, hνκ, hν, h⟩
  refine ⟨?_, hNot⟩
  have hP := hAC.card_spec (ν ^ μ)
  letI : IsOrdinal (card (ν ^ μ)) := hP.1.1
  letI : IsOrdinal κ := hκ.1
  rcases IsOrdinal.subset_or_supset (card (ν ^ μ)) κ with hPK | hKP
  · exact hP.2.ge.trans (cardLE_of_subset hPK)
  · exact (hNot ((cardLE_of_subset hKP).trans hP.2.le)).elim

theorem HasChoice.power_cardEQ_base_of_small_powers_of_lt_cofinality (hAC : HasChoice V)
    {κ μ : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hμ : IsCardinal μ)
    (hPos : μ ≠ 0) (hSmall : SmallBasePowers κ μ) (hμC : μ ∈ cofinality κ) :
    κ ^ μ ≋ κ := by
  have hf := smallerBasePowerFamily_mem (μ := μ) hκ.1
  have hUnion := power_eq_union_smaller_bases_of_lt_cofinality hκ hωκ hμC
  constructor
  · rw [hUnion]
    apply hAC.sUnion_cardLE_of_bound hκ hωκ (hAC.range_cardLE hf)
    intro P hP
    obtain ⟨α, hαP⟩ := mem_range_iff.mp hP
    have hα := (mem_of_mem_functions hf hαP).1
    have hv := value_eq_of_kpair_mem hf hαP
    rw [smallerBasePowerFamily_value hκ.1 hα] at hv
    rw [← hv]
    have ho := hκ.1.of_mem hα
    exact ((card_cardEQ_of_isOrdinal ho).ge.function_base μ).trans
      (hSmall (card α) (card_mem_of_mem_of_isCardinal hκ ho hα)
        (card_isCardinal_of_isOrdinal ho)).1
  · exact base_cardLE_power_of_positive_ordinal ⟨0, hωκ _ zero_mem_ω⟩ hμ.1 hPos

theorem HasChoice.card_power_eq_base_of_small_powers_of_lt_cofinality (hAC : HasChoice V)
    {κ μ : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hμ : IsCardinal μ)
    (hPos : μ ≠ 0) (hSmall : SmallBasePowers κ μ) (hμC : μ ∈ cofinality κ) :
    card (κ ^ μ) = κ :=
  eq_of_isCardinal_of_cardEQ (hAC.card_spec _).1 hκ ((hAC.card_spec _).2.trans
    (hAC.power_cardEQ_base_of_small_powers_of_lt_cofinality hκ hωκ hμ hPos hSmall hμC))

/-- For a limit base, the small-power supremum is the base itself. -/
theorem HasChoice.cardinalBasePowerSup_eq_of_small_powers (hAC : HasChoice V) {κ μ : V}
    (hκ : IsLimitCardinal κ) (hμ : IsCardinal μ) (hPos : μ ≠ 0)
    (hSmall : SmallBasePowers κ μ) : cardinalBasePowerSup κ μ = κ := by
  apply subset_antisymm
  · intro x hx
    obtain ⟨τ, hτ, hxτ⟩ := mem_sUnion_iff.mp hx
    obtain ⟨ν, hνκ, hν, rfl⟩ := mem_cardinalBasePowerSpectrum.mp hτ
    exact (cardLE_iff_subset_of_isCardinal (hAC.card_spec _).1 hκ.1).mp
      ((hAC.card_spec _).2.le.trans (hSmall ν hνκ hν).1) x hxτ
  · intro x hx
    have hν := hartogs_isCardinal x
    have hxν := ordinal_mem_hartogs (hκ.1.1.of_mem hx)
    have hInj := (base_cardLE_power_of_positive_ordinal ⟨x, hxν⟩ hμ.1 hPos).trans
      ((hAC.card_spec _).2.ge.trans (cardLE_of_subset
        (power_subset_cardinalBasePowerSup (μ := μ) hν (hκ.hartogs_mem hx))))
    exact (cardLE_iff_subset_of_isCardinal hν (hAC.cardinalBasePowerSup_isCardinal κ μ)).mp hInj x hxν

/-- At or above the cofinality, the limit-base formula reduces to gimel. -/
theorem HasChoice.card_limit_power_eq_gimel_of_small_powers (hAC : HasChoice V) {κ μ : V}
    (hκ : IsLimitCardinal κ) (hμ : IsCardinal μ) (hSmall : SmallBasePowers κ μ)
    (hCμ : cofinality κ ⊆ μ) : card (κ ^ μ) = gimel κ := by
  have hωμ := subset_trans (omega_subset_of_isLimitOrdinal
    (cofinality_isLimitOrdinal_of_isLimitOrdinal
      (isLimitOrdinal_of_isCardinal_of_ω_subset hκ.1 hκ.2.1))) hCμ
  have hPos : μ ≠ 0 := by
    intro hz
    have hm := hωμ _ zero_mem_ω
    rw [hz] at hm
    exact not_mem_empty hm
  have he := hAC.card_limit_power_eq_basePowerSup_power hκ hμ hCμ
  rw [hAC.cardinalBasePowerSup_eq_of_small_powers hκ hμ hPos hSmall] at he
  exact he

/-- An infinite Hartogs cardinal is regular, even when its argument is not
already presented as an infinite initial ordinal. -/
lemma HasChoice.hartogs_isRegular_of_omega_subset (hAC : HasChoice V) {X : V}
    (hωH : (ω : V) ⊆ hartogs X) : IsRegular (hartogs X) := by
  have hC := hAC.card_spec X
  have he : hartogs X = hartogs (card X) := subset_antisymm
    (hartogs_mono_of_cardLE hC.2.ge) (hartogs_mono_of_cardLE hC.2.le)
  rw [he] at hωH ⊢
  have hωC : (ω : V) ⊆ card X := by
    letI : IsOrdinal (card X) := hC.1.1
    rcases IsOrdinal.mem_trichotomy (α := card X) (β := (ω : V)) with hFin | hEq | hInf
    · have hSuccω := ω_succ_closed hFin
      have hHS : hartogs (card X) ⊆ succ (card X) :=
        (hartogs_least_cardinal_above_of_isCardinal hC.1).2.2 _
          (isCardinal_of_mem_ω hSuccω) (by simp)
      exact (mem_irrefl (succ (card X)) (hHS _ (hωH _ hSuccω))).elim
    · rw [hEq]
    · exact hC.1.1.transitive _ hInf
  exact hAC.hartogs_isRegular hC.1 hωC

lemma HasChoice.regular_of_not_limitCardinal (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hNot : ¬ IsLimitCardinal κ) : IsRegular κ := by
  have hex : ∃ X : V, κ = hartogs X := by
    by_contra hn
    exact hNot ⟨hκ, hωκ, hn⟩
  obtain ⟨X, rfl⟩ := hex
  exact hAC.hartogs_isRegular_of_omega_subset hωκ

/-- The high-exponent small-power case cannot occur at a successor base. -/
lemma HasChoice.isLimitCardinal_of_small_powers_of_cofinality_le (hAC : HasChoice V)
    {κ μ : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hμ : IsCardinal μ)
    (hSmall : SmallBasePowers κ μ) (hCμ : cofinality κ ⊆ μ) : IsLimitCardinal κ := by
  by_contra hNot
  have hReg := hAC.regular_of_not_limitCardinal hκ hωκ hNot
  change cofinality κ = κ at hReg
  have hκμ : κ ⊆ μ := by simpa only [hReg] using hCμ
  exact mem_irrefl μ (hκμ μ (hSmall.exponent_mem hκ hωκ hμ))

theorem HasChoice.card_power_eq_gimel_of_small_powers_of_cofinality_le (hAC : HasChoice V)
    {κ μ : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hμ : IsCardinal μ)
    (hSmall : SmallBasePowers κ μ) (hCμ : cofinality κ ⊆ μ) : card (κ ^ μ) = gimel κ :=
  hAC.card_limit_power_eq_gimel_of_small_powers
    (hAC.isLimitCardinal_of_small_powers_of_cofinality_le hκ hωκ hμ hSmall hCμ) hμ hSmall hCμ

theorem HasChoice.card_power_eq_smaller_base_of_large_power (hAC : HasChoice V) {κ ν μ : V}
    (hκ : IsCardinal κ) (hνκ : ν ∈ κ) (hμ : IsCardinal μ) (hωμ : (ω : V) ⊆ μ)
    (hLarge : κ ≤# ν ^ μ) : card (κ ^ μ) = card (ν ^ μ) := by
  have h := power_cardEQ_smaller_base_of_large_power hκ hνκ hμ hωμ hLarge
  exact subset_antisymm (hAC.card_mono h.le) (hAC.card_mono h.ge)

open Classical in
/-- Correct direction of the cofinality split: below cf κ the value is κ;
at or above cf κ it is gimel κ. The zero exponent is excluded. -/
theorem HasChoice.card_power_eq_of_small_powers (hAC : HasChoice V) {κ μ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hμ : IsCardinal μ) (hPos : μ ≠ 0)
    (hSmall : SmallBasePowers κ μ) :
    card (κ ^ μ) = if μ ∈ cofinality κ then κ else gimel κ := by
  classical
  split
  · exact hAC.card_power_eq_base_of_small_powers_of_lt_cofinality hκ hωκ hμ hPos hSmall ‹_›
  · have hn : μ ∉ cofinality κ := ‹_›
    have hC := cofinality_isCardinal_of_isLimitOrdinal
      (isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ)
    letI : IsOrdinal μ := hμ.1
    letI : IsOrdinal (cofinality κ) := hC.1
    have hCμ : cofinality κ ⊆ μ := by
      rcases IsOrdinal.mem_trichotomy (α := μ) (β := cofinality κ) with hm | he | hm
      · exact (hn hm).elim
      · rw [he]
      · exact hμ.1.transitive _ hm
    exact hAC.card_power_eq_gimel_of_small_powers_of_cofinality_le hκ hωκ hμ hSmall hCμ

section ZFC
variable [V ⊧ₘ* 𝗔𝗖]

theorem card_power_eq_smaller_base_of_large_power {κ ν μ : V}
    (hκ : IsCardinal κ) (hνκ : ν ∈ κ) (hμ : IsCardinal μ) (hωμ : (ω : V) ⊆ μ)
    (hLarge : κ ≤# ν ^ μ) : card (κ ^ μ) = card (ν ^ μ) :=
  (models_AC_iff.mp inferInstance).card_power_eq_smaller_base_of_large_power hκ hνκ hμ hωμ hLarge

open Classical in
theorem card_power_eq_of_small_powers {κ μ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hμ : IsCardinal μ) (hPos : μ ≠ 0)
    (hSmall : SmallBasePowers κ μ) :
    card (κ ^ μ) = if μ ∈ cofinality κ then κ else gimel κ :=
  (models_AC_iff.mp inferInstance).card_power_eq_of_small_powers hκ hωκ hμ hPos hSmall

open Classical in
/-- The two exhaustive alternatives for infinite cardinal bases and exponents. -/
theorem cardinal_power_reduction {κ μ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hμ : IsCardinal μ) (hωμ : (ω : V) ⊆ μ) :
    (∃ ν ∈ κ, IsCardinal ν ∧ κ ≤# ν ^ μ ∧ card (κ ^ μ) = card (ν ^ μ)) ∨
      (SmallBasePowers κ μ ∧ card (κ ^ μ) = if μ ∈ cofinality κ then κ else gimel κ) := by
  classical
  have hAC : HasChoice V := models_AC_iff.mp inferInstance
  by_cases hLarge : ∃ ν ∈ κ, IsCardinal ν ∧ κ ≤# ν ^ μ
  · obtain ⟨ν, hνκ, hν, hLarge⟩ := hLarge
    exact Or.inl ⟨ν, hνκ, hν, hLarge,
      hAC.card_power_eq_smaller_base_of_large_power hκ hνκ hμ hωμ hLarge⟩
  · have hSmall := hAC.smallBasePowers_of_no_large_power hκ hLarge
    have hPos : μ ≠ 0 := by
      intro hz
      have hm := hωμ _ zero_mem_ω
      rw [hz] at hm
      exact not_mem_empty hm
    exact Or.inr ⟨hSmall, hAC.card_power_eq_of_small_powers hκ hωκ hμ hPos hSmall⟩

end ZFC
end LO.FirstOrder.SetTheory
