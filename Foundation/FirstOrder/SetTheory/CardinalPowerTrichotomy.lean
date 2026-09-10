module

public import Foundation.FirstOrder.SetTheory.CardinalPowerReduction

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Least cardinal base preserving a given power, selected without AC using
equinumerosity rather than possibly default-valued cardinal representatives. -/
theorem exists_least_cardinal_power_base {κ μ : V} (hκ : IsCardinal κ) :
    ∃ ρ : V, IsCardinal ρ ∧ ρ ⊆ κ ∧ κ ^ μ ≋ ρ ^ μ ∧
      ∀ ν : V, IsCardinal ν → κ ^ μ ≋ ν ^ μ → ρ ⊆ ν := by
  let P : V → Prop := fun ρ ↦ IsCardinal ρ ∧ κ ^ μ ≋ ρ ^ μ
  have hP : ℒₛₑₜ-predicate[V] P := by unfold P; definability
  obtain ⟨ρ, _, hρ, hLeast⟩ := exists_least_ordinal_of_exists P hP
    ⟨κ, hκ.1, hκ, CardEQ.refl _⟩
  exact ⟨ρ, hρ.1, hLeast κ hκ.1 ⟨hκ, CardEQ.refl _⟩, hρ.2,
    fun ν hν he ↦ hLeast ν hν.1 ⟨hν, he⟩⟩

/-- Outside the binary-power and original-base cases, the least preserving
base is a limit cardinal above the exponent, with cofinality at most it. -/
theorem HasChoice.exists_gimel_power_base (hAC : HasChoice V) {κ μ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hμ : IsCardinal μ) (hωμ : (ω : V) ⊆ μ)
    (hNotBinary : card (κ ^ μ) ≠ card ((2 : V) ^ μ)) (hNotBase : card (κ ^ μ) ≠ κ) :
    ∃ ρ : V, IsLimitCardinal ρ ∧ μ ∈ ρ ∧ ρ ⊆ κ ∧ cofinality ρ ⊆ μ ∧
      card (κ ^ μ) = gimel ρ := by
  obtain ⟨ρ, hρ, hρκ, hPower, hLeast⟩ := exists_least_cardinal_power_base (μ := μ) hκ
  have hCard : card (κ ^ μ) = card (ρ ^ μ) :=
    subset_antisymm (hAC.card_mono hPower.le) (hAC.card_mono hPower.ge)
  have h2κ : (2 : V) ⊆ κ := subset_trans
    ((inferInstance : IsOrdinal (ω : V)).transitive _ two_mem_ω) hωκ
  have hμρ : μ ∈ ρ := by
    letI : IsOrdinal ρ := hρ.1
    letI : IsOrdinal μ := hμ.1
    have hNo : ¬ ρ ⊆ μ := by
      intro hρμ
      have he : κ ^ μ ≋ (2 : V) ^ μ :=
        ⟨hPower.le.trans (function_cardLE_two_pow_of_subsets hμ hωμ hρμ (subset_refl μ)),
          (cardLE_of_subset h2κ).function_base μ⟩
      exact hNotBinary (subset_antisymm (hAC.card_mono he.le) (hAC.card_mono he.ge))
    rcases IsOrdinal.mem_trichotomy (α := ρ) (β := μ) with hm | he | hm
    · exact (hNo (hμ.1.transitive _ hm)).elim
    · exact (hNo (he ▸ subset_refl μ)).elim
    · exact hm
  have hωρ : (ω : V) ⊆ ρ := subset_trans hωμ (hρ.1.transitive _ hμρ)
  have hSmall : SmallBasePowers ρ μ := by
    apply hAC.smallBasePowers_of_no_large_power hρ
    rintro ⟨ν, hνρ, hν, hLarge⟩
    have hAbsorb := power_cardEQ_smaller_base_of_large_power hρ hνρ hμ hωμ hLarge
    have hρν := hLeast ν hν (hPower.trans hAbsorb)
    exact mem_irrefl ν (hρν ν hνρ)
  have hPos : μ ≠ 0 := by
    intro hz
    have hm := hωμ _ zero_mem_ω
    rw [hz] at hm
    exact not_mem_empty hm
  have hCμ : cofinality ρ ⊆ μ := by
    have hNo : μ ∉ cofinality ρ := by
      intro hm
      have hLow := hAC.power_cardEQ_base_of_small_powers_of_lt_cofinality hρ hωρ hμ hPos hSmall hm
      have hEq : κ ^ μ ≋ κ :=
        ⟨(hPower.trans hLow).le.trans (cardLE_of_subset hρκ),
          base_cardLE_power_of_positive_ordinal ⟨0, hωκ _ zero_mem_ω⟩ hμ.1 hPos⟩
      exact hNotBase (eq_of_isCardinal_of_cardEQ (hAC.card_spec _).1 hκ
        ((hAC.card_spec _).2.trans hEq))
    letI : IsOrdinal μ := hμ.1
    letI : IsOrdinal (cofinality ρ) := (cofinality_isCardinal_of_isLimitOrdinal
      (isLimitOrdinal_of_isCardinal_of_ω_subset hρ hωρ)).1
    rcases IsOrdinal.mem_trichotomy (α := μ) (β := cofinality ρ) with hm | he | hm
    · exact (hNo hm).elim
    · rw [he]
    · exact hμ.1.transitive _ hm
  exact ⟨ρ, hAC.isLimitCardinal_of_small_powers_of_cofinality_le hρ hωρ hμ hSmall hCμ,
    hμρ, hρκ, hCμ, hCard.trans
      (hAC.card_power_eq_gimel_of_small_powers_of_cofinality_le hρ hωρ hμ hSmall hCμ)⟩

/-- Exhaustive alternatives for infinite cardinal bases and exponents.
The alternatives need not be mutually exclusive. No GCH is assumed. -/
theorem HasChoice.cardinal_power_trichotomy (hAC : HasChoice V) {κ μ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hμ : IsCardinal μ) (hωμ : (ω : V) ⊆ μ) :
    card (κ ^ μ) = card ((2 : V) ^ μ) ∨ card (κ ^ μ) = κ ∨
      ∃ ρ : V, IsCardinal ρ ∧ μ ∈ ρ ∧ ρ ⊆ κ ∧ cofinality ρ ⊆ μ ∧ card (κ ^ μ) = gimel ρ := by
  by_cases hBinary : card (κ ^ μ) = card ((2 : V) ^ μ)
  · exact Or.inl hBinary
  by_cases hBase : card (κ ^ μ) = κ
  · exact Or.inr (Or.inl hBase)
  obtain ⟨ρ, hρ, hμρ, hρκ, hCμ, he⟩ := hAC.exists_gimel_power_base hκ hωκ hμ hωμ hBinary hBase
  exact Or.inr (Or.inr ⟨ρ, hρ.1, hμρ, hρκ, hCμ, he⟩)

theorem HasChoice.power_cardEQ_trichotomy (hAC : HasChoice V) {κ μ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hμ : IsCardinal μ) (hωμ : (ω : V) ⊆ μ) :
    κ ^ μ ≋ (2 : V) ^ μ ∨ κ ^ μ ≋ κ ∨
      ∃ ρ : V, IsCardinal ρ ∧ μ ∈ ρ ∧ ρ ⊆ κ ∧ cofinality ρ ⊆ μ ∧ κ ^ μ ≋ gimel ρ := by
  rcases hAC.cardinal_power_trichotomy hκ hωκ hμ hωμ with he | he | ⟨ρ, hρ, hμρ, hρκ, hCμ, he⟩
  · have h := (hAC.card_spec (κ ^ μ)).2.symm
    rw [he] at h
    exact Or.inl (h.trans (hAC.card_spec _).2)
  · have h := (hAC.card_spec (κ ^ μ)).2.symm
    rw [he] at h
    exact Or.inr (Or.inl h)
  · have h := (hAC.card_spec (κ ^ μ)).2.symm
    rw [he] at h
    exact Or.inr (Or.inr ⟨ρ, hρ, hμρ, hρκ, hCμ, h⟩)

section ZFC
variable [V ⊧ₘ* 𝗔𝗖]

theorem cardinal_power_trichotomy {κ μ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hμ : IsCardinal μ) (hωμ : (ω : V) ⊆ μ) :
    card (κ ^ μ) = card ((2 : V) ^ μ) ∨ card (κ ^ μ) = κ ∨
      ∃ ρ : V, IsCardinal ρ ∧ μ ∈ ρ ∧ ρ ⊆ κ ∧ cofinality ρ ⊆ μ ∧ card (κ ^ μ) = gimel ρ :=
  (models_AC_iff.mp inferInstance).cardinal_power_trichotomy hκ hωκ hμ hωμ

theorem power_cardEQ_trichotomy {κ μ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hμ : IsCardinal μ) (hωμ : (ω : V) ⊆ μ) :
    κ ^ μ ≋ (2 : V) ^ μ ∨ κ ^ μ ≋ κ ∨
      ∃ ρ : V, IsCardinal ρ ∧ μ ∈ ρ ∧ ρ ⊆ κ ∧ cofinality ρ ⊆ μ ∧ κ ^ μ ≋ gimel ρ :=
  (models_AC_iff.mp inferInstance).power_cardEQ_trichotomy hκ hωκ hμ hωμ

end ZFC
end LO.FirstOrder.SetTheory
