module

public import Foundation.FirstOrder.SetTheory.PowerBelowCofinality

@[expose] public section

namespace LO.FirstOrder.SetTheory

/-!
# Eventual constancy below a singular cardinal

Under AC, an eventual constant value of the powers below a singular cardinal
is also the value at that cardinal. Singularity is expressed explicitly as
`cofinality κ ∈ κ`, alongside the infinite-cardinal hypotheses. No GCH is used.
The argument works for every nonempty base, not just the binary base.
-/

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Monotonicity bounds the terms before the plateau as well as those on it. -/
lemma HasChoice.cardinalPowerBelow_eq_of_eventually_constant (hAC : HasChoice V)
    {X κ θ τ : V} (hX : IsNonempty X) (hθ : IsCardinal θ) (hθκ : θ ∈ κ)
    (hStable : ∀ μ ∈ κ, IsCardinal μ → θ ⊆ μ → card (X ^ μ) = τ) :
    cardinalPowerBelow X κ = τ := by
  have hStart := hStable θ hθκ hθ (subset_refl θ)
  apply subset_antisymm
  · apply cardinalPowerBelow_subset
    intro μ hμκ hμ
    letI : IsOrdinal μ := hμ.1
    letI : IsOrdinal θ := hθ.1
    rcases IsOrdinal.subset_or_supset μ θ with hμθ | hθμ
    · rw [← hStart]
      exact hAC.card_mono (function_cardLE_of_domain_subset hX hμθ)
    · rw [hStable μ hμκ hμ hθμ]
  · rw [← hStart]
    exact power_subset_cardinalPowerBelow hθ hθκ

omit [V ⊧ₘ* 𝗭𝗙] in
lemma omega_subset_of_isLimitOrdinal {α : V} (hα : IsLimitOrdinal α) : (ω : V) ⊆ α := by
  letI : IsOrdinal α := hα.1
  rcases IsOrdinal.mem_trichotomy (α := α) (β := (ω : V)) with hFin | hEq | hInf
  · rcases mem_ω_eq_zero_or_eq_succ hFin with hz | ⟨n, _, hn⟩
    · exact (hα.2.1 hz).elim
    · exact (hα.2.2 ⟨n, hn⟩).elim
  · rw [hEq]
  · exact hα.1.transitive _ hInf

/-- Choose a stage on the plateau which also dominates the cofinality.
Equality with the start of the plateau is harmless; strict increase is not needed. -/
lemma exists_cardinal_stage_above_cofinality {κ θ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hSing : cofinality κ ∈ κ)
    (hθ : IsCardinal θ) (hθκ : θ ∈ κ) :
    ∃ ν ∈ κ, IsCardinal ν ∧ θ ⊆ ν ∧ cofinality κ ⊆ ν ∧ (ω : V) ⊆ ν := by
  have hLim := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ
  have hC := cofinality_isCardinal_of_isLimitOrdinal hLim
  have hωC := omega_subset_of_isLimitOrdinal (cofinality_isLimitOrdinal_of_isLimitOrdinal hLim)
  letI : IsOrdinal θ := hθ.1
  letI : IsOrdinal (cofinality κ) := hC.1
  rcases IsOrdinal.subset_or_supset θ (cofinality κ) with hθC | hCθ
  · exact ⟨cofinality κ, hSing, hC, hθC, subset_refl _, hωC⟩
  · exact ⟨θ, hθκ, hθ, subset_refl _, hCθ, subset_trans hωC hCθ⟩

/-- A plateau below a singular cardinal persists at the singular cardinal. -/
theorem HasChoice.power_cardEQ_of_eventually_constant (hAC : HasChoice V)
    {X κ θ τ : V} (hX : IsNonempty X)
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hSing : cofinality κ ∈ κ)
    (hθ : IsCardinal θ) (hθκ : θ ∈ κ)
    (hStable : ∀ μ ∈ κ, IsCardinal μ → θ ⊆ μ → card (X ^ μ) = τ) :
    X ^ κ ≋ τ := by
  have hBelow := hAC.cardinalPowerBelow_eq_of_eventually_constant hX hθ hθκ hStable
  obtain ⟨ν, hνκ, hν, hθν, hCν, hων⟩ :=
    exists_cardinal_stage_above_cofinality hκ hωκ hSing hθ hθκ
  have hRep : τ ≋ X ^ ν := by
    rw [← hStable ν hνκ hν hθν]
    exact (hAC.card_spec _).2
  have hNe : IsNonempty (X ^ ν) := by
    obtain ⟨x, hx⟩ := hX
    obtain ⟨f, hf, _⟩ := graph_exists_mem_function_of_definableFunction ν X
      (fun _ ↦ x) (by definability) (fun _ _ ↦ hx)
    exact ⟨f, hf⟩
  have hAbsorb : τ ^ cofinality κ ≤# τ :=
    (hRep.le.function_base (cofinality κ)).trans
      ((function_cardLE_of_domain_subset hNe hCν).trans
        ((iterated_power_cardLE_self hν hων X).trans hRep.ge))
  constructor
  · have hUpper := hAC.power_cardLE_powerBelow_cofinality (X := X) hκ hωκ
    rw [hBelow] at hUpper
    exact hUpper.trans hAbsorb
  · exact hRep.le.trans (function_cardLE_of_domain_subset hX (hκ.1.transitive _ hνκ))

theorem HasChoice.card_power_eq_of_eventually_constant (hAC : HasChoice V)
    {X κ θ τ : V} (hX : IsNonempty X)
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hSing : cofinality κ ∈ κ)
    (hθ : IsCardinal θ) (hθκ : θ ∈ κ)
    (hStable : ∀ μ ∈ κ, IsCardinal μ → θ ⊆ μ → card (X ^ μ) = τ) :
    card (X ^ κ) = τ := by
  have h := hAC.power_cardEQ_of_eventually_constant hX hκ hωκ hSing hθ hθκ hStable
  have hτ : IsCardinal τ := by
    rw [← hStable θ hθκ hθ (subset_refl θ)]
    exact (hAC.card_spec _).1
  exact eq_of_isCardinal_of_cardEQ (hAC.card_spec _).1 hτ ((hAC.card_spec _).2.trans h)

section ZFC
variable [V ⊧ₘ* 𝗔𝗖]

theorem card_two_power_eq_of_eventually_constant_below_singular {κ θ τ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hSing : cofinality κ ∈ κ)
    (hθ : IsCardinal θ) (hθκ : θ ∈ κ)
    (hStable : ∀ μ ∈ κ, IsCardinal μ → θ ⊆ μ → card ((2 : V) ^ μ) = τ) :
    card ((2 : V) ^ κ) = τ :=
  (models_AC_iff.mp inferInstance).card_power_eq_of_eventually_constant
    ⟨0, by simp⟩ hκ hωκ hSing hθ hθκ hStable

end ZFC
end LO.FirstOrder.SetTheory
