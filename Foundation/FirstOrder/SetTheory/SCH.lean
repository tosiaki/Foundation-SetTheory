module

public import Foundation.FirstOrder.SetTheory.StrongLimit

@[expose] public section

namespace LO.FirstOrder.SetTheory

open scoped Classical

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

def IsCofinalFunction.dfn : Semisentence ℒₛₑₜ 3 := f“f α X.
  (f ∈ !function.dfn X α ∧
    ∀ β ∈ α, ∀ γ ∈ α, β ∈ γ → !value.dfn f β ∈ !value.dfn f γ) ∧
  (!range.dfn f ⊆ X ∧ !sUnion.dfn (!range.dfn f) = X)”

instance IsCofinalFunction.defined : ℒₛₑₜ-relation₃[V] IsCofinalFunction via IsCofinalFunction.dfn :=
  ⟨fun v ↦ by simp [dfn, IsCofinalFunction, IsStrictIncreasingFunction, IsCofinal]⟩

/-- A uniform formula, including the default value when there is no cofinal map. -/
def cofinality.dfn : Semisentence ℒₛₑₜ 2 := f“α X.
  (!IsOrdinal.dfn α ∧ (∃ f, !IsCofinalFunction.dfn f α X) ∧
    ∀ ξ, !IsOrdinal.dfn ξ → (∃ g, !IsCofinalFunction.dfn g ξ X) → α ⊆ ξ) ∨
  (¬ (∃ ξ, !IsOrdinal.dfn ξ ∧ ∃ f, !IsCofinalFunction.dfn f ξ X) ∧ !isEmpty α)”

instance cofinality.defined : ℒₛₑₜ-function₁[V] cofinality via cofinality.dfn :=
  ⟨fun v ↦ by
    simp [dfn, cofinality_eq_iff, HasCofinalFunction]
    simp only [imp_iff_not_or]⟩

namespace Axiom

/-- SCH on infinite initial ordinals, with no implicit axiom of choice. -/
def singularCardinalHypothesis : Sentence ℒₛₑₜ := f“∀ κ,
  ((!IsOrdinal.dfn κ ∧ ∀ α ∈ κ, ¬ !CardEQ.dfn α κ) ∧ !isω ⊆ κ) →
  !CardLT.dfn (!power.dfn (!cofinality.dfn κ)) κ →
  ∃ θ, (!IsOrdinal.dfn θ ∧ ¬ !CardLE.dfn θ κ ∧
    ∀ ξ, !IsOrdinal.dfn ξ ∧ ¬ !CardLE.dfn ξ κ → θ ⊆ ξ) ∧
    !CardEQ.dfn (!function.dfn κ (!cofinality.dfn κ)) θ”

end Axiom

def SingularCardinalHypothesis : Theory ℒₛₑₜ := {Axiom.singularCardinalHypothesis}
notation "𝗦𝗖𝗛" => SingularCardinalHypothesis
abbrev ZermeloFraenkelSCH : Theory ℒₛₑₜ := 𝗭𝗙 + 𝗦𝗖𝗛
abbrev ZermeloFraenkelChoiceSCH : Theory ℒₛₑₜ := 𝗭𝗙𝗖 + 𝗦𝗖𝗛
notation "𝗭𝗙𝗦𝗖𝗛" => ZermeloFraenkelSCH
notation "𝗭𝗙𝗖𝗦𝗖𝗛" => ZermeloFraenkelChoiceSCH

instance : 𝗭𝗙 ⪯ 𝗭𝗙𝗦𝗖𝗛 := inferInstance
instance : 𝗦𝗖𝗛 ⪯ 𝗭𝗙𝗦𝗖𝗛 := inferInstance
instance : 𝗭𝗙𝗖 ⪯ 𝗭𝗙𝗖𝗦𝗖𝗛 := inferInstance
instance : 𝗦𝗖𝗛 ⪯ 𝗭𝗙𝗖𝗦𝗖𝗛 := inferInstance

/-- Equinumerosity avoids assigning cardinal representatives without AC. -/
def HasSCH (V : Type*) [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] : Prop :=
  ∀ κ : V, IsCardinal κ → (ω : V) ⊆ κ →
    ℘ (cofinality κ) <# κ → κ ^ cofinality κ ≋ hartogs κ

@[simp] lemma models_singularCardinalHypothesis_iff :
    V ⊧ₘ Axiom.singularCardinalHypothesis ↔ HasSCH V := by
  simp [models_iff, Axiom.singularCardinalHypothesis, HasSCH, IsCardinal,
    ← hartogs_eq_iff, and_imp]

@[simp] lemma models_SCH_iff : V ⊧ₘ* 𝗦𝗖𝗛 ↔ HasSCH V := by
  simp [SingularCardinalHypothesis]

lemma models_zfsch_iff : V ⊧ₘ* 𝗭𝗙𝗦𝗖𝗛 ↔ V ⊧ₘ* 𝗭𝗙 ∧ HasSCH V := by
  simp only [ZermeloFraenkelSCH, ModelsTheory.add_iff, models_SCH_iff]

lemma models_zfcsch_iff : V ⊧ₘ* 𝗭𝗙𝗖𝗦𝗖𝗛 ↔ V ⊧ₘ* 𝗭𝗙𝗖 ∧ HasSCH V := by
  simp only [ZermeloFraenkelChoiceSCH, ModelsTheory.add_iff, models_SCH_iff]

omit [V ⊧ₘ* 𝗭𝗙] in
lemma binary_power_cardLT_iff_power {μ κ : V} : (2 : V) ^ μ <# κ ↔ ℘ μ <# κ := by
  have he := two_pow_cardEQ_power μ
  exact ⟨fun h ↦ ⟨he.ge.trans h.1, fun hr ↦ h.2 (hr.trans he.ge)⟩,
    fun h ↦ ⟨he.le.trans h.1, fun hr ↦ h.2 (hr.trans he.le)⟩⟩

lemma exponent_mem_of_binary_power_cardLT {μ κ : V} (hμ : IsCardinal μ)
    (hκ : IsCardinal κ) (h : (2 : V) ^ μ <# κ) : μ ∈ κ := by
  have hi := (cardLT_power μ).1.trans (two_pow_cardEQ_power μ).ge
  exact (cardLT_iff_mem_of_isCardinal hμ hκ).mp
    ⟨hi.trans h.1, fun hr ↦ h.2 (hr.trans hi)⟩

theorem HasSCH.power_cofinality (hS : HasSCH V) {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (h : (2 : V) ^ cofinality κ <# κ) :
    κ ^ cofinality κ ≋ hartogs κ := hS κ hκ hωκ (binary_power_cardLT_iff_power.mp h)

theorem hasSCH_iff_binary_power : HasSCH V ↔
    ∀ κ : V, IsCardinal κ → (ω : V) ⊆ κ →
      (2 : V) ^ cofinality κ <# κ → κ ^ cofinality κ ≋ hartogs κ :=
  ⟨fun h _ hκ hωκ hs ↦ h.power_cofinality hκ hωκ hs,
    fun h κ hκ hωκ hs ↦ h κ hκ hωκ (binary_power_cardLT_iff_power.mpr hs)⟩

theorem HasSCH.gimel_eq (hS : HasSCH V) {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (h : (2 : V) ^ cofinality κ <# κ) :
    gimel κ = hartogs κ :=
  card_eq_of_cardinal_equinumerous (hartogs_isCardinal κ) (hS.power_cofinality hκ hωκ h)

theorem HasGCH.hasSCH (hG : HasGCH V) (hAC : HasChoice V) : HasSCH V := by
  intro κ hκ hωκ hs
  have hC := cofinality_isCardinal_of_isLimitOrdinal
    (isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ)
  exact hG.power_of_cofinality_le hAC hκ hC hωκ
    (exponent_mem_of_binary_power_cardLT hC hκ (binary_power_cardLT_iff_power.mpr hs))
    (subset_refl _)

/-- The singular non-plateau case is where SCH is used. -/
theorem HasSCH.card_two_power_eq_hartogs_powerBelow_of_no_plateau
    (hS : HasSCH V) (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hSing : cofinality κ ∈ κ)
    (hNo : ¬ HasPowerPlateauBelow (2 : V) κ) :
    card ((2 : V) ^ κ) = hartogs (cardinalPowerBelow (2 : V) κ) := by
  have hC := cofinality_isCardinal_of_isLimitOrdinal
    (isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ)
  have hωC := omega_subset_of_isLimitOrdinal (cofinality_isLimitOrdinal_of_isLimitOrdinal
    (isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ))
  have hBelow := hAC.cardinalPowerBelow_isCardinal (2 : V) κ
  have hm := hAC.power_mem_powerBelow_of_no_plateau (X := (2 : V)) ⟨0, by simp⟩ hC hSing hNo
  have hRep := hAC.card_spec ((2 : V) ^ cofinality κ)
  have hLt := (cardLT_iff_mem_of_isCardinal hRep.1 hBelow).mpr hm
  have hs : (2 : V) ^ cofinality κ <# cardinalPowerBelow (2 : V) κ :=
    ⟨hRep.2.ge.trans hLt.1, fun h ↦ hLt.2 (h.trans hRep.2.ge)⟩
  have hωBelow : (ω : V) ⊆ cardinalPowerBelow (2 : V) κ :=
    subset_trans hωC ((cardLE_iff_subset_of_isCardinal hC hBelow).mp
      ((cardLT_power _).1.trans ((two_pow_cardEQ_power _).ge.trans hs.1)))
  have hCeq := hAC.cofinality_powerBelow_of_no_plateau (X := (2 : V)) ⟨0, by simp⟩ hκ hωκ hNo
  rw [hAC.card_power_eq_gimel_powerBelow_of_no_plateau ⟨0, by simp⟩ hκ hωκ hNo]
  apply hS.gimel_eq hBelow hωBelow
  rwa [hCeq]

/-- The plateau branch is the earlier ZFC theorem and needs no SCH. -/
theorem HasSCH.card_two_power_singular_cases (hS : HasSCH V) (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hSing : cofinality κ ∈ κ) :
    (HasPowerPlateauBelow (2 : V) κ ∧ card ((2 : V) ^ κ) = cardinalPowerBelow (2 : V) κ) ∨
    (¬ HasPowerPlateauBelow (2 : V) κ ∧
      card ((2 : V) ^ κ) = hartogs (cardinalPowerBelow (2 : V) κ)) := by
  by_cases hp : HasPowerPlateauBelow (2 : V) κ
  · exact Or.inl ⟨hp, hAC.card_two_power_eq_powerBelow_of_singular_plateau hκ hωκ hSing hp⟩
  · exact Or.inr ⟨hp, hS.card_two_power_eq_hartogs_powerBelow_of_no_plateau hAC hκ hωκ hSing hp⟩

/-- Outside the binary and unchanged-base cases, SCH forces the least-base
gimel witness to be the original base. This reuses the earlier reduction. -/
theorem HasSCH.power_eq_hartogs_of_ne_base (hS : HasSCH V) (hAC : HasChoice V)
    {κ μ : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hμ : IsCardinal μ) (hωμ : (ω : V) ⊆ μ)
    (hBound : (2 : V) ^ μ <# κ) (hNotBase : card (κ ^ μ) ≠ κ) :
    cofinality κ ⊆ μ ∧ card (κ ^ μ) = hartogs κ := by
  have hBase := infinite_base_cardLE_power hωκ hωμ
  have hRep := hAC.card_spec (κ ^ μ)
  have hNotBinary : card (κ ^ μ) ≠ card ((2 : V) ^ μ) := by
    intro he
    have h := hBase.trans hRep.2.ge
    rw [he] at h
    exact hBound.2 (h.trans (hAC.card_spec _).2.le)
  obtain ⟨ρ, hρ, hμρ, hρκ, hCμ, he⟩ :=
    hAC.exists_gimel_power_base hκ hωκ hμ hωμ hNotBinary hNotBase
  have hPower : κ ^ μ ≋ gimel ρ := by
    have h := hRep.2.symm
    rwa [he] at h
  have hωρ := hρ.2.1
  have hLim := isLimitOrdinal_of_isCardinal_of_ω_subset hρ.1 hωρ
  have hC := cofinality_isCardinal_of_isLimitOrdinal hLim
  have hωC := omega_subset_of_isLimitOrdinal (cofinality_isLimitOrdinal_of_isLimitOrdinal hLim)
  have hBinary := function_cardLE_of_domain_subset (X := (2 : V)) ⟨0, by simp⟩ hCμ
  have hNo : ¬ ρ ≤# (2 : V) ^ cofinality ρ := by
    intro hLarge
    have hTwo : (2 : V) ≤# ρ := cardLE_of_subset
      (subset_trans (isCardinal_ω.1.transitive _ two_mem_ω) hωρ)
    have hAbsorb := function_cardEQ_two_pow_of_cardLE hC hωC hTwo hLarge
    exact hBound.2 (hBase.trans (hPower.le.trans
      ((hAC.gimel_spec ρ).2.le.trans (hAbsorb.le.trans hBinary))))
  have hs : (2 : V) ^ cofinality ρ <# ρ := by
    refine ⟨?_, hNo⟩
    have hp := hAC.card_spec ((2 : V) ^ cofinality ρ)
    letI := hp.1.1
    letI := hρ.1.1
    rcases IsOrdinal.subset_or_supset (card ((2 : V) ^ cofinality ρ)) ρ with h | h
    · exact hp.2.ge.trans (cardLE_of_subset h)
    · exact (hNo ((cardLE_of_subset h).trans hp.2.le)).elim
  have hGim := hS.gimel_eq hρ.1 hωρ hs
  have hρκeq : ρ = κ := by
    letI := hρ.1.1
    letI := hκ.1
    rcases IsOrdinal.subset_iff.mp hρκ with hEq | hMem
    · exact hEq
    · have hHρκ := (hartogs_least_cardinal_above_of_isCardinal hρ.1).2.2 κ hκ hMem
      have hPowerH : κ ^ μ ≋ hartogs ρ := by rwa [hGim] at hPower
      exact (hNotBase (card_eq_of_cardinal_equinumerous hκ
        ⟨hPowerH.le.trans (cardLE_of_subset hHρκ), hBase⟩)).elim
  subst ρ
  exact ⟨hCμ, he.trans hGim⟩

/-- The binary-power branch does not require SCH (or choice). -/
theorem infinite_power_cardEQ_two_power_of_base_cardLE {κ μ : V}
    (hωκ : (ω : V) ⊆ κ) (hμ : IsCardinal μ) (hωμ : (ω : V) ⊆ μ)
    (hBound : κ ≤# (2 : V) ^ μ) : κ ^ μ ≋ (2 : V) ^ μ :=
  function_cardEQ_two_pow_of_cardLE hμ hωμ
    (cardLE_of_subset (subset_trans (isCardinal_ω.1.transitive _ two_mem_ω) hωκ)) hBound

theorem HasSCH.card_power_of_lt_cofinality (hS : HasSCH V) (hAC : HasChoice V)
    {κ μ : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hμ : IsCardinal μ) (hωμ : (ω : V) ⊆ μ)
    (hBound : (2 : V) ^ μ <# κ) (hCof : μ ∈ cofinality κ) : card (κ ^ μ) = κ := by
  by_contra hn
  have h := (hS.power_eq_hartogs_of_ne_base hAC hκ hωκ hμ hωμ hBound hn).1
  exact mem_irrefl μ (h μ hCof)

theorem HasSCH.card_power_of_cofinality_le (hS : HasSCH V) (hAC : HasChoice V)
    {κ μ : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hμ : IsCardinal μ) (hωμ : (ω : V) ⊆ μ)
    (hBound : (2 : V) ^ μ <# κ) (hCof : cofinality κ ⊆ μ) :
    card (κ ^ μ) = hartogs κ := by
  apply (hS.power_eq_hartogs_of_ne_base hAC hκ hωκ hμ hωμ hBound ?_).2
  intro he
  have h := (hAC.card_spec (κ ^ μ)).2.ge
  rw [he] at h
  exact not_cardLE_power_cofinality_of_isCardinal_of_ω_subset hκ hωκ
    ((function_cardLE_of_domain_subset ⟨0, hωκ _ zero_mem_ω⟩ hCof).trans h)

/-- Complete infinite-cardinal exponentiation under SCH. The binary branch
is unconditional; the other two branches distinguish the cofinality cut. -/
theorem HasSCH.card_power_cases (hS : HasSCH V) (hAC : HasChoice V)
    {κ μ : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hμ : IsCardinal μ) (hωμ : (ω : V) ⊆ μ) :
    card (κ ^ μ) = if κ ≤# (2 : V) ^ μ then card ((2 : V) ^ μ)
      else if μ ∈ cofinality κ then κ else hartogs κ := by
  classical
  by_cases hb : κ ≤# (2 : V) ^ μ
  · rw [if_pos hb]
    have he := infinite_power_cardEQ_two_power_of_base_cardLE hωκ hμ hωμ hb
    exact subset_antisymm (hAC.card_mono he.le) (hAC.card_mono he.ge)
  · rw [if_neg hb]
    have hBound : (2 : V) ^ μ <# κ := by
      refine ⟨?_, hb⟩
      have hp := hAC.card_spec ((2 : V) ^ μ)
      letI := hp.1.1
      letI := hκ.1
      rcases IsOrdinal.subset_or_supset (card ((2 : V) ^ μ)) κ with h | h
      · exact hp.2.ge.trans (cardLE_of_subset h)
      · exact (hb ((cardLE_of_subset h).trans hp.2.le)).elim
    by_cases hc : μ ∈ cofinality κ
    · rw [if_pos hc]
      exact hS.card_power_of_lt_cofinality hAC hκ hωκ hμ hωμ hBound hc
    · rw [if_neg hc]
      apply hS.card_power_of_cofinality_le hAC hκ hωκ hμ hωμ hBound
      letI := hμ.1
      letI := (cofinality_isCardinal_of_isLimitOrdinal
        (isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ)).1
      rcases IsOrdinal.mem_trichotomy (α := μ) (β := cofinality κ) with h | h | h
      · exact (hc h).elim
      · rw [h]
      · exact hμ.1.transitive _ h

section ZFC
variable [V ⊧ₘ* 𝗔𝗖]

theorem gch_implies_sch (hG : HasGCH V) : HasSCH V :=
  hG.hasSCH (models_AC_iff.mp inferInstance)

variable [V ⊧ₘ* 𝗦𝗖𝗛]

theorem sch_card_two_power_singular_cases {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hSing : cofinality κ ∈ κ) :
    (HasPowerPlateauBelow (2 : V) κ ∧ card ((2 : V) ^ κ) = cardinalPowerBelow (2 : V) κ) ∨
    (¬ HasPowerPlateauBelow (2 : V) κ ∧
      card ((2 : V) ^ κ) = hartogs (cardinalPowerBelow (2 : V) κ)) :=
  (models_SCH_iff.mp inferInstance).card_two_power_singular_cases
    (models_AC_iff.mp inferInstance) hκ hωκ hSing

theorem sch_card_power_of_lt_cofinality {κ μ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hμ : IsCardinal μ) (hωμ : (ω : V) ⊆ μ)
    (hBound : (2 : V) ^ μ <# κ) (hCof : μ ∈ cofinality κ) : card (κ ^ μ) = κ :=
  (models_SCH_iff.mp inferInstance).card_power_of_lt_cofinality
    (models_AC_iff.mp inferInstance) hκ hωκ hμ hωμ hBound hCof

theorem sch_card_power_of_cofinality_le {κ μ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hμ : IsCardinal μ) (hωμ : (ω : V) ⊆ μ)
    (hBound : (2 : V) ^ μ <# κ) (hCof : cofinality κ ⊆ μ) :
    card (κ ^ μ) = hartogs κ :=
  (models_SCH_iff.mp inferInstance).card_power_of_cofinality_le
    (models_AC_iff.mp inferInstance) hκ hωκ hμ hωμ hBound hCof

theorem sch_card_power_cases {κ μ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hμ : IsCardinal μ) (hωμ : (ω : V) ⊆ μ) :
    card (κ ^ μ) = if κ ≤# (2 : V) ^ μ then card ((2 : V) ^ μ)
      else if μ ∈ cofinality κ then κ else hartogs κ :=
  (models_SCH_iff.mp inferInstance).card_power_cases
    (models_AC_iff.mp inferInstance) hκ hωκ hμ hωμ

end ZFC
end LO.FirstOrder.SetTheory
