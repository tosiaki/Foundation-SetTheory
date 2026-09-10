module

public import Foundation.FirstOrder.SetTheory.RegularCardinalPower

@[expose] public section

namespace LO.FirstOrder.SetTheory

/-!
# Generalized continuum hypothesis

GCH is stated on infinite initial ordinals using equinumerosity with Hartogs,
not the possibly default-valued `card` of a power set. Its first-order sentence
does not silently add AC. Under AC it agrees with the formulation on every
infinite set. The three infinite-cardinal exponentiation cases are proved below.
-/

namespace Axiom

/-- Pure membership-language GCH. The quantified ordinal `θ` is characterized
as the least ordinal not injecting into `κ`. -/
def generalizedContinuumHypothesis : Sentence ℒₛₑₜ := f“∀ κ,
  ((!IsOrdinal.dfn κ ∧ ∀ α ∈ κ, ¬ !CardEQ.dfn α κ) ∧ !isω ⊆ κ) →
  ∃ θ, (!IsOrdinal.dfn θ ∧ ¬ !CardLE.dfn θ κ ∧
    ∀ ξ, !IsOrdinal.dfn ξ ∧ ¬ !CardLE.dfn ξ κ → θ ⊆ ξ) ∧
    !CardEQ.dfn (!power.dfn κ) θ”

end Axiom

def GeneralizedContinuumHypothesis : Theory ℒₛₑₜ := {Axiom.generalizedContinuumHypothesis}
notation "𝗚𝗖𝗛" => GeneralizedContinuumHypothesis
abbrev ZermeloFraenkelGCH : Theory ℒₛₑₜ := 𝗭𝗙 + 𝗚𝗖𝗛
abbrev ZermeloFraenkelChoiceGCH : Theory ℒₛₑₜ := 𝗭𝗙𝗖 + 𝗚𝗖𝗛
notation "𝗭𝗙𝗚𝗖𝗛" => ZermeloFraenkelGCH
notation "𝗭𝗙𝗖𝗚𝗖𝗛" => ZermeloFraenkelChoiceGCH

instance : 𝗭𝗙 ⪯ 𝗭𝗙𝗚𝗖𝗛 := inferInstance
instance : 𝗚𝗖𝗛 ⪯ 𝗭𝗙𝗚𝗖𝗛 := inferInstance
instance : 𝗭𝗙𝗖 ⪯ 𝗭𝗙𝗖𝗚𝗖𝗛 := inferInstance
instance : 𝗚𝗖𝗛 ⪯ 𝗭𝗙𝗖𝗚𝗖𝗛 := inferInstance

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

def HasGCH (V : Type*) [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] : Prop :=
  ∀ κ : V, IsCardinal κ → (ω : V) ⊆ κ → ℘ κ ≋ hartogs κ

def HasSetGCH (V : Type*) [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] : Prop :=
  ∀ X : V, ¬ IsFinite X → ℘ X ≋ hartogs X

@[simp] lemma models_generalizedContinuumHypothesis_iff :
    V ⊧ₘ Axiom.generalizedContinuumHypothesis ↔ HasGCH V := by
  simp [models_iff, Axiom.generalizedContinuumHypothesis, HasGCH, IsCardinal,
    ← hartogs_eq_iff, and_imp]

@[simp] lemma models_GCH_iff : V ⊧ₘ* 𝗚𝗖𝗛 ↔ HasGCH V := by
  simp [GeneralizedContinuumHypothesis]

lemma models_zfgch_iff : V ⊧ₘ* 𝗭𝗙𝗚𝗖𝗛 ↔ V ⊧ₘ* 𝗭𝗙 ∧ HasGCH V := by
  simp only [ZermeloFraenkelGCH, ModelsTheory.add_iff, models_GCH_iff]

lemma models_zfcgch_iff : V ⊧ₘ* 𝗭𝗙𝗖𝗚𝗖𝗛 ↔ V ⊧ₘ* 𝗭𝗙𝗖 ∧ HasGCH V := by
  simp only [ZermeloFraenkelChoiceGCH, ModelsTheory.add_iff, models_GCH_iff]

lemma CardEQ.hartogs_eq {X Y : V} (h : X ≋ Y) : hartogs X = hartogs Y := by
  apply subset_antisymm
  · exact hartogs_least X _ (hartogs_isOrdinal Y) (fun hYX ↦ hartogs_not_cardLE Y (hYX.trans h.le))
  · exact hartogs_least Y _ (hartogs_isOrdinal X) (fun hXY ↦ hartogs_not_cardLE X (hXY.trans h.ge))

/-- Under AC the initial-ordinal and all-infinite-set statements agree. -/
theorem HasChoice.gch_iff_setGCH (hAC : HasChoice V) : HasGCH V ↔ HasSetGCH V := by
  constructor
  · intro hG X hInf
    have hX := hAC.card_spec X
    have hPow : ℘ X ≋ ℘ (card X) := ⟨hX.2.ge.power, hX.2.le.power⟩
    have h := hPow.trans (hG _ hX.1 (hAC.omega_subset_card_of_infinite hInf))
    rwa [hX.2.hartogs_eq] at h
  · intro hG κ _hκ hInf
    exact hG κ (fun hFin ↦ hFin.not_cardLE_of_omega_subset hInf (CardLE.refl κ))

lemma HasGCH.two_power (hG : HasGCH V) {κ : V} (hκ : IsCardinal κ) (hInf : (ω : V) ⊆ κ) :
    (2 : V) ^ κ ≋ hartogs κ := (two_pow_cardEQ_power κ).trans (hG κ hκ hInf)

/-- The proposed statement on all infinite sets already implies AC:
every such set embeds into its well-orderable power set. -/
theorem HasSetGCH.hasChoice (hG : HasSetGCH V) : HasChoice V := by
  apply HasWellOrdering.hasChoice
  intro X
  by_cases hFin : IsFinite X
  · rcases hFin with ⟨n, hn, hXn⟩
    exact isWellOrderable_of_cardLE_ordinal (IsOrdinal.nat hn) hXn.le
  · exact isWellOrderable_of_cardLE_ordinal (hartogs_isOrdinal X)
      ((cardLT_power X).1.trans (hG X hFin).le)

theorem hasSetGCH_iff_choice_and_gch : HasSetGCH V ↔ HasChoice V ∧ HasGCH V := by
  constructor
  · intro h
    exact ⟨h.hasChoice, h.hasChoice.gch_iff_setGCH.mpr h⟩
  · rintro ⟨hAC, hG⟩
    exact hAC.gch_iff_setGCH.mp hG

/-- Case 1: the exponent is at least the base. This reduction itself needs
no AC beyond the equinumerosities asserted by GCH. -/
theorem HasGCH.power_of_base_le (hG : HasGCH V) {κ μ : V}
    (hκ : IsCardinal κ) (hμ : IsCardinal μ) (hωκ : (ω : V) ⊆ κ) (hκμ : κ ⊆ μ) :
    κ ^ μ ≋ hartogs μ := by
  have h2κ : (2 : V) ⊆ κ := subset_trans
    ((inferInstance : IsOrdinal (ω : V)).transitive _ two_mem_ω) hωκ
  exact (cardinal_function_cardEQ_two_pow_of_le hκ hμ h2κ hκμ (Or.inl hωκ)).trans
    (hG.two_power hμ (subset_trans hωκ hκμ))

omit [V ⊧ₘ* 𝗭𝗙] in
/-- A positive infinite exponent admits all constant functions. -/
lemma infinite_base_cardLE_power {κ μ : V} (hωκ : (ω : V) ⊆ κ) (hωμ : (ω : V) ⊆ μ) :
    κ ≤# κ ^ μ := (base_cardLE_function_one κ).trans
  (function_cardLE_of_domain_subset ⟨0, hωκ _ zero_mem_ω⟩
    (subset_trans ((inferInstance : IsOrdinal (ω : V)).transitive _ one_mem_ω) hωμ))

/-- Case 2: the exponent is below the base but at least its cofinality. -/
theorem HasGCH.power_of_cofinality_le (hG : HasGCH V) (hAC : HasChoice V) {κ μ : V}
    (hκ : IsCardinal κ) (_hμ : IsCardinal μ) (hωκ : (ω : V) ⊆ κ)
    (hμκ : μ ∈ κ) (hCof : cofinality κ ⊆ μ) : κ ^ μ ≋ hartogs κ := by
  have hUpper := (function_cardLE_two_pow_base hκ hωκ (hκ.1.transitive _ hμκ)).trans
    (hG.two_power hκ hωκ).le
  have hNo : ¬ κ ^ μ ≤# κ := by
    intro h
    exact not_cardLE_power_cofinality_of_isCardinal_of_ω_subset hκ hωκ
      ((function_cardLE_of_domain_subset ⟨0, hωκ _ zero_mem_ω⟩ hCof).trans h)
  have hC := hAC.card_spec (κ ^ μ)
  have hSucc := hartogs_least κ (card (κ ^ μ)) hC.1.1 (fun h ↦ hNo (hC.2.ge.trans h))
  exact ⟨hUpper, (cardLE_of_subset hSucc).trans hC.2.le⟩

/-- Under GCH every smaller ordinal base, raised to a fixed infinite
cardinal exponent below `κ`, gives a function space of size at most `κ`. -/
lemma HasGCH.smaller_base_power_cardLE (hG : HasGCH V) (hAC : HasChoice V) {α κ μ : V}
    (hκ : IsCardinal κ) (hμ : IsCardinal μ) (hωμ : (ω : V) ⊆ μ)
    (hακ : α ∈ κ) (hμκ : μ ∈ κ) : α ^ μ ≤# κ := by
  have hα := hAC.card_spec α
  have hcακ : card α ∈ κ := card_mem_of_mem_of_isCardinal hκ (hκ.1.of_mem hακ) hακ
  have hBound : ∀ ν : V, IsCardinal ν → (ω : V) ⊆ ν → ν ∈ κ →
      card α ⊆ ν → μ ⊆ ν → α ^ μ ≤# κ := by
    intro ν hν hων hνκ hcαν hμν
    exact (hα.2.ge.function_base μ).trans
      ((function_cardLE_two_pow_of_subsets hν hων hcαν hμν).trans
        ((hG.two_power hν hων).le.trans (cardLE_of_subset
          ((hartogs_least_cardinal_above_of_isCardinal hν).2.2 κ hκ hνκ))))
  letI : IsOrdinal (card α) := hα.1.1
  letI : IsOrdinal μ := hμ.1
  rcases IsOrdinal.subset_or_supset (α := card α) (β := μ) with hαμ | hμα
  · exact hBound μ hμ hωμ hμκ hαμ (subset_refl μ)
  · exact hBound (card α) hα.1 (subset_trans hωμ hμα) hcακ (subset_refl _) hμα

/-- Case 3: bounded ranges express the power as a union of at most `κ`
smaller-base function spaces, each of size at most `κ`. -/
theorem HasGCH.power_of_lt_cofinality (hG : HasGCH V) (hAC : HasChoice V) {κ μ : V}
    (hκ : IsCardinal κ) (hμ : IsCardinal μ) (hωκ : (ω : V) ⊆ κ) (hωμ : (ω : V) ⊆ μ)
    (hμCof : μ ∈ cofinality κ) : κ ^ μ ≋ κ := by
  have hμκ := cofinality_subset_of_isLimitOrdinal
    (isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ) μ hμCof
  rcases replacement_graph_exists_on_of_definableFunction κ (fun α ↦ α ^ μ)
    (by definability) with ⟨F, hF, hDom, hGraph⟩
  have hFun := family_mem_function hF hDom
  have hRange : ∀ P, P ∈ range F ↔ ∃ α ∈ κ, P = α ^ μ := by
    intro P
    constructor
    · intro hP
      rcases mem_range_iff.mp hP with ⟨α, hαP⟩
      have hα : α ∈ κ := by simpa [hDom] using mem_domain_of_kpair_mem hαP
      exact ⟨α, hα, (hGraph α hα P).mp hαP⟩
    · rintro ⟨α, hα, rfl⟩
      exact mem_range_of_kpair_mem ((hGraph α hα _).mpr rfl)
  have hSub : κ ^ μ ⊆ ⋃ˢ range F := by
    intro f hf
    rcases function_mem_smaller_base_of_lt_cofinality hκ hωκ hμCof hf with ⟨α, hα, hfα⟩
    exact mem_sUnion_iff.mpr ⟨α ^ μ, (hRange _).mpr ⟨α, hα, rfl⟩, hfα⟩
  refine ⟨(cardLE_of_subset hSub).trans (hAC.sUnion_cardLE_of_bound hκ hωκ
    (hAC.range_cardLE hFun) ?_), infinite_base_cardLE_power hωκ hωμ⟩
  intro P hP
  rcases (hRange P).mp hP with ⟨α, hα, rfl⟩
  exact hG.smaller_base_power_cardLE hAC hκ hμ hωμ hα hμκ

omit [V ⊧ₘ* 𝗭𝗙] in
lemma card_eq_of_cardinal_equinumerous {X κ : V} (hκ : IsCardinal κ) (h : X ≋ κ) :
    card X = κ := ((card_eq_iff X κ).mpr (Or.inl ⟨hκ, h.symm⟩)).symm

section Models
variable [V ⊧ₘ* 𝗚𝗖𝗛]

/-- The first case is already available in ZF + GCH. -/
theorem gch_card_power_of_base_le {κ μ : V}
    (hκ : IsCardinal κ) (hμ : IsCardinal μ) (hωκ : (ω : V) ⊆ κ) (hκμ : κ ⊆ μ) :
    card (κ ^ μ) = hartogs μ :=
  card_eq_of_cardinal_equinumerous (hartogs_isCardinal μ)
    ((models_GCH_iff.mp inferInstance).power_of_base_le hκ hμ hωκ hκμ)

variable [V ⊧ₘ* 𝗔𝗖]

theorem gch_card_power_of_cofinality_le {κ μ : V}
    (hκ : IsCardinal κ) (hμ : IsCardinal μ) (hωκ : (ω : V) ⊆ κ)
    (hμκ : μ ∈ κ) (hCof : cofinality κ ⊆ μ) : card (κ ^ μ) = hartogs κ :=
  card_eq_of_cardinal_equinumerous (hartogs_isCardinal κ)
    ((models_GCH_iff.mp inferInstance).power_of_cofinality_le
      (models_AC_iff.mp inferInstance) hκ hμ hωκ hμκ hCof)

theorem gch_card_power_of_lt_cofinality {κ μ : V}
    (hκ : IsCardinal κ) (hμ : IsCardinal μ) (hωκ : (ω : V) ⊆ κ) (hωμ : (ω : V) ⊆ μ)
    (hμCof : μ ∈ cofinality κ) : card (κ ^ μ) = κ :=
  card_eq_of_cardinal_equinumerous hκ
    ((models_GCH_iff.mp inferInstance).power_of_lt_cofinality
      (models_AC_iff.mp inferInstance) hκ hμ hωκ hωμ hμCof)

end Models
end LO.FirstOrder.SetTheory
