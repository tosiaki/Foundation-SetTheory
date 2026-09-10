module

public import Foundation.FirstOrder.SetTheory.GCH
public import Foundation.FirstOrder.SetTheory.CardinalPowerTrichotomy

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- An infinite cardinal strictly above every binary power with smaller
cardinal exponent. This uses cardinal comparison, not a totalized `card`. -/
def IsStrongLimitCardinal (κ : V) : Prop :=
  IsCardinal κ ∧ (ω : V) ⊆ κ ∧
    ∀ μ ∈ κ, IsCardinal μ → (2 : V) ^ μ <# κ

instance IsStrongLimitCardinal.definable : ℒₛₑₜ-predicate[V] IsStrongLimitCardinal := by
  unfold IsStrongLimitCardinal
  definability

/-- Strong inaccessibility excludes the countable regular strong limit. -/
def IsInaccessible (κ : V) : Prop :=
  IsStrongLimitCardinal κ ∧ IsRegular κ ∧ κ ≠ ω

instance IsInaccessible.definable : ℒₛₑₜ-predicate[V] IsInaccessible := by
  unfold IsInaccessible
  definability

lemma IsFinite.cardLT_of_omega_subset {X κ : V} (hX : IsFinite X)
    (hωκ : (ω : V) ⊆ κ) : X <# κ := by
  obtain ⟨n, hn, he⟩ := hX
  exact ⟨he.le.trans (cardLE_of_subset (subset_trans (isCardinal_ω.1.transitive _ hn) hωκ)),
    (show IsFinite X from ⟨n, hn, he⟩).not_cardLE_of_omega_subset hωκ⟩

theorem isStrongLimitCardinal_omega : IsStrongLimitCardinal (ω : V) := by
  refine ⟨isCardinal_ω, subset_refl _, ?_⟩
  intro μ hμ _
  exact ((IsFinite.of_mem_ω two_mem_ω).function_nat hμ).cardLT_of_omega_subset (subset_refl _)

/-- In ZF a strong limit is not the successor of any cardinal. -/
theorem IsStrongLimitCardinal.ne_hartogs_of_isCardinal {κ ν : V}
    (hκ : IsStrongLimitCardinal κ) (hν : IsCardinal ν) : κ ≠ hartogs ν := by
  intro he
  have hνκ : ν ∈ κ := he ▸ (hartogs_least_cardinal_above_of_isCardinal hν).2.1
  have hs := hκ.2.2 ν hνκ hν
  have hr := card_spec (exists_isCardinal_cardEQ_of_cardLE hs.1 ⟨κ, hκ.1, CardEQ.refl κ⟩)
  have hm : card ((2 : V) ^ ν) ∈ κ :=
    (cardLT_iff_mem_of_isCardinal hr.1 hκ.1).mp
      ⟨hr.2.le.trans hs.1, fun h ↦ hs.2 (h.trans hr.2.le)⟩
  rw [he] at hm
  exact (cardLT_power ν).2
    ((two_pow_cardEQ_power ν).ge.trans (hr.2.ge.trans (cardLE_of_mem_hartogs hm)))

/-- The existing limit predicate excludes Hartogs numbers of arbitrary sets;
AC identifies these with successors of cardinals. -/
theorem HasChoice.strongLimit_isLimitCardinal (hAC : HasChoice V) {κ : V}
    (hκ : IsStrongLimitCardinal κ) : IsLimitCardinal κ := by
  refine ⟨hκ.1, hκ.2.1, ?_⟩
  rintro ⟨X, he⟩
  exact hκ.ne_hartogs_of_isCardinal (hAC.card_spec X).1
    (he.trans (hAC.card_spec X).2.hartogs_eq.symm)

omit [V ⊧ₘ* 𝗭𝗙] in
private lemma ordinal_finite_or_omega_subset {α : V} (hα : IsOrdinal α) :
    α ∈ (ω : V) ∨ (ω : V) ⊆ α := by
  letI := hα
  rcases IsOrdinal.mem_trichotomy (α := α) (β := (ω : V)) with hf | he | hi
  · exact Or.inl hf
  · exact Or.inr (by rw [he])
  · exact Or.inr (hα.transitive _ hi)

theorem HasGCH.limit_isStrongLimitCardinal (hG : HasGCH V) {κ : V}
    (hκ : IsLimitCardinal κ) : IsStrongLimitCardinal κ := by
  refine ⟨hκ.1, hκ.2.1, ?_⟩
  intro μ hμκ hμ
  rcases ordinal_finite_or_omega_subset hμ.1 with hf | hi
  · exact ((IsFinite.of_mem_ω two_mem_ω).function_nat hf).cardLT_of_omega_subset hκ.2.1
  · have he := hG.two_power hμ hi
    have hs := (cardLT_iff_mem_of_isCardinal (hartogs_isCardinal μ) hκ.1).mpr
      (hκ.hartogs_mem hμκ)
    exact ⟨he.le.trans hs.1, fun h ↦ hs.2 (h.trans he.le)⟩

/-- Closure under powers of smaller cardinals, including finite and zero
bases and exponents. No choice is needed. -/
theorem IsStrongLimitCardinal.power_cardLT {κ α β : V}
    (hκ : IsStrongLimitCardinal κ) (hα : IsCardinal α) (hακ : α ∈ κ)
    (hβ : IsCardinal β) (hβκ : β ∈ κ) : α ^ β <# κ := by
  have hInfinite (hi : (ω : V) ⊆ α ∨ (ω : V) ⊆ β) : α ^ β <# κ := by
    letI := hα.1
    letI := hβ.1
    rcases IsOrdinal.subset_or_supset α β with hab | hba
    · have hb : (ω : V) ⊆ β := hi.elim (fun h ↦ subset_trans h hab) id
      have hu := function_cardLE_two_pow_of_subsets hβ hb hab (subset_refl β)
      have hs := hκ.2.2 β hβκ hβ
      exact ⟨hu.trans hs.1, fun h ↦ hs.2 (h.trans hu)⟩
    · have ha : (ω : V) ⊆ α := hi.elim id (fun h ↦ subset_trans h hba)
      have hu := function_cardLE_two_pow_base hα ha hba
      have hs := hκ.2.2 α hακ hα
      exact ⟨hu.trans hs.1, fun h ↦ hs.2 (h.trans hu)⟩
  rcases ordinal_finite_or_omega_subset hα.1 with hfα | hiα
  · rcases ordinal_finite_or_omega_subset hβ.1 with hfβ | hiβ
    · exact ((IsFinite.of_mem_ω hfα).function_nat hfβ).cardLT_of_omega_subset hκ.2.1
    · exact hInfinite (Or.inr hiβ)
  · exact hInfinite (Or.inl hiα)

theorem HasChoice.strongLimit_powerBelow_eq (hAC : HasChoice V) {κ : V}
    (hκ : IsStrongLimitCardinal κ) : cardinalPowerBelow (2 : V) κ = κ := by
  apply subset_antisymm
  · apply cardinalPowerBelow_subset
    intro μ hμκ hμ
    exact (cardLE_iff_subset_of_isCardinal (hAC.card_spec _).1 hκ.1).mp
      ((hAC.card_spec _).2.le.trans (hκ.2.2 μ hμκ hμ).1)
  · intro x hx
    have hν := hartogs_isCardinal x
    have hνκ := (hAC.strongLimit_isLimitCardinal hκ).hartogs_mem hx
    have hs : hartogs x ≤# cardinalPowerBelow (2 : V) κ :=
      (cardLT_power (hartogs x)).1.trans ((two_pow_cardEQ_power (hartogs x)).ge.trans
        ((hAC.card_spec _).2.ge.trans (cardLE_of_subset (power_subset_cardinalPowerBelow hν hνκ))))
    exact (cardLE_iff_subset_of_isCardinal hν (hAC.cardinalPowerBelow_isCardinal _ _)).mp hs
      x (ordinal_mem_hartogs (hκ.1.1.of_mem hx))

theorem HasChoice.strongLimit_two_power_cardEQ (hAC : HasChoice V) {κ : V}
    (hκ : IsStrongLimitCardinal κ) : (2 : V) ^ κ ≋ κ ^ cofinality κ := by
  have h := hAC.power_cardEQ_powerBelow_cofinality (X := (2 : V)) ⟨0, by simp⟩ hκ.1 hκ.2.1
  rwa [hAC.strongLimit_powerBelow_eq hκ] at h

theorem HasChoice.strongLimit_card_two_power_eq_gimel (hAC : HasChoice V) {κ : V}
    (hκ : IsStrongLimitCardinal κ) : card ((2 : V) ^ κ) = gimel κ := by
  have h := hAC.strongLimit_two_power_cardEQ hκ
  exact subset_antisymm (hAC.card_mono h.le) (hAC.card_mono h.ge)

theorem IsInaccessible.isWeaklyInaccessible {κ : V} (hκ : IsInaccessible κ)
    (hAC : HasChoice V) : IsWeaklyInaccessible κ :=
  ⟨hAC.strongLimit_isLimitCardinal hκ.1, hκ.2.1, hκ.2.2⟩

theorem HasGCH.weaklyInaccessible_isInaccessible (hG : HasGCH V) {κ : V}
    (hκ : IsWeaklyInaccessible κ) : IsInaccessible κ :=
  ⟨hG.limit_isStrongLimitCardinal hκ.1, hκ.2.1, hκ.2.2⟩

theorem HasGCH.strongLimit_iff_limit (hG : HasGCH V) (hAC : HasChoice V) {κ : V} :
    IsStrongLimitCardinal κ ↔ IsLimitCardinal κ :=
  ⟨hAC.strongLimit_isLimitCardinal, hG.limit_isStrongLimitCardinal⟩

theorem HasGCH.inaccessible_iff_weaklyInaccessible (hG : HasGCH V)
    (hAC : HasChoice V) {κ : V} : IsInaccessible κ ↔ IsWeaklyInaccessible κ :=
  ⟨fun h ↦ h.isWeaklyInaccessible hAC, hG.weaklyInaccessible_isInaccessible⟩

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem not_isInaccessible_omega : ¬ IsInaccessible (ω : V) := fun h ↦ h.2.2 rfl

@[simp] theorem not_isWeaklyInaccessible_omega : ¬ IsWeaklyInaccessible (ω : V) :=
  fun h ↦ h.2.2 rfl

section ZFC
variable [V ⊧ₘ* 𝗔𝗖]

theorem IsStrongLimitCardinal.isLimitCardinal {κ : V} (hκ : IsStrongLimitCardinal κ) :
    IsLimitCardinal κ :=
  (models_AC_iff.mp inferInstance).strongLimit_isLimitCardinal hκ

theorem IsStrongLimitCardinal.powerBelow_eq {κ : V} (hκ : IsStrongLimitCardinal κ) :
    cardinalPowerBelow (2 : V) κ = κ :=
  (models_AC_iff.mp inferInstance).strongLimit_powerBelow_eq hκ

theorem IsStrongLimitCardinal.two_power_cardEQ {κ : V} (hκ : IsStrongLimitCardinal κ) :
    (2 : V) ^ κ ≋ κ ^ cofinality κ :=
  (models_AC_iff.mp inferInstance).strongLimit_two_power_cardEQ hκ

theorem IsStrongLimitCardinal.card_two_power_eq_gimel {κ : V} (hκ : IsStrongLimitCardinal κ) :
    card ((2 : V) ^ κ) = gimel κ :=
  (models_AC_iff.mp inferInstance).strongLimit_card_two_power_eq_gimel hκ

theorem inaccessible_implies_weaklyInaccessible {κ : V} (hκ : IsInaccessible κ) :
    IsWeaklyInaccessible κ := hκ.isWeaklyInaccessible (models_AC_iff.mp inferInstance)

variable [V ⊧ₘ* 𝗚𝗖𝗛]

theorem strongLimit_iff_limit {κ : V} : IsStrongLimitCardinal κ ↔ IsLimitCardinal κ :=
  (models_GCH_iff.mp inferInstance).strongLimit_iff_limit (models_AC_iff.mp inferInstance)

theorem inaccessible_iff_weaklyInaccessible {κ : V} :
    IsInaccessible κ ↔ IsWeaklyInaccessible κ :=
  (models_GCH_iff.mp inferInstance).inaccessible_iff_weaklyInaccessible
    (models_AC_iff.mp inferInstance)

end ZFC

end LO.FirstOrder.SetTheory
