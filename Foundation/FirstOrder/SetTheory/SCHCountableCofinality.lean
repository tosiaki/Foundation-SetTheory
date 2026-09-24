module

public import Foundation.FirstOrder.SetTheory.SCH
public import Foundation.FirstOrder.SetTheory.LocalGimelTransfer
public import Foundation.FirstOrder.SetTheory.NormalCardinalSequence

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-!
The reduction of SCH to countable cofinality uses stationary local gimel
transfer and transfinite induction. All choice assumptions are explicit.
-/

/-- The countable-cofinality fragment of SCH, stated without implicit choice. -/
def HasCountableCofinalitySCH (V : Type*) [SetStructure V] [Nonempty V]
    [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] : Prop :=
  ∀ κ : V, IsCardinal κ → (ω : V) ∈ κ → cofinality κ = ω →
    (2 : V) ^ (ω : V) <# κ → κ ^ (ω : V) ≋ hartogs κ

theorem HasSCH.countableCofinality (hS : HasSCH V) : HasCountableCofinalitySCH V := by
  intro κ hκ hωκ hcf hb
  have hb' : (2 : V) ^ cofinality κ <# κ := hcf.symm ▸ hb
  simpa only [hcf] using hS.power_cofinality hκ (hκ.1.transitive _ hωκ) hb'

/-- SCH strictly below a limit cardinal bounds all smaller-base powers,
provided the binary power is below the limit cardinal. This is the local
induction step; it does not assume SCH at the target cardinal. -/
theorem smallBasePowers_of_SCH_below (hAC : HasChoice V) {κ μ : V}
    (hκ : IsLimitCardinal κ) (hμ : IsCardinal μ) (hωμ : (ω : V) ⊆ μ)
    (hb : (2 : V) ^ μ <# κ)
    (hBelow : ∀ ρ ∈ κ, IsCardinal ρ → (ω : V) ⊆ ρ →
      (2 : V) ^ cofinality ρ <# ρ → ρ ^ cofinality ρ ≋ hartogs ρ) :
    SmallBasePowers κ μ := by
  intro ν hνκ hν
  letI := hν.1
  letI := hμ.1
  by_cases hνμ : ν ⊆ μ
  · have hle := function_cardLE_two_pow_of_subsets hμ hωμ hνμ (subset_refl μ)
    exact ⟨hle.trans hb.1, fun h ↦ hb.2 (h.trans hle)⟩
  have hμν : μ ⊆ ν := (IsOrdinal.subset_or_supset ν μ).resolve_left hνμ
  have hων := subset_trans hωμ hμν
  rcases hAC.power_cardEQ_trichotomy hν hων hμ hωμ with he | he | ⟨ρ, hρ, hμρ, hρν, hCμ, he⟩
  · exact ⟨he.le.trans hb.1, fun h ↦ hb.2 (h.trans he.le)⟩
  · have hlt := (cardLT_iff_mem_of_isCardinal hν hκ.1).mpr hνκ
    exact ⟨he.le.trans hlt.1, fun h ↦ hlt.2 (h.trans he.le)⟩
  · have hρκ : ρ ∈ κ := by
      letI := hρ.1
      rcases IsOrdinal.subset_iff.mp hρν with hh | hh
      · exact hh.symm ▸ hνκ
      · exact hκ.1.1.transitive _ hνκ _ hh
    have hωρ := subset_trans hωμ (hρ.1.transitive _ hμρ)
    have hlim := isLimitOrdinal_of_isCardinal_of_ω_subset hρ hωρ
    have hC := cofinality_isCardinal_of_isLimitOrdinal hlim
    have hωC := omega_subset_of_isLimitOrdinal (cofinality_isLimitOrdinal_of_isLimitOrdinal hlim)
    have hBinary := function_cardLE_of_domain_subset (X := (2 : V)) ⟨0, by simp⟩ hCμ
    by_cases hLarge : ρ ≤# (2 : V) ^ cofinality ρ
    · have hTwo : (2 : V) ≤# ρ := cardLE_of_subset
        (subset_trans (isCardinal_ω.1.transitive _ two_mem_ω) hωρ)
      have hAbsorb := function_cardEQ_two_pow_of_cardLE hC hωC hTwo hLarge
      have hle := he.le.trans ((hAC.gimel_spec ρ).2.le.trans (hAbsorb.le.trans hBinary))
      exact ⟨hle.trans hb.1, fun h ↦ hb.2 (h.trans hle)⟩
    · have hs : (2 : V) ^ cofinality ρ <# ρ := by
        refine ⟨?_, hLarge⟩
        have hp := hAC.card_spec ((2 : V) ^ cofinality ρ)
        letI := hp.1.1
        letI := hρ.1
        rcases IsOrdinal.subset_or_supset (card ((2 : V) ^ cofinality ρ)) ρ with h | h
        · exact hp.2.ge.trans (cardLE_of_subset h)
        · exact (hLarge ((cardLE_of_subset h).trans hp.2.le)).elim
      have hEq := he.trans ((hAC.gimel_spec ρ).2.trans (hBelow ρ hρκ hρ hωρ hs))
      have hlt := (cardLT_iff_mem_of_isCardinal (hartogs_isCardinal ρ) hκ.1).mpr (hκ.hartogs_mem hρκ)
      exact ⟨hEq.le.trans hlt.1, fun h ↦ hlt.2 (h.trans hEq.le)⟩

/-- The uncountable-cofinality transfer step uses the countable fragment
only at a stationary set of terms of a normal cofinal sequence. -/
theorem HasCountableCofinalitySCH.power_cofinality_of_smallBasePowers
    (hS : HasCountableCofinalitySCH V) (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hωcf : (ω : V) ∈ cofinality κ)
    (hb : (2 : V) ^ cofinality κ <# κ)
    (hs : SmallBasePowers κ (cofinality κ)) :
    κ ^ cofinality κ ≋ hartogs κ := by
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ
  have hμ := cofinality_isCardinal_of_isLimitOrdinal hl
  have hr := cofinality_isRegular_of_isLimitOrdinal hl
  have hωμ := hμ.1.transitive _ hωcf
  have hκL := hAC.isLimitCardinal_of_small_powers_of_cofinality_le hκ hωκ hμ hs (subset_refl _)
  obtain ⟨c, hc, hcof, hcard⟩ := hκL.exists_normal_cofinal_cardinal_sequence hAC hωcf
  have hp := hAC.card_spec ((2 : V) ^ (ω : V))
  have hle : (2 : V) ^ (ω : V) ≤# (2 : V) ^ cofinality κ :=
    function_cardLE_of_domain_subset ⟨0, by simp⟩ hωμ
  have hbω : (2 : V) ^ (ω : V) <# κ :=
    ⟨hle.trans hb.1, fun h ↦ hb.2 (h.trans hle)⟩
  have hbκ : card ((2 : V) ^ (ω : V)) ∈ κ :=
    (cardLT_iff_mem_of_isCardinal hp.1 hκ).mp
      ⟨hp.2.le.trans hbω.1, fun h ↦ hbω.2 (h.trans hp.2.le)⟩
  obtain ⟨S, hStat, hTerms⟩ := hc.stationary_countable_cofinality_above hcof hμ hr hωcf hbκ
  apply power_cofinality_cardEQ_successor_of_stationary_normal_sequence
    hAC hκ hωκ hωcf hs hc hcof hcard hStat
  intro i hi
  obtain ⟨_, hcf, hbi⟩ := hTerms i hi
  have hci := hcard i (hStat.2.1 i hi)
  have hlt := (cardLT_iff_mem_of_isCardinal hp.1 hci).mpr hbi
  have hbi' : (2 : V) ^ (ω : V) <# c ‘ i :=
    ⟨hp.2.ge.trans hlt.1, fun h ↦ hlt.2 (h.trans hp.2.ge)⟩
  rw [hcf]
  exact hS _ hci (exponent_mem_of_binary_power_cardLT isCardinal_ω hci hbi') hcf hbi'

/-- Under choice, the countable-cofinality fragment implies all of SCH. -/
theorem HasCountableCofinalitySCH.hasSCH (hS : HasCountableCofinalitySCH V)
    (hAC : HasChoice V) : HasSCH V := by
  apply hasSCH_iff_binary_power.mpr
  let P : V → Prop := fun κ ↦ IsCardinal κ → (ω : V) ⊆ κ →
    (2 : V) ^ cofinality κ <# κ → κ ^ cofinality κ ≋ hartogs κ
  have hP : ℒₛₑₜ-predicate[V] P := by dsimp [P]; definability
  have hall : ∀ κ : Ordinal V, P κ.val := by
    apply transfinite_induction (P := P) hP
    intro α ih hκ hωκ hb
    have hl := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ
    have hμ := cofinality_isCardinal_of_isLimitOrdinal hl
    have hωμ := omega_subset_of_isLimitOrdinal (cofinality_isLimitOrdinal_of_isLimitOrdinal hl)
    have hcfκ := exponent_mem_of_binary_power_cardLT hμ hκ hb
    have hκL : IsLimitCardinal α.val := by
      by_contra hn
      have hr := hAC.regular_of_not_limitCardinal hκ hωκ hn
      change cofinality α.val = α.val at hr
      rw [hr] at hcfκ
      exact mem_irrefl α.val hcfκ
    by_cases he : cofinality α.val = (ω : V)
    · have hωα : (ω : V) ∈ α.val := he ▸ hcfκ
      have hb' : (2 : V) ^ (ω : V) <# α.val := he ▸ hb
      simpa only [he] using hS α.val hκ hωα he hb'
    have hωcf : (ω : V) ∈ cofinality α.val := by
      letI := hμ.1
      rcases IsOrdinal.subset_iff.mp hωμ with hh | hh
      · exact (he hh.symm).elim
      · exact hh
    have hs : SmallBasePowers α.val (cofinality α.val) := by
      apply smallBasePowers_of_SCH_below hAC hκL hμ hωμ hb
      intro ρ hρα hρ hωρ hbρ
      exact ih ⟨ρ, hρ.1⟩ (Ordinal.lt_def.mpr hρα) hρ hωρ hbρ
    exact hS.power_cofinality_of_smallBasePowers hAC hκ hωκ hωcf hb hs
  intro κ hκ hωκ hb
  exact hall ⟨κ, hκ.1⟩ hκ hωκ hb

theorem hasSCH_iff_countableCofinalitySCH (hAC : HasChoice V) :
    HasSCH V ↔ HasCountableCofinalitySCH V :=
  ⟨HasSCH.countableCofinality, fun h ↦ h.hasSCH hAC⟩

end LO.FirstOrder.SetTheory
