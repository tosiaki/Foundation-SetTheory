module

public import Foundation.FirstOrder.SetTheory.SCHCountableCofinality

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- GCH restricted to the infinite cardinals strictly below a given bound.
The power is a function set, so no choice is implicit in this definition. -/
def HasGCHBelow (κ : V) : Prop :=
  ∀ μ ∈ κ, IsCardinal μ → (ω : V) ⊆ μ → (2 : V) ^ μ ≋ hartogs μ

instance HasGCHBelow.definable : ℒₛₑₜ-predicate[V] (HasGCHBelow (V := V)) := by
  unfold HasGCHBelow
  definability

theorem HasGCH.below (hG : HasGCH V) (κ : V) : HasGCHBelow κ :=
  fun _ _ hμ hωμ ↦ hG.two_power hμ hωμ

/-- The local GCH assumption already makes a limit cardinal strong limit. -/
theorem HasGCHBelow.strongLimit {κ : V} (hG : HasGCHBelow κ)
    (hκ : IsLimitCardinal κ) : IsStrongLimitCardinal κ := by
  refine ⟨hκ.1, hκ.2.1, ?_⟩
  intro μ hμκ hμ
  letI := hμ.1
  have hfOr : μ ∈ (ω : V) ∨ (ω : V) ⊆ μ := by
    rcases IsOrdinal.mem_trichotomy (α := μ) (β := (ω : V)) with hf | he | hi
    · exact Or.inl hf
    · exact Or.inr (by rw [he])
    · exact Or.inr (hμ.1.transitive _ hi)
  rcases hfOr with hf | hi
  · exact ((IsFinite.of_mem_ω two_mem_ω).function_nat hf).cardLT_of_omega_subset hκ.2.1
  · have he := hG μ hμκ hμ hi
    have hs := (cardLT_iff_mem_of_isCardinal (hartogs_isCardinal μ) hκ.1).mpr
      (hκ.hartogs_mem hμκ)
    exact ⟨he.le.trans hs.1, fun h ↦ hs.2 (h.trans he.le)⟩

/-- GCH at a single infinite cardinal determines its gimel value.
The lower bound is König's inequality; the upper bound is graph coding. -/
theorem power_cofinality_cardEQ_successor_of_two_power (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hTwo : (2 : V) ^ κ ≋ hartogs κ) : κ ^ cofinality κ ≋ hartogs κ := by
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ
  have hu := (function_cardLE_two_pow_base hκ hωκ (cofinality_subset_of_isLimitOrdinal hl)).trans hTwo.le
  have hp := hAC.card_spec (κ ^ cofinality κ)
  have hlow := hartogs_least κ (card (κ ^ cofinality κ)) hp.1.1
    (fun h ↦ not_cardLE_power_cofinality_of_isCardinal_of_ω_subset hκ hωκ (hp.2.ge.trans h))
  exact ⟨hu, (cardLE_of_subset hlow).trans hp.2.le⟩

/-- Silver's theorem: GCH below a singular cardinal of uncountable
cofinality implies GCH at that cardinal. No global GCH or SCH is assumed. -/
theorem HasGCHBelow.two_power_cardEQ_successor (hAC : HasChoice V) {κ : V}
    (hG : HasGCHBelow κ) (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hSing : cofinality κ ∈ κ) (hωcf : (ω : V) ∈ cofinality κ) :
    (2 : V) ^ κ ≋ hartogs κ := by
  have hκL : IsLimitCardinal κ := by
    by_contra hn
    have hr := hAC.regular_of_not_limitCardinal hκ hωκ hn
    change cofinality κ = κ at hr
    rw [hr] at hSing
    exact mem_irrefl κ hSing
  have hStrong := hG.strongLimit hκL
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ
  have hμ := cofinality_isCardinal_of_isLimitOrdinal hl
  have hr := cofinality_isRegular_of_isLimitOrdinal hl
  have hs : SmallBasePowers κ (cofinality κ) :=
    fun ν hνκ hν ↦ hStrong.power_cardLT hν hνκ hμ hSing
  obtain ⟨c, hc, hcof, hcard⟩ := hκL.exists_normal_cofinal_cardinal_sequence hAC hωcf
  have hωκ' : (ω : V) ∈ κ := hκ.1.transitive _ hSing _ hωcf
  obtain ⟨S, hStat, hTerms⟩ := hc.stationary_countable_cofinality_above hcof hμ hr hωcf hωκ'
  have hGim : κ ^ cofinality κ ≋ hartogs κ := by
    apply power_cofinality_cardEQ_successor_of_stationary_normal_sequence
      hAC hκ hωκ hωcf hs hc hcof hcard hStat
    intro i hi
    have hiμ := hStat.2.1 i hi
    have hci := hcard i hiμ
    have hωci := hci.1.transitive _ (hTerms i hi).2.2
    have hciκ := range_subset_of_mem_function hc.2.2.1.1 _
      (value_mem_range hc.2.2.1.1 hiμ)
    exact power_cofinality_cardEQ_successor_of_two_power hAC hci hωci (hG _ hciκ hci hωci)
  exact (hAC.strongLimit_two_power_cardEQ hStrong).trans hGim

theorem HasGCHBelow.powerSet_cardEQ_successor (hAC : HasChoice V) {κ : V}
    (hG : HasGCHBelow κ) (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hSing : cofinality κ ∈ κ) (hωcf : (ω : V) ∈ cofinality κ) :
    ℘ κ ≋ hartogs κ :=
  (two_pow_cardEQ_power κ).symm.trans (hG.two_power_cardEQ_successor hAC hκ hωκ hSing hωcf)

theorem HasGCHBelow.card_two_power_eq_successor (hAC : HasChoice V) {κ : V}
    (hG : HasGCHBelow κ) (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hSing : cofinality κ ∈ κ) (hωcf : (ω : V) ∈ cofinality κ) :
    card ((2 : V) ^ κ) = hartogs κ :=
  card_eq_of_cardinal_equinumerous (hartogs_isCardinal κ)
    (hG.two_power_cardEQ_successor hAC hκ hωκ hSing hωcf)

end LO.FirstOrder.SetTheory
