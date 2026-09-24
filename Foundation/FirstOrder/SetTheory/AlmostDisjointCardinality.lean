module

public import Foundation.FirstOrder.SetTheory.AlmostDisjointFunctions
public import Foundation.FirstOrder.SetTheory.BoundedFunctionCodes

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The normal cofinal sequence and stationary set may depend on the function. -/
def HasStationaryNormalBound (f μ κ : V) : Prop :=
  ∃ c S, IsNormalOrdinalFunction c μ κ ∧ IsCofinal (range c) κ ∧
    IsStationaryInOrdinal S μ ∧ ∀ i ∈ S, f ‘ i ∈ c ‘ i

instance HasStationaryNormalBound.definable : ℒₛₑₜ-relation₃[V] HasStationaryNormalBound := by
  unfold HasStationaryNormalBound
  definability

/-- Counting lemma: almost-disjoint functions with bounded stationary
restrictions inject into pairs of a subset of μ and a bounded total function.
The original functions need not take values below κ away from that subset. -/
theorem almostDisjoint_cardLE_of_stationarily_bounded (hAC : HasChoice V)
    {F κ μ : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hμ : IsCardinal μ) (hωμ : (ω : V) ∈ μ)
    (hs : SmallBasePowers κ μ) (hF : IsAlmostDisjointFamilyOn F μ)
    (hb : ∀ f ∈ F, ∃ T, IsStationaryInOrdinal T μ ∧ ∃ b ∈ κ, ∀ i ∈ T, f ‘ i ∈ b) :
    F ≤# κ := by
  let W := (℘ μ) ×ˢ boundedOrdinalFunctions κ μ
  obtain ⟨q, hq, hrel⟩ := hAC.select_definable_relation F W
    (fun f p ↦ IsStationaryInOrdinal (kpair.π₁ p) μ ∧
      ∀ i ∈ kpair.π₁ p, (kpair.π₂ p) ‘ i = f ‘ i) (by definability) (by
      intro f hf
      obtain ⟨T, hT, b, hbκ, hfT⟩ := hb f hf
      obtain ⟨g, hg, he⟩ := exists_bounded_extension
        (isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ) hT.2.1 hbκ hfT
      refine ⟨⟨T, g⟩ₖ, kpair_mem_iff.mpr ⟨mem_power_iff.mpr hT.2.1, hg⟩, ?_⟩
      simpa using And.intro hT he)
  have hinj : Injective q := by
    intro f g p hfp hgp
    have hf := (mem_of_mem_functions hq hfp).1
    have hg := (mem_of_mem_functions hq hgp).1
    have hrF := hrel f hf
    have hrG := hrel g hg
    rw [value_eq_of_kpair_mem hq hfp] at hrF
    rw [value_eq_of_kpair_mem hq hgp] at hrG
    by_contra hne
    obtain ⟨β, hβ, hdiff⟩ := (hF.2.2 f hf g hg hne).2.2.2
    obtain ⟨i, hi, hβi⟩ := hrF.1.exists_above hμ hωμ hβ
    exact hdiff i (hrF.1.2.1 i hi) hβi ((hrF.2 i hi).symm.trans (hrG.2 i hi))
  have hp : ℘ μ ≤# κ := (two_pow_cardEQ_power μ).ge.trans
    (hs 2 (hωκ _ two_mem_ω) (isCardinal_of_mem_ω two_mem_ω)).1
  exact (show F ≤# W from ⟨q, hq, hinj⟩).trans
    ((hp.prod (hAC.boundedOrdinalFunctions_cardLE hκ hωκ hs)).trans
      (prod_cardEQ_self_of_isCardinal_of_ω_subset hκ hωκ).le)

/-- The stationary normal-bound version for any regular uncountable domain. -/
theorem almostDisjoint_cardLE_of_normal_bounds (hAC : HasChoice V)
    {F κ μ : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hμ : IsCardinal μ) (hreg : IsRegular μ) (hωμ : (ω : V) ∈ μ)
    (hs : SmallBasePowers κ μ) (hF : IsAlmostDisjointFamilyOn F μ)
    (hb : ∀ f ∈ F, HasStationaryNormalBound f μ κ) : F ≤# κ := by
  apply almostDisjoint_cardLE_of_stationarily_bounded hAC hκ hωκ hμ hωμ hs hF
  intro f hf
  obtain ⟨c, S, hc, _, hS, hdom⟩ := hb f hf
  obtain ⟨T, hT, _, b, hbκ, hbT⟩ :=
    stationarily_bounded_of_normal_domination hAC hμ hreg hωμ hc hS hdom
  exact ⟨T, hT, b, hbκ, hbT⟩

/-- For μ = cf κ > ω, small powers of every smaller cardinal bound the
size of any almost-disjoint family with individual stationary normal bounds. -/
theorem almostDisjoint_cardLE_of_cofinality_bounds (hAC : HasChoice V)
    {F κ : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hωcf : (ω : V) ∈ cofinality κ) (hs : SmallBasePowers κ (cofinality κ))
    (hF : IsAlmostDisjointFamilyOn F (cofinality κ))
    (hb : ∀ f ∈ F, HasStationaryNormalBound f (cofinality κ) κ) : F ≤# κ := by
  have hlim := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ
  exact almostDisjoint_cardLE_of_normal_bounds hAC hκ hωκ
    (cofinality_isCardinal_of_isLimitOrdinal hlim)
    (cofinality_isRegular_of_isLimitOrdinal hlim) hωcf hs hF hb

end LO.FirstOrder.SetTheory
