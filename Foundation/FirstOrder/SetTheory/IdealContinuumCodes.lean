module

public import Foundation.FirstOrder.SetTheory.IdealNodeBounds
public import Foundation.FirstOrder.SetTheory.IdealTerminalMap
public import Foundation.FirstOrder.SetTheory.CardinalExponentiation

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem HasChoice.omegaOne_cardLE_continuum (hAC : HasChoice V) :
    hartogs (ω : V) ≤# (2 : V) ^ (ω : V) := by
  have hc := hAC.card_spec (℘ (ω : V))
  have hn : ¬ card (℘ (ω : V)) ≤# (ω : V) := by
    intro hh
    exact (cardLT_power (ω : V)).2 (hc.2.ge.trans hh)
  exact (cardLE_of_subset (hartogs_least (ω : V) _ hc.1.1 hn)).trans
    (hc.2.le.trans (two_pow_cardEQ_power (ω : V)).ge)

theorem HasChoice.countableSubsets_omegaOne_cardLE_continuum (hAC : HasChoice V) :
    countableSubsets (hartogs (ω : V)) ≤# (2 : V) ^ (ω : V) := by
  have hw := (hartogs_least_cardinal_above_of_isCardinal (isCardinal_ω (V := V))).2.1
  have hsub := (hartogs_isOrdinal (ω : V)).transitive _ hw
  have hinf : ¬ IsFinite (hartogs (ω : V)) :=
    fun hh ↦ hh.not_cardLE_of_omega_subset hsub (CardLE.refl _)
  have hne : IsNonempty (hartogs (ω : V)) := ⟨ω, hw⟩
  have htwo : (2 : V) ≤# hartogs (ω : V) :=
    cardLE_of_subset (subset_trans (IsOrdinal.ω.transitive _ two_mem_ω) hsub)
  exact (hAC.countableSubsets_cardLE_power hinf hne (CardLE.refl _)).trans
    (function_cardEQ_two_pow_of_cardLE isCardinal_ω (subset_refl _) htwo
      hAC.omegaOne_cardLE_continuum).le

theorem IsIdealLevelSystem.terminalFamily_cardLE_continuum {F s I X : V}
    (h : IsIdealLevelSystem F s I X (hartogs (ω : V)))
    (hs : IsIdealSplitSelector s I X) (hI : IsIdealOn I X)
    (hcc : HasCountableDisjointPositiveSets I X) (hAC : HasChoice V) :
    idealTerminalFamily F I X (hartogs (ω : V)) ≤# (2 : V) ^ (ω : V) := by
  have hw := (hartogs_least_cardinal_above_of_isCardinal (isCardinal_ω (V := V))).2.1
  exact (h.terminalFamily_cardLE_countableSubsets_cardinal hs hI hcc hAC
    (hartogs_isCardinal _) ((hartogs_isOrdinal (ω : V)).transitive _ hw)
    (fun _ hi ↦ cardLE_of_mem_hartogs hi)).trans hAC.countableSubsets_omegaOne_cardLE_continuum

/-- Atomless ccc ideals admit a continuum-valued map with every fiber null. -/
theorem IsAtomlessIdealOn.exists_continuum_null_fiber_map {I X : V}
    (ha : IsAtomlessIdealOn I X) (hcc : HasCountableDisjointPositiveSets I X)
    (hAC : HasChoice V) :
    ∃ g ∈ ((2 : V) ^ (ω : V)) ^ X,
      ∀ y ∈ (2 : V) ^ (ω : V), filterPreimage g X {y} ∈ I := by
  classical
  obtain ⟨s, hs⟩ := ha.exists_splitSelector hAC
  obtain ⟨F, hF⟩ := exists_idealLevelSystem s I X (hartogs_isOrdinal (ω : V))
  have hw := (hartogs_least_cardinal_above_of_isCardinal (isCardinal_ω (V := V))).2.1
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset (hartogs_isCardinal (ω : V))
    ((hartogs_isOrdinal (ω : V)).transitive _ hw)
  obtain ⟨f, hf, hfib⟩ := hF.exists_terminal_map hs ha.1 hcc hl (hartogs_not_cardLE (ω : V))
  obtain ⟨e, he, hinj⟩ := hF.terminalFamily_cardLE_continuum hs ha.1 hcc hAC
  obtain ⟨g, hg, hgraph⟩ := graph_exists_mem_function_of_definableFunction X
    ((2 : V) ^ (ω : V)) (fun x ↦ e ‘ (f ‘ x)) (by definability) (by
      intro x hx
      exact range_subset_of_mem_function he _ (value_mem_range he
        (range_subset_of_mem_function hf _ (value_mem_range hf hx))))
  have hv (x : V) (hx : x ∈ X) : g ‘ x = e ‘ (f ‘ x) :=
    value_eq_of_kpair_mem hg ((hgraph x hx _).mpr rfl)
  refine ⟨g, hg, ?_⟩
  intro y hy
  by_cases hex : ∃ x ∈ X, g ‘ x = y
  · obtain ⟨x, hx, hxy⟩ := hex
    have hcell := range_subset_of_mem_function hf _ (value_mem_range hf hx)
    apply ha.1.downward _ (hfib _ hcell).2
    intro z hz
    obtain ⟨hzX, hzy⟩ := mem_filterPreimage.mp hz
    have hev : e ‘ (f ‘ z) = e ‘ (f ‘ x) :=
      (hv z hzX).symm.trans ((mem_singleton_iff.mp hzy).trans (hxy.symm.trans (hv x hx)))
    have hzcell := range_subset_of_mem_function hf _ (value_mem_range hf hzX)
    obtain ⟨u, _, hzu⟩ := exists_of_mem_function he _ hzcell
    obtain ⟨v, _, hxv⟩ := exists_of_mem_function he _ hcell
    have huv : u = v := (value_eq_of_kpair_mem he hzu).symm.trans
      (hev.trans (value_eq_of_kpair_mem he hxv))
    have heq := hinj _ _ v (huv ▸ hzu) hxv
    exact mem_filterPreimage.mpr ⟨hzX, mem_singleton_iff.mpr heq⟩
  · have hem : filterPreimage g X {y} = ∅ := by
      apply mem_ext_iff.mpr
      intro x
      constructor
      · intro hx
        obtain ⟨hxX, hxy⟩ := mem_filterPreimage.mp hx
        exact (hex ⟨x, hxX, mem_singleton_iff.mp hxy⟩).elim
      · intro hx; exact (not_mem_empty hx).elim
    exact hem.symm ▸ ha.1.empty_mem

end LO.FirstOrder.SetTheory
