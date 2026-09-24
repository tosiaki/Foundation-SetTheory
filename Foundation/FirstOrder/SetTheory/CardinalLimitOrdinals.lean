module

public import Foundation.FirstOrder.SetTheory.OrdinalClubLimitPoints

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Adding omega stays below an uncountable initial ordinal, even if it is singular. -/
theorem ordinalAdd_omega_mem_cardinal {κ x : V} (hκ : IsCardinal κ)
    (hω : (ω : V) ∈ κ) (hx : x ∈ κ) : IsOrdinal.ordinalAddValue x (ω : V) ∈ κ := by
  let xo : Ordinal V := ⟨x, hκ.1.of_mem hx⟩
  let wo : Ordinal V := ⟨ω, inferInstance⟩
  letI := xo.ordinal
  let δ := Ordinal.addValue xo wo
  have hδord : IsOrdinal δ := IsOrdinal.ordinalAddValue_isOrdinal x ω xo.ordinal wo.ordinal
  have hδEQ : δ ≋ orderSumCarrier x (ω : V) := by
    obtain ⟨f, hf⟩ := Ordinal.wellOrderType_isOrderIso
      (S := orderSumRel (IsOrdinal.memRelOn x) x (IsOrdinal.memRelOn (ω : V)) ω)
      (Y := orderSumCarrier x (ω : V))
      (hSwo := orderSum_isWellOrderOn
        (hR := IsOrdinal.wellOrderOn_memRelOn (α := x))
        (hS := IsOrdinal.wellOrderOn_memRelOn (α := (ω : V))))
    have he := Ordinal.addValue_eq_wellOrderTypeVal_orderSum_memRelOn xo wo
    change δ = _ at he
    rw [he]
    exact CardEQ.of_bijective (IsOrderIso.bijective hf)
  have hcx := card_isCardinal_of_isOrdinal xo.ordinal
  have hcxEQ := card_cardEQ_of_isOrdinal xo.ordinal
  have hAdd := cardAdd_spec_of_isOrdinal hcx.1 (show IsOrdinal (ω : V) from inferInstance)
  have hCard : card δ = cardAdd (card x) (ω : V) :=
    ((card_eq_iff δ _).mpr (Or.inl ⟨hAdd.1,
      hAdd.2.trans ((hcxEQ.orderSumCarrier (CardEQ.refl (ω : V))).trans hδEQ.symm)⟩)).symm
  have hcxκ := card_mem_of_mem_of_isCardinal hκ xo.ordinal hx
  have hMax : ordinalMax (card x) (ω : V) ∈ κ := by
    letI := hcx.1
    rcases IsOrdinal.subset_or_supset (α := card x) (β := (ω : V)) with hcω | hωc
    · simpa [ordinalMax, union_eq_iff_left.mpr hcω] using hω
    · simpa [ordinalMax, union_eq_iff_right.mpr hωc] using hcxκ
  apply mem_of_card_mem_of_isCardinal hκ hδord
  rw [hCard, cardAdd_eq_ordinalMax_of_isCardinal_of_ω_subset hcx isCardinal_ω (Or.inr (subset_refl _))]
  exact hMax

theorem ordinalAdd_omega_isLimit {x : V} (hx : IsOrdinal x) :
    IsLimitOrdinal (IsOrdinal.ordinalAddValue x (ω : V)) := by
  let xo : Ordinal V := ⟨x, hx⟩
  let wo : Ordinal V := ⟨ω, inferInstance⟩
  let δ := Ordinal.addValue xo wo
  have hδord : IsOrdinal δ := IsOrdinal.ordinalAddValue_isOrdinal x ω hx inferInstance
  obtain ⟨g, hg, hGraph⟩ := Ordinal.addValue_isOrderIso_sdiff_left xo wo
  have hv (n : V) (hn : n ∈ (ω : V)) : g ‘ n = IsOrdinal.ordinalAddValue x n :=
    value_eq_of_kpair_mem hg.mem_function ((hGraph n hn _).mpr rfl)
  have hRange (n : V) (hn : n ∈ (ω : V)) : g ‘ n ∈ δ :=
    (mem_sdiff_iff.mp (range_subset_of_mem_function hg.mem_function _ (value_mem_range hg.mem_function hn))).1
  have hGrow (n : V) (hn : n ∈ (ω : V)) : g ‘ n ∈ g ‘ (succ n) :=
    (IsOrdinal.kpair_mem_memRelOn_iff.mp ((hg.rel_iff hn (ω_succ_closed hn)).mp
      (IsOrdinal.kpair_mem_memRelOn_iff.mpr ⟨hn, ω_succ_closed hn, mem_succ_self n⟩))).2.2
  have hAbove : ∀ y ∈ δ, ∃ z ∈ δ, y ∈ z := by
    intro y hy
    by_cases hyx : y ∈ x
    · refine ⟨g ‘ 0, hRange 0 zero_mem_ω, ?_⟩
      simpa [hv 0 zero_mem_ω] using hyx
    · have hyr : y ∈ range g := hg.range_eq.symm ▸ mem_sdiff_iff.mpr ⟨hy, hyx⟩
      obtain ⟨n, hny⟩ := mem_range_iff.mp hyr
      have hn := (mem_of_mem_functions hg.mem_function hny).1
      exact ⟨g ‘ (succ n), hRange (succ n) (ω_succ_closed hn),
        value_eq_of_kpair_mem hg.mem_function hny ▸ hGrow n hn⟩
  change IsLimitOrdinal δ
  refine ⟨hδord, ?_, ?_⟩
  · intro he
    have hh : g ‘ 0 ∈ (0 : V) := he ▸ hRange 0 zero_mem_ω
    simpa [zero_def] using hh
  · rintro ⟨b, he⟩
    have hb : b ∈ δ := he.symm ▸ mem_succ_self b
    obtain ⟨z, hz, hbz⟩ := hAbove b hb
    rw [he] at hz
    rcases mem_succ_iff.mp hz with hez | hzb
    · exact mem_irrefl b (hez ▸ hbz)
    · exact mem_irrefl b ((hδord.of_mem hb).transitive z hzb b hbz)

/-- Limit ordinals form a club below every uncountable cardinal. No regularity or AC. -/
theorem limitOrdinalsBelow_club {κ : V} (hκ : IsCardinal κ) (hω : (ω : V) ∈ κ) :
    IsClubInOrdinal (limitOrdinalsBelow κ) κ := by
  refine ⟨limitOrdinalsBelow_closed hκ.1, hκ.1, sep_subset, subset_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨δ, hδ, hxδ⟩ := mem_sUnion_iff.mp hx
    exact hκ.1.transitive δ (mem_limitOrdinalsBelow.mp hδ).1 x hxδ
  · intro x hx
    have hxord := hκ.1.of_mem hx
    have hxδ : x ∈ IsOrdinal.ordinalAddValue x (ω : V) := by
      have hh := IsOrdinal.ordinalAddValue_strictIncreasing_right (a := x)
        (hγ := (show IsOrdinal (ω : V) from inferInstance)) (hβγ := zero_mem_ω)
      simpa using hh
    exact mem_sUnion_iff.mpr ⟨IsOrdinal.ordinalAddValue x ω,
      mem_limitOrdinalsBelow.mpr ⟨ordinalAdd_omega_mem_cardinal hκ hω hx, ordinalAdd_omega_isLimit hxord⟩, hxδ⟩

end LO.FirstOrder.SetTheory
