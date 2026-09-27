module

public import Foundation.FirstOrder.SetTheory.SmallSubsetUnions
public import Foundation.FirstOrder.SetTheory.RegularCardinalPower

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Fewer than cf κ many sets of size below κ have union of size below κ.
Unlike the regular-cardinal bound, κ itself may be singular. -/
theorem HasChoice.sUnion_cardLT_of_lt_cofinality (hAC : HasChoice V) {H κ : V}
    (hκ : IsCardinal κ) (hω : (ω : V) ∈ κ)
    (hH : H <# cofinality κ) (hSmall : ∀ A ∈ H, A <# κ) : ⋃ˢ H <# κ := by
  have hωκ := hκ.1.transitive _ hω
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ
  have hc := cofinality_isCardinal_of_isLimitOrdinal hl
  obtain ⟨α,hα,e,he⟩ := exists_small_ordinal_enumeration hc.1 hH
  have hv i (hi : i ∈ α) : e ‘ i ∈ H :=
    range_subset_of_mem_function he.mem_function _ (value_mem_range he.mem_function hi)
  have hCard i (hi : i ∈ α) : card (e ‘ i) ∈ κ := by
    have hs := hSmall _ (hv i hi)
    have hp := hAC.card_spec (e ‘ i)
    exact (cardLT_iff_mem_of_isCardinal hp.1 hκ).mp
      ⟨hp.2.le.trans hs.1,fun h ↦ hs.2 (h.trans hp.2.le)⟩
  obtain ⟨f,hf,hfg⟩ := graph_exists_mem_function_of_definableFunction α κ
    (fun i ↦ card (e ‘ i)) (by definability) hCard
  obtain ⟨σ,hσ,hBound⟩ := function_mem_smaller_base_of_lt_cofinality hκ hωκ hα hf
  have hακ := cofinality_subset_of_isLimitOrdinal hl _ hα
  have hmax {a b : V} (ha : a ∈ κ) (hb : b ∈ κ) : a ∪ b ∈ κ := by
    letI := hκ.1.of_mem ha
    letI := hκ.1.of_mem hb
    rcases IsOrdinal.subset_or_supset (α := a) (β := b) with h | h
    · exact (union_eq_iff_left.mpr h).symm ▸ hb
    · exact (union_eq_iff_right.mpr h).symm ▸ ha
  let θ := (ω : V) ∪ (α ∪ σ)
  have hθ : θ ∈ κ := hmax hω (hmax hακ hσ)
  have hθc := hAC.card_spec θ
  have hθκ := card_mem_of_mem_of_isCardinal hκ (hκ.1.of_mem hθ) hθ
  have hωθ : (ω : V) ⊆ θ := subset_union_left _ _
  have hαθ : α ⊆ θ := subset_trans (subset_union_left _ _) (subset_union_right _ _)
  have hσθ : σ ⊆ θ := subset_trans (subset_union_right _ _) (subset_union_right _ _)
  have hωc : (ω : V) ⊆ card θ := (cardLE_iff_subset_of_isCardinal isCardinal_ω hθc.1).mp
    ((cardLE_of_subset hωθ).trans hθc.2.ge)
  have hHc : H ≤# card θ := (CardEQ.of_bijective he).ge.trans
    ((cardLE_of_subset hαθ).trans hθc.2.ge)
  have hAc : ∀ A ∈ H, A ≤# card θ := by
    intro A hA
    obtain ⟨i,hiA⟩ := mem_range_iff.mp (he.range_eq.symm ▸ hA)
    have hi := (mem_of_mem_functions he.mem_function hiA).1
    have heA := value_eq_of_kpair_mem he.mem_function hiA
    have hec := value_eq_of_kpair_mem hf ((hfg i hi _).mpr rfl)
    have hm : card A ∈ σ := by
      rw [← heA,← hec]
      exact range_subset_of_mem_function hBound _ (value_mem_range hBound hi)
    exact (hAC.card_spec A).2.ge.trans ((cardLE_of_subset
      (subset_trans ((hκ.1.of_mem hσ).transitive _ hm) hσθ)).trans hθc.2.ge)
  have hu := hAC.sUnion_cardLE_of_bound hθc.1 hωc hHc hAc
  have ht := (cardLT_iff_mem_of_isCardinal hθc.1 hκ).mpr hθκ
  exact ⟨hu.trans ht.1,fun h ↦ ht.2 (h.trans hu)⟩

end LO.FirstOrder.SetTheory
