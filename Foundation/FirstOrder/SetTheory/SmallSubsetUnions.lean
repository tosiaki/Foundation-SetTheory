module

public import Foundation.FirstOrder.SetTheory.SmallSubsets
public import Foundation.FirstOrder.SetTheory.ClubSmallIntersection
public import Foundation.FirstOrder.SetTheory.Konig

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem HasChoice.mem_subsetsBelowCardinality_iff (hAC : HasChoice V) {A X κ : V}
    (hκ : IsCardinal κ) : A ∈ subsetsBelowCardinality X κ ↔ A ⊆ X ∧ A <# κ := by
  rw [mem_subsetsBelowCardinality]
  constructor
  · rintro ⟨hAX, μ, hμκ, hμ, he⟩
    have ht := (cardLT_iff_mem_of_isCardinal hμ hκ).mpr hμκ
    exact ⟨hAX, he.le.trans ht.1, fun h ↦ ht.2 (h.trans he.le)⟩
  · rintro ⟨hAX, ht⟩
    have hc := hAC.card_spec A
    exact ⟨hAX, card A, (cardLT_iff_mem_of_isCardinal hc.1 hκ).mp
      ⟨hc.2.le.trans ht.1, fun h ↦ ht.2 (h.trans hc.2.le)⟩, hc.1, hc.2.symm⟩

/-- Regularity bounds a union of fewer than κ sets, each of size below κ.
Choice is explicit: the members need not have a common given well-order. -/
theorem HasChoice.sUnion_cardLT_of_regular (hAC : HasChoice V) {H κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hH : H <# κ) (hSmall : ∀ A ∈ H, A <# κ) : ⋃ˢ H <# κ := by
  obtain ⟨α, hα, e, he⟩ := exists_small_ordinal_enumeration hκ.1 hH
  have hv (i : V) (hi : i ∈ α) : e ‘ i ∈ H :=
    range_subset_of_mem_function he.mem_function _ (value_mem_range he.mem_function hi)
  have hc (i : V) (hi : i ∈ α) : card (e ‘ i) ∈ κ := by
    have hs := hSmall _ (hv i hi)
    have hp := hAC.card_spec (e ‘ i)
    exact (cardLT_iff_mem_of_isCardinal hp.1 hκ).mp
      ⟨hp.2.le.trans hs.1, fun h ↦ hs.2 (h.trans hp.2.le)⟩
  obtain ⟨f, hf, hfg⟩ := graph_exists_mem_function_of_definableFunction α κ
    (fun i ↦ card (e ‘ i)) (by definability) hc
  have hfv (i : V) (hi : i ∈ α) : f ‘ i = card (e ‘ i) :=
    value_eq_of_kpair_mem hf ((hfg i hi _).mpr rfl)
  let σ := ⋃ˢ range f
  have hσ : σ ∈ κ := hr.sup_range_mem hκ (hκ.1.transitive _ hω) hα hf
  have hmax {a b : V} (ha : a ∈ κ) (hb : b ∈ κ) : a ∪ b ∈ κ := by
    letI := hκ.1.of_mem ha
    letI := hκ.1.of_mem hb
    rcases IsOrdinal.subset_or_supset (α := a) (β := b) with h | h
    · exact (union_eq_iff_left.mpr h).symm ▸ hb
    · exact (union_eq_iff_right.mpr h).symm ▸ ha
  let θ := (ω : V) ∪ (α ∪ σ)
  have hθ : θ ∈ κ := hmax hω (hmax hα hσ)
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
    obtain ⟨i, hiA⟩ := mem_range_iff.mp (he.range_eq.symm ▸ hA)
    have hi := (mem_of_mem_functions he.mem_function hiA).1
    have hEq := value_eq_of_kpair_mem he.mem_function hiA
    have hsub : card A ⊆ σ := by
      rw [← hEq, ← hfv i hi]
      exact subset_sUnion_of_mem (value_mem_range hf hi)
    exact (hAC.card_spec A).2.ge.trans
      ((cardLE_of_subset (subset_trans hsub hσθ)).trans hθc.2.ge)
  have hu := hAC.sUnion_cardLE_of_bound hθc.1 hωc hHc hAc
  have ht := (cardLT_iff_mem_of_isCardinal hθc.1 hκ).mpr hθκ
  exact ⟨hu.trans ht.1, fun h ↦ ht.2 (h.trans hu)⟩

theorem HasChoice.sUnion_mem_subsetsBelowCardinality (hAC : HasChoice V) {H X κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hH : H ⊆ subsetsBelowCardinality X κ) (hSmall : H <# κ) :
    ⋃ˢ H ∈ subsetsBelowCardinality X κ := by
  apply (hAC.mem_subsetsBelowCardinality_iff hκ).mpr
  refine ⟨?_, hAC.sUnion_cardLT_of_regular hκ hr hω hSmall (fun A hA ↦
    ((hAC.mem_subsetsBelowCardinality_iff hκ).mp (hH A hA)).2)⟩
  intro x hx
  obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
  exact (mem_subsetsBelowCardinality.mp (hH A hA)).1 x hxA

end LO.FirstOrder.SetTheory
