module

public import Foundation.FirstOrder.SetTheory.FinitePartitionRelation
public import Foundation.FirstOrder.SetTheory.LimitCardinalPower
public import Foundation.FirstOrder.SetTheory.StationaryCofinalMatrix

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A regular-sized block above cf κ can be thinned without losing size so
that the union of its assigned small sets still has size below κ. -/
theorem HasChoice.thin_regular_block_small_union (hAC : HasChoice V) {κ μ X A g : V}
    (hκ : IsLimitCardinal κ) (hμ : IsCardinal μ) (hr : IsRegular μ)
    (hωμ : (ω : V) ∈ μ) (hμκ : μ ∈ κ) (hcμ : cofinality κ <# μ)
    (hX : X ⊆ A) (hSize : X ≋ μ) (hg : g ∈ (℘ κ) ^ A)
    (hSmall : ∀ x ∈ X, g ‘ x <# κ) :
    ∃ Y, Y ⊆ X ∧ Y ≋ μ ∧ ⋃ˢ (g “ Y) <# κ := by
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset hκ.1 hκ.2.1
  obtain ⟨c,hc⟩ := cofinality_hasFunction (hasCofinalFunction_of_isLimitOrdinal hl)
  have hcv i (hi : i ∈ cofinality κ) : c ‘ i ∈ κ :=
    range_subset_of_mem_function hc.mem_function _ (value_mem_range hc.mem_function hi)
  obtain ⟨e,he⟩ := hSize.symm.exists_bijective
  have hev i (hi : i ∈ μ) : e ‘ i ∈ X :=
    range_subset_of_mem_function he.mem_function _ (value_mem_range he.mem_function hi)
  obtain ⟨b,hb,hbSpec⟩ := hAC.select_definable_relation μ (cofinality κ)
    (fun t i ↦ card (g ‘ (e ‘ t)) ∈ c ‘ i) (by definability) (by
      intro t ht
      have hs := hSmall _ (hev t ht)
      have hp := hAC.card_spec (g ‘ (e ‘ t))
      have hm : card (g ‘ (e ‘ t)) ∈ κ := (cardLT_iff_mem_of_isCardinal hp.1 hκ.1).mp
        ⟨hp.2.le.trans hs.1,fun h ↦ hs.2 (h.trans hp.2.le)⟩
      rw [← hc.isCofinal.2] at hm
      obtain ⟨v,hv,hmv⟩ := mem_sUnion_iff.mp hm
      obtain ⟨i,hiv⟩ := mem_range_iff.mp hv
      have hi := (mem_of_mem_functions hc.mem_function hiv).1
      refine ⟨i,hi,?_⟩
      simpa only [value_eq_of_kpair_mem hc.mem_function hiv] using hmv)
  obtain ⟨I,hI,hISize,j,hj,hConst⟩ := hAC.exists_large_constant_subset hμ hr hωμ hcμ hb
  let Y := e “ I
  have hYX : Y ⊆ X := subset_trans (image_mono hI) (image_subset_of_mem_function he.mem_function)
  have hYSize : Y ≋ μ := (image_cardEQ_of_injective he.mem_function he.injective hI).trans hISize
  have hBound y (hy : y ∈ Y) : card (g ‘ y) ∈ c ‘ j := by
    obtain ⟨t,ht,hty⟩ := mem_image_iff.mp hy
    have hh := hbSpec t (hI _ ht)
    rw [hConst t ht,value_eq_of_kpair_mem he.mem_function hty] at hh
    exact hh
  have hβκ : μ ∪ (c ‘ j) ∈ κ := by
    letI := hμ.1
    letI := hκ.1.1.of_mem (hcv j hj)
    rcases IsOrdinal.subset_or_supset (α := μ) (β := c ‘ j) with h | h
    · exact (union_eq_iff_left.mpr h).symm ▸ hcv j hj
    · exact (union_eq_iff_right.mpr h).symm ▸ hμκ
  let θ := hartogs (μ ∪ (c ‘ j))
  have hθκ : θ ∈ κ := hκ.hartogs_mem hβκ
  have hβθ : μ ∪ (c ‘ j) ⊆ θ := (hartogs_isOrdinal _).transitive _
    (ordinal_mem_hartogs (hκ.1.1.of_mem hβκ))
  have hμθ : μ ⊆ θ := subset_trans (subset_union_left _ _) hβθ
  have hcθ : c ‘ j ⊆ θ := subset_trans (subset_union_right _ _) hβθ
  have hωθ : (ω : V) ⊆ θ := subset_trans (hμ.1.transitive _ hωμ) hμθ
  have hFamily : (g “ Y) ≤# θ :=
    (hAC.range_cardLE (restrict_mem_function_of_subset hg (subset_trans hYX hX))).trans
      (hYSize.le.trans (cardLE_of_subset hμθ))
  have hEach : ∀ D ∈ (g “ Y), D ≤# θ := by
    intro D hD
    obtain ⟨y,hy,hyD⟩ := mem_image_iff.mp hD
    have hm := hBound y hy
    rw [value_eq_of_kpair_mem hg hyD] at hm
    exact (hAC.card_spec D).2.ge.trans (cardLE_of_subset
      (subset_trans ((hκ.1.1.of_mem (hcv j hj)).transitive _ hm) hcθ))
  have hu := hAC.sUnion_cardLE_of_bound (hartogs_isCardinal _) hωθ hFamily hEach
  have ht := (cardLT_iff_mem_of_isCardinal (hartogs_isCardinal _) hκ.1).mpr hθκ
  exact ⟨Y,hYX,hYSize,hu.trans ht.1,fun h ↦ ht.2 (h.trans hu)⟩

end LO.FirstOrder.SetTheory
