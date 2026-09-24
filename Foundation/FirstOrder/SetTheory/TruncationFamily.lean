module

public import Foundation.FirstOrder.SetTheory.TruncatedFunctionCodes

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem exists_truncation_encoders (hAC : HasChoice V) {c μ κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hc : c ∈ κ ^ μ) (hs : SmallBasePowers κ μ) :
    ∃ E, ∀ i ∈ μ,
      (E ‘ i ∈ κ ^ ((c ‘ i ∪ {0}) ^ μ) ∧ Injective (E ‘ i)) ∧
      E ‘ i ∈ (card ((c ‘ i ∪ {0}) ^ μ)) ^ ((c ‘ i ∪ {0}) ^ μ) := by
  have hlim := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ
  have hv (i : V) (hi : i ∈ μ) : c ‘ i ∈ κ :=
    range_subset_of_mem_function hc _ (value_mem_range hc hi)
  have hsub (i : V) (hi : i ∈ μ) : c ‘ i ∪ {0} ⊆ succ (c ‘ i) := by
    intro x hx
    rcases mem_union_iff.mp hx with hx | hx
    · exact mem_succ_iff.mpr (Or.inr hx)
    · have he := mem_singleton_iff.mp hx
      subst x
      letI := hκ.1.of_mem (hv i hi)
      rcases IsOrdinal.mem_trichotomy (α := (0 : V)) (β := c ‘ i) with hm | he | hm
      · exact mem_succ_iff.mpr (Or.inr hm)
      · exact mem_succ_iff.mpr (Or.inl he)
      · simpa [zero_def] using hm
  have hp (i : V) (hi : i ∈ μ) : card ((c ‘ i ∪ {0}) ^ μ) ∈ κ := by
    have hsucc := hlim.succ_mem (hv i hi)
    have ho := hκ.1.of_mem hsucc
    have hb := hs (card (succ (c ‘ i))) (card_mem_of_mem_of_isCardinal hκ ho hsucc) (card_isCardinal_of_isOrdinal ho)
    have hle : (c ‘ i ∪ {0}) ^ μ ≤# (card (succ (c ‘ i))) ^ μ :=
      ((cardLE_of_subset (hsub i hi)).trans (card_cardEQ_of_isOrdinal ho).ge).function_base μ
    exact (cardLT_iff_mem_of_isCardinal (hAC.card_spec _).1 hκ).mp
      ⟨(hAC.card_spec _).2.le.trans (hle.trans hb.1),
        fun h ↦ hb.2 (h.trans ((hAC.card_spec _).2.le.trans hle))⟩
  obtain ⟨E, _, he⟩ := hAC.select_definable_relation μ (℘ ((κ ^ μ) ×ˢ κ))
    (fun i e ↦ e ∈ (card ((c ‘ i ∪ {0}) ^ μ)) ^ ((c ‘ i ∪ {0}) ^ μ) ∧ Injective e)
    (by definability) (by
      intro i hi
      obtain ⟨e, he, hinj⟩ := (hAC.card_spec ((c ‘ i ∪ {0}) ^ μ)).2.ge
      refine ⟨e, mem_power_iff.mpr (subset_trans (subset_prod_of_mem_function he)
        (prod_subset_prod_of_subset
          (function_subset_function_of_subset (subset_trans (hsub i hi) (hκ.1.transitive _ (hlim.succ_mem (hv i hi)))) μ)
          (hκ.1.transitive _ (hp i hi)))), he, hinj⟩)
  exact ⟨E, fun i hi ↦ ⟨⟨mem_function_of_mem_function_of_subset (he i hi).1
    (hκ.1.transitive _ (hp i hi)), (he i hi).2⟩, (he i hi).1⟩⟩

/-- Coding every truncation yields an almost-disjoint family as large as κ^μ. -/
theorem exists_truncation_family (hAC : HasChoice V) {c E μ κ : V}
    (hκ : IsOrdinal κ) (hμ : IsLimitOrdinal μ) (hc : IsCofinalFunction c μ κ)
    (hE : ∀ i ∈ μ, E ‘ i ∈ κ ^ ((c ‘ i ∪ {0}) ^ μ) ∧ Injective (E ‘ i)) :
    ∃ q, q ∈ (κ ^ μ) ^ (κ ^ μ) ∧ Injective q ∧ IsAlmostDisjointFamilyOn (range q) μ ∧
      ∀ f ∈ κ ^ μ, ∀ i ∈ μ, (q ‘ f) ‘ i = (E ‘ i) ‘ (truncatedFunction f (c ‘ i) μ) := by
  obtain ⟨q, hq, hval⟩ := hAC.select_definable_relation (κ ^ μ) (κ ^ μ)
    (fun f a ↦ ∀ i ∈ μ, a ‘ i = (E ‘ i) ‘ (truncatedFunction f (c ‘ i) μ)) (by definability) (by
      intro f _
      obtain ⟨a, ha, hs⟩ := graph_exists_mem_function_of_definableFunction μ κ
        (fun i ↦ (E ‘ i) ‘ (truncatedFunction f (c ‘ i) μ)) (by definability)
        (fun i hi ↦ range_subset_of_mem_function (hE i hi).1 _
          (value_mem_range (hE i hi).1 (truncatedFunction_mem _ _ _)))
      exact ⟨a, ha, fun i hi ↦ value_eq_of_kpair_mem ha ((hs i hi _).mpr rfl)⟩)
  have hqf (f : V) (hf : f ∈ κ ^ μ) : q ‘ f ∈ κ ^ μ :=
    range_subset_of_mem_function hq _ (value_mem_range hq hf)
  have had (f : V) (hf : f ∈ κ ^ μ) (g : V) (hg : g ∈ κ ^ μ) (hne : f ≠ g) :
      AreAlmostDisjointOn (q ‘ f) (q ‘ g) μ :=
    truncation_codes_almostDisjoint hμ.1 hκ hc hf hg hne (hqf f hf) (hqf g hg) hE (hval f hf) (hval g hg)
  have hinj : Injective q := by
    intro f g a hfa hga
    have hf := (mem_of_mem_functions hq hfa).1
    have hg := (mem_of_mem_functions hq hga).1
    by_contra hne
    obtain ⟨β, hβ, hh⟩ := (had f hf g hg hne).2.2.2
    apply hh (succ β) (hμ.succ_mem hβ) (mem_succ_self β)
    rw [value_eq_of_kpair_mem hq hfa, value_eq_of_kpair_mem hq hga]
  have hpre (a : V) (ha : a ∈ range q) : ∃ f ∈ κ ^ μ, a = q ‘ f := by
    obtain ⟨f, hfa⟩ := mem_range_iff.mp ha
    exact ⟨f, (mem_of_mem_functions hq hfa).1, (value_eq_of_kpair_mem hq hfa).symm⟩
  refine ⟨q, hq, hinj, ⟨hμ.1, ?_, ?_⟩, hval⟩
  · intro a ha
    exact mem_function_range_of_mem_function (range_subset_of_mem_function hq a ha)
  · intro a ha b hb hne
    obtain ⟨f, hf, rfl⟩ := hpre a ha
    obtain ⟨g, hg, rfl⟩ := hpre b hb
    exact had f hf g hg (fun he ↦ hne (he ▸ rfl))

end LO.FirstOrder.SetTheory
