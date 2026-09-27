module

public import Foundation.FirstOrder.SetTheory.TreeConeComparison
public import Foundation.FirstOrder.SetTheory.FiniteSubsetTransport

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Any kappa-sized cone has nodes above any prescribed ordinal code. -/
theorem exists_largeCone_above_code {R T H κ e x δ : V}
    (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ) (he : e ∈ κ ^ T) (hi : Injective e)
    (hH : H ⊆ T) (hc : κ ≤# treeConeWithin R H x) (hδ : δ ∈ κ) :
    ∃ a ∈ treeConeWithin R H x, δ ∈ e ‘ a := by
  let C := treeConeWithin R H x
  have hCT : C ⊆ T := fun a ha ↦ hH a (mem_treeConeWithin.mp ha).1
  have hIm := image_cardEQ_of_injective he hi hCT
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hω
  have hs := hl.succ_mem hδ
  by_contra hn
  have hSub : (e “ C) ⊆ succ δ := by
    intro b hb
    obtain ⟨a, ha, hab⟩ := mem_image_iff.mp hb
    have hbκ := (mem_of_mem_functions he hab).2
    letI := hκ.1.of_mem hbκ
    letI := hκ.1.of_mem hδ
    rcases IsOrdinal.mem_trichotomy b δ with hh | hh | hh
    · exact mem_succ_iff.mpr (Or.inr hh)
    · exact mem_succ_iff.mpr (Or.inl hh)
    · exact (hn ⟨a, ha, (value_eq_of_kpair_mem he hab).symm ▸ hh⟩).elim
  exact hκ.2 (succ δ) hs ⟨cardLE_of_subset (hκ.1.transitive _ hs),
    hc.trans (hIm.ge.trans (cardLE_of_subset hSub))⟩

noncomputable def treeConeAgreementPairs (R T e : V) : V :=
  {s ∈ subsetsOfCardinality T 2;
    ∃ x ∈ s, ∃ y ∈ s, e ‘ x ∈ e ‘ y ∧ TreeConeLT R T e x y}

instance treeConeAgreementPairs.definable : ℒₛₑₜ-function₃[V] treeConeAgreementPairs := by
  have hd : ℒₛₑₜ-relation₄[V] (fun P R T e ↦ ∀ s, s ∈ P ↔ s ∈ subsetsOfCardinality T 2 ∧
    ∃ x ∈ s, ∃ y ∈ s, e ‘ x ∈ e ‘ y ∧ TreeConeLT R T e x y) := by definability
  apply hd.of_iff
  intro v
  change v 0 = treeConeAgreementPairs (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, treeConeAgreementPairs, mem_sep_iff]

theorem pair_mem_treeConeAgreementPairs {R T e κ x y : V}
    (hκ : IsOrdinal κ) (he : e ∈ κ ^ T) (hx : x ∈ T) (hy : y ∈ T)
    (hxy : e ‘ x ∈ e ‘ y) :
    insert x ({y} : V) ∈ treeConeAgreementPairs R T e ↔ TreeConeLT R T e x y := by
  have hn : x ≠ y := by intro hh; subst y; exact mem_irrefl _ hxy
  have hyκ := range_subset_of_mem_function he _ (value_mem_range he hy)
  constructor
  · intro hh
    obtain ⟨_, a, ha, b, hb, hab, hlex⟩ := mem_sep_iff.mp hh
    simp only [mem_insert, mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (mem_irrefl _ hab).elim
    · exact hlex
    · exact (mem_irrefl _ ((hκ.of_mem hyκ).transitive _ hxy _ hab)).elim
    · exact (mem_irrefl _ hab).elim
  · intro hh
    exact mem_sep_iff.mpr ⟨pair_mem_subsetsOfCardinality_two hx hy hn,
      x, by simp, y, by simp, hxy, hh⟩

/-- Two incomparable large cones force both colors on H. -/
theorem treeConeAgreementPairs_splits {R T H κ e x y : V}
    (hT : IsSetTree R T) (hAC : HasChoice V) (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ)
    (he : e ∈ κ ^ T) (hi : Injective e) (hH : H ⊆ T)
    (hx : x ∈ largeTreeCones R T H κ) (hy : y ∈ largeTreeCones R T H κ)
    (hxy : ⟨x,y⟩ₖ ∉ R) (hyx : ⟨y,x⟩ₖ ∉ R) :
    (∃ p ∈ subsetsOfCardinality H 2, p ∈ treeConeAgreementPairs R T e) ∧
    (∃ p ∈ subsetsOfCardinality H 2, p ∉ treeConeAgreementPairs R T e) := by
  have hOriented : ∀ u v, u ∈ largeTreeCones R T H κ → v ∈ largeTreeCones R T H κ →
      TreeConeLT R T e u v →
      (∃ p ∈ subsetsOfCardinality H 2, p ∈ treeConeAgreementPairs R T e) ∧
      (∃ p ∈ subsetsOfCardinality H 2, p ∉ treeConeAgreementPairs R T e) := by
    intro u v hu hv hlt
    obtain ⟨huT, huc⟩ := mem_largeTreeCones.mp hu
    obtain ⟨hvT, hvc⟩ := mem_largeTreeCones.mp hv
    obtain ⟨a, ha, _⟩ := exists_largeCone_above_code hκ hω he hi hH huc (hω _ zero_mem_ω)
    have ha' := mem_treeConeWithin.mp ha
    have haT := hH a ha'.1
    have haκ := range_subset_of_mem_function he _ (value_mem_range he haT)
    obtain ⟨b, hb, hab⟩ := exists_largeCone_above_code hκ hω he hi hH hvc haκ
    have hb' := mem_treeConeWithin.mp hb
    have hbT := hH b hb'.1
    have hbκ := range_subset_of_mem_function he _ (value_mem_range he hbT)
    obtain ⟨c, hc, hbc⟩ := exists_largeCone_above_code hκ hω he hi hH huc hbκ
    have hc' := mem_treeConeWithin.mp hc
    have hcT := hH c hc'.1
    have hneab : a ≠ b := by intro hh; subst b; exact mem_irrefl _ hab
    have hnebc : b ≠ c := by intro hh; subst c; exact mem_irrefl _ hbc
    have hlexab := hlt.extend hT huT hvT haT hbT ha'.2 hb'.2
    have hlexcb := hlt.extend hT huT hvT hcT hbT hc'.2 hb'.2
    refine ⟨⟨insert a ({b} : V), pair_mem_subsetsOfCardinality_two ha'.1 hb'.1 hneab,
      (pair_mem_treeConeAgreementPairs hκ.1 he haT hbT hab).mpr hlexab⟩,
      ⟨insert b ({c} : V), pair_mem_subsetsOfCardinality_two hb'.1 hc'.1 hnebc, ?_⟩⟩
    intro hp
    exact hlexcb.asymm hT hκ.1 he hcT hbT
      ((pair_mem_treeConeAgreementPairs hκ.1 he hbT hcT hbc).mp hp)
  rcases hT.coneLT_or_coneLT hAC hκ.1 he hi (mem_largeTreeCones.mp hx).1
      (mem_largeTreeCones.mp hy).1 hxy hyx with hl | hl
  · exact hOriented x y hx hy hl
  · exact hOriented y x hy hx hl

end LO.FirstOrder.SetTheory
