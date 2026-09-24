module

public import Foundation.FirstOrder.SetTheory.SmallSubsetClubFilter

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

noncomputable def smallSubsetProjection (S Y κ : V) : V :=
  sep (subsetsBelowCardinality Y κ) (fun b ↦ ∃ a ∈ S, b = a ∩ Y) (by definability)

@[simp] theorem mem_smallSubsetProjection {b S Y κ : V} :
    b ∈ smallSubsetProjection S Y κ ↔
      b ∈ subsetsBelowCardinality Y κ ∧ ∃ a ∈ S, b = a ∩ Y := mem_sep_iff

instance smallSubsetProjection.definable : ℒₛₑₜ-function₃[V] smallSubsetProjection := by
  have hd : ℒₛₑₜ-relation₄[V] (fun T S Y κ ↦ ∀ b, b ∈ T ↔
      b ∈ subsetsBelowCardinality Y κ ∧ ∃ a ∈ S, b = a ∩ Y) := by definability
  apply hd.of_iff
  intro v
  change v 0 = smallSubsetProjection (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_smallSubsetProjection]

/-- Inverse image under intersection with Y, relative to P_κ(X). -/
noncomputable def smallSubsetClubLift (C X Y κ : V) : V :=
  sep (subsetsBelowCardinality X κ) (fun a ↦ a ∩ Y ∈ C) (by definability)

@[simp] theorem mem_smallSubsetClubLift {a C X Y κ : V} :
    a ∈ smallSubsetClubLift C X Y κ ↔ a ∈ subsetsBelowCardinality X κ ∧ a ∩ Y ∈ C := mem_sep_iff

instance smallSubsetClubLift.definable : ℒₛₑₜ-function₄[V] smallSubsetClubLift := by
  have hd : ℒₛₑₜ-relation₅[V] (fun D C X Y κ ↦ ∀ a, a ∈ D ↔
      a ∈ subsetsBelowCardinality X κ ∧ a ∩ Y ∈ C) := by definability
  apply hd.of_iff
  intro v
  change v 0 = smallSubsetClubLift (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, mem_smallSubsetClubLift]

theorem HasChoice.inter_mem_subsetsBelowCardinality (hAC : HasChoice V) {a X Y κ : V}
    (hκ : IsCardinal κ) (ha : a ∈ subsetsBelowCardinality X κ) :
    a ∩ Y ∈ subsetsBelowCardinality Y κ := by
  have hs := ((hAC.mem_subsetsBelowCardinality_iff hκ).mp ha).2
  have hle : a ∩ Y ≤# a := cardLE_of_subset (fun x hx ↦ (mem_inter_iff.mp hx).1)
  exact (hAC.mem_subsetsBelowCardinality_iff hκ).mpr
    ⟨fun x hx ↦ (mem_inter_iff.mp hx).2, hle.trans hs.1, fun h ↦ hs.2 (h.trans hle)⟩

theorem smallSubsetClubLift_closed (hAC : HasChoice V) {C X Y κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hC : IsClosedInSmallSubsets C Y κ) :
    IsClosedInSmallSubsets (smallSubsetClubLift C X Y κ) X κ := by
  refine ⟨fun a ha ↦ (mem_smallSubsetClubLift.mp ha).1, fun α hα hn f hf ↦ ?_⟩
  have hfP : IsSubsetIncreasingFunction f α (subsetsBelowCardinality X κ) :=
    ⟨mem_function_of_mem_function_of_subset hf.1 (fun a ha ↦ (mem_smallSubsetClubLift.mp ha).1), hf.2⟩
  have hSmall := (smallSubsets_club_self hAC hκ hr hω).1.2 α hα hn f hfP
  have hVal (i : V) (hi : i ∈ α) : (f ‘ i) ∩ Y ∈ C :=
    (mem_smallSubsetClubLift.mp (range_subset_of_mem_function hf.1 _ (value_mem_range hf.1 hi))).2
  obtain ⟨g, hg, hgg⟩ := graph_exists_mem_function_of_definableFunction α C
    (fun i ↦ (f ‘ i) ∩ Y) (by definability) hVal
  have hgv (i : V) (hi : i ∈ α) : g ‘ i = (f ‘ i) ∩ Y :=
    value_eq_of_kpair_mem hg ((hgg i hi _).mpr rfl)
  have hgInc : IsSubsetIncreasingFunction g α C := by
    refine ⟨hg, fun i hi j hj hij ↦ ?_⟩
    rw [hgv i hi, hgv j hj]
    intro x hx
    exact mem_inter_iff.mpr ⟨hf.2 i hi j hj hij x (mem_inter_iff.mp hx).1, (mem_inter_iff.mp hx).2⟩
  have hEq : ⋃ˢ range g = (⋃ˢ range f) ∩ Y := by
    apply mem_ext
    intro x
    constructor
    · intro hx
      obtain ⟨b, hb, hxb⟩ := mem_sUnion_iff.mp hx
      obtain ⟨i, hib⟩ := mem_range_iff.mp hb
      have hi := (mem_of_mem_functions hg hib).1
      have he := (value_eq_of_kpair_mem hg hib).symm.trans (hgv i hi)
      obtain ⟨hxf, hxY⟩ := mem_inter_iff.mp (he ▸ hxb)
      exact mem_inter_iff.mpr ⟨mem_sUnion_iff.mpr ⟨f ‘ i, value_mem_range hf.1 hi, hxf⟩, hxY⟩
    · intro hx
      obtain ⟨hxU, hxY⟩ := mem_inter_iff.mp hx
      obtain ⟨b, hb, hxb⟩ := mem_sUnion_iff.mp hxU
      obtain ⟨i, hib⟩ := mem_range_iff.mp hb
      have hi := (mem_of_mem_functions hf.1 hib).1
      exact mem_sUnion_iff.mpr ⟨g ‘ i, value_mem_range hg hi,
        (hgv i hi).symm ▸ mem_inter_iff.mpr ⟨(value_eq_of_kpair_mem hf.1 hib).symm ▸ hxb, hxY⟩⟩
  exact mem_smallSubsetClubLift.mpr ⟨hSmall, hEq ▸ hC.2 α hα hn g hgInc⟩

/-- Extend a ∩ Y to b in C, then a ∪ b is an extension of a in the lift. -/
theorem smallSubsetClubLift_unbounded (hAC : HasChoice V) {C X Y κ : V}
    (hκ : IsCardinal κ) (hω : (ω : V) ∈ κ) (hYX : Y ⊆ X)
    (hC : IsUnboundedInSmallSubsets C Y κ) :
    IsUnboundedInSmallSubsets (smallSubsetClubLift C X Y κ) X κ := by
  refine ⟨fun a ha ↦ (mem_smallSubsetClubLift.mp ha).1, fun a ha ↦ ?_⟩
  obtain ⟨b, hb, hab⟩ := hC.2 (a ∩ Y) (hAC.inter_mem_subsetsBelowCardinality hκ ha)
  have has := (hAC.mem_subsetsBelowCardinality_iff hκ).mp ha
  have hbs := (hAC.mem_subsetsBelowCardinality_iff hκ).mp (hC.1 b hb)
  have hUnion : a ∪ b ∈ subsetsBelowCardinality X κ :=
    (hAC.mem_subsetsBelowCardinality_iff hκ).mpr
      ⟨fun x hx ↦ (mem_union_iff.mp hx).elim (has.1 x) (fun h ↦ hYX x (hbs.1 x h)),
        hAC.union_cardLT (hκ.1.transitive _ hω) has.2 hbs.2⟩
  have hEq : (a ∪ b) ∩ Y = b := by
    apply mem_ext
    intro x
    constructor
    · intro hx
      obtain ⟨hxU, hxY⟩ := mem_inter_iff.mp hx
      exact (mem_union_iff.mp hxU).elim (fun h ↦ hab x (mem_inter_iff.mpr ⟨h,hxY⟩)) id
    · intro hx
      exact mem_inter_iff.mpr ⟨mem_union_iff.mpr (Or.inr hx), hbs.1 x hx⟩
  exact ⟨a ∪ b, mem_smallSubsetClubLift.mpr ⟨hUnion, hEq.symm ▸ hb⟩, subset_union_left _ _⟩

theorem smallSubsetClubLift_club (hAC : HasChoice V) {C X Y κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ) (hYX : Y ⊆ X)
    (hC : IsClubInSmallSubsets C Y κ) :
    IsClubInSmallSubsets (smallSubsetClubLift C X Y κ) X κ :=
  ⟨smallSubsetClubLift_closed hAC hκ hr hω hC.1,
    smallSubsetClubLift_unbounded hAC hκ hω hYX hC.2⟩

theorem IsStationaryInSmallSubsets.projection (hAC : HasChoice V) {S X Y κ : V}
    (hS : IsStationaryInSmallSubsets S X κ) (hκ : IsCardinal κ) (hr : IsRegular κ)
    (hω : (ω : V) ∈ κ) (hYX : Y ⊆ X) :
    IsStationaryInSmallSubsets (smallSubsetProjection S Y κ) Y κ := by
  refine ⟨fun b hb ↦ (mem_smallSubsetProjection.mp hb).1, fun C hC ↦ ?_⟩
  obtain ⟨a, ha⟩ := hS.2 _ (smallSubsetClubLift_club hAC hκ hr hω hYX hC)
  obtain ⟨haS, haLift⟩ := mem_inter_iff.mp ha
  exact ⟨a ∩ Y, mem_inter_iff.mpr
    ⟨mem_smallSubsetProjection.mpr ⟨hAC.inter_mem_subsetsBelowCardinality hκ (hS.1 a haS), a, haS, rfl⟩,
      (mem_smallSubsetClubLift.mp haLift).2⟩⟩

end LO.FirstOrder.SetTheory
