module

public import Foundation.FirstOrder.SetTheory.SmallSubsetClubIntersection

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsClubInSmallSubsets.inter {C D X κ : V}
    (hC : IsClubInSmallSubsets C X κ) (hD : IsClubInSmallSubsets D X κ)
    (hAC : HasChoice V) (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ) :
    IsClubInSmallSubsets (C ∩ D) X κ := by
  let H : V := {C} ∪ {D}
  have hFin : IsFinite H := (IsFinite.singleton C).union (IsFinite.singleton D)
  have hSmall : H <# κ := ⟨hFin.cardLE_of_omega_subset (hκ.1.transitive _ hω),
    hFin.not_cardLE_of_omega_subset (hκ.1.transitive _ hω)⟩
  have hClubs : ∀ E ∈ H, IsClubInSmallSubsets E X κ := by
    intro E hE
    rcases mem_union_iff.mp hE with h | h
    · exact (mem_singleton_iff.mp h).symm ▸ hC
    · exact (mem_singleton_iff.mp h).symm ▸ hD
  have he : intersectionWithin (subsetsBelowCardinality X κ) H = C ∩ D := by
    apply mem_ext
    intro a
    constructor
    · intro ha
      have hh := (mem_intersectionWithin.mp ha).2
      exact mem_inter_iff.mpr ⟨hh C (mem_union_iff.mpr (Or.inl (by simp))),
        hh D (mem_union_iff.mpr (Or.inr (by simp)))⟩
    · intro ha
      obtain ⟨haC, haD⟩ := mem_inter_iff.mp ha
      refine mem_intersectionWithin.mpr ⟨hC.1.1 a haC, fun E hE ↦ ?_⟩
      rcases mem_union_iff.mp hE with h | h
      · exact (mem_singleton_iff.mp h).symm ▸ haC
      · exact (mem_singleton_iff.mp h).symm ▸ haD
  exact he ▸ smallSubsets_club_intersection hAC hκ hr hω hClubs hSmall

noncomputable def smallSubsetClubs (X κ : V) : V :=
  sep (℘ (subsetsBelowCardinality X κ)) (fun C ↦ IsClubInSmallSubsets C X κ) (by definability)

@[simp] theorem mem_smallSubsetClubs {C X κ : V} :
    C ∈ smallSubsetClubs X κ ↔ IsClubInSmallSubsets C X κ := by
  simp only [smallSubsetClubs, mem_sep_iff, mem_power_iff]
  exact ⟨And.right, fun h ↦ ⟨h.1.1, h⟩⟩

instance smallSubsetClubs.definable : ℒₛₑₜ-function₂[V] smallSubsetClubs := by
  have hd : ℒₛₑₜ-relation₃[V] (fun H X κ ↦ ∀ C, C ∈ H ↔ IsClubInSmallSubsets C X κ) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = smallSubsetClubs (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_smallSubsetClubs]

noncomputable def smallSubsetClubFilter (X κ : V) : V :=
  sep (℘ (subsetsBelowCardinality X κ))
    (fun A ↦ ∃ C, IsClubInSmallSubsets C X κ ∧ C ⊆ A) (by definability)

@[simp] theorem mem_smallSubsetClubFilter {A X κ : V} :
    A ∈ smallSubsetClubFilter X κ ↔ A ⊆ subsetsBelowCardinality X κ ∧
      ∃ C, IsClubInSmallSubsets C X κ ∧ C ⊆ A := by
  simp only [smallSubsetClubFilter, mem_sep_iff, mem_power_iff]

instance smallSubsetClubFilter.definable : ℒₛₑₜ-function₂[V] smallSubsetClubFilter := by
  have hd : ℒₛₑₜ-relation₃[V] (fun F X κ ↦ ∀ A, A ∈ F ↔
      A ⊆ subsetsBelowCardinality X κ ∧ ∃ C, IsClubInSmallSubsets C X κ ∧ C ⊆ A) := by definability
  apply hd.of_iff
  intro v
  change v 0 = smallSubsetClubFilter (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_smallSubsetClubFilter]

theorem IsClubInSmallSubsets.mem_clubFilter {C X κ : V} (hC : IsClubInSmallSubsets C X κ) :
    C ∈ smallSubsetClubFilter X κ := mem_smallSubsetClubFilter.mpr ⟨hC.1.1, C, hC, subset_refl C⟩

theorem smallSubsetClubFilter_least {F X κ : V} (hF : IsFilterOn F (subsetsBelowCardinality X κ))
    (hClubs : ∀ C, IsClubInSmallSubsets C X κ → C ∈ F) : smallSubsetClubFilter X κ ⊆ F := by
  intro A hA
  obtain ⟨hAP, C, hC, hCA⟩ := mem_smallSubsetClubFilter.mp hA
  exact hF.upward C (hClubs C hC) A hCA hAP

theorem smallSubsetClubFilter_isFilter (hAC : HasChoice V) {X κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ) :
    IsFilterOn (smallSubsetClubFilter X κ) (subsetsBelowCardinality X κ) := by
  constructor
  · intro A hA
    exact (mem_smallSubsetClubFilter.mp hA).1
  · exact (smallSubsets_club_self hAC hκ hr hω).mem_clubFilter
  · intro h
    obtain ⟨_, C, hC, hCE⟩ := mem_smallSubsetClubFilter.mp h
    obtain ⟨b, hb, _⟩ := hC.2.2 ∅ (smallSubsets_empty_mem hω hκ.1)
    exact not_mem_empty (hCE b hb)
  · intro A hA B hB
    obtain ⟨hAP, C, hC, hCA⟩ := mem_smallSubsetClubFilter.mp hA
    obtain ⟨_, D, hD, hDB⟩ := mem_smallSubsetClubFilter.mp hB
    exact mem_smallSubsetClubFilter.mpr ⟨fun a ha ↦ hAP a (mem_inter_iff.mp ha).1,
      C ∩ D, hC.inter hD hAC hκ hr hω, fun a ha ↦ mem_inter_iff.mpr
        ⟨hCA a (mem_inter_iff.mp ha).1, hDB a (mem_inter_iff.mp ha).2⟩⟩
  · intro A hA B hAB hBP
    obtain ⟨_, C, hC, hCA⟩ := mem_smallSubsetClubFilter.mp hA
    exact mem_smallSubsetClubFilter.mpr ⟨hBP, C, hC, subset_trans hCA hAB⟩

theorem smallSubsetClubs_finiteIntersectionProperty (hAC : HasChoice V) {X κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ) :
    HasFiniteIntersectionProperty (smallSubsetClubs X κ) := by
  intro H hH hFin hNe
  exact (smallSubsetClubFilter_isFilter hAC hκ hr hω).finiteIntersectionProperty H
    (fun C hC ↦ (mem_smallSubsetClubs.mp (hH C hC)).mem_clubFilter) hFin hNe

theorem smallSubsetClubFilter_eq_generatedFilter (hAC : HasChoice V) {X κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ) :
    smallSubsetClubFilter X κ = generatedFilter (smallSubsetClubs X κ) (subsetsBelowCardinality X κ) := by
  have hSub : ∀ C ∈ smallSubsetClubs X κ, C ⊆ subsetsBelowCardinality X κ :=
    fun C hC ↦ (mem_smallSubsetClubs.mp hC).1.1
  have hGen := generatedFilter_isFilterOn ⟨∅, smallSubsets_empty_mem hω hκ.1⟩ hSub
    (smallSubsetClubs_finiteIntersectionProperty hAC hκ hr hω)
  exact subset_antisymm (smallSubsetClubFilter_least hGen
    (fun C hC ↦ subset_generatedFilter hSub C (mem_smallSubsetClubs.mpr hC)))
    (generatedFilter_minimal (smallSubsetClubFilter_isFilter hAC hκ hr hω)
      (fun C hC ↦ (mem_smallSubsetClubs.mp hC).mem_clubFilter))

/-- No size assumption on X is needed. AC selects clubs and their extensions. -/
theorem smallSubsetClubFilter_isCardinalComplete (hAC : HasChoice V) {X κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ) :
    IsCardinalCompleteFilterOn (smallSubsetClubFilter X κ) (subsetsBelowCardinality X κ) κ := by
  refine ⟨smallSubsetClubFilter_isFilter hAC hκ hr hω, fun H hH hSmall ↦ ?_⟩
  let P := subsetsBelowCardinality X κ
  obtain ⟨g, hg, hChoice⟩ := hAC.select_definable_relation H (℘ P)
    (fun A C ↦ IsClubInSmallSubsets C X κ ∧ C ⊆ A) (by definability) (by
      intro A hA
      obtain ⟨_, C, hC, hCA⟩ := mem_smallSubsetClubFilter.mp (hH A hA)
      exact ⟨C, mem_power_iff.mpr hC.1.1, hC, hCA⟩)
  have hClubs : ∀ C ∈ range g, IsClubInSmallSubsets C X κ := by
    intro C hC
    obtain ⟨A, hAC⟩ := mem_range_iff.mp hC
    exact value_eq_of_kpair_mem hg hAC ▸ (hChoice A (mem_of_mem_functions hg hAC).1).1
  have hle := hAC.range_cardLE hg
  have hClub := smallSubsets_club_intersection hAC hκ hr hω hClubs
    (show range g <# κ from ⟨hle.trans hSmall.1, fun h ↦ hSmall.2 (h.trans hle)⟩)
  refine mem_smallSubsetClubFilter.mpr ⟨fun a ha ↦ (mem_intersectionWithin.mp ha).1,
    intersectionWithin P (range g), hClub, fun a ha ↦ ?_⟩
  obtain ⟨haP, hall⟩ := mem_intersectionWithin.mp ha
  exact mem_intersectionWithin.mpr ⟨haP, fun A hA ↦
    (hChoice A hA).2 a (hall _ (value_mem_range hg hA))⟩

theorem stationaryInSmallSubsets_iff_meets_clubFilter {S X κ : V}
    (hS : S ⊆ subsetsBelowCardinality X κ) : IsStationaryInSmallSubsets S X κ ↔
      ∀ A ∈ smallSubsetClubFilter X κ, IsNonempty (S ∩ A) := by
  constructor
  · intro hs A hA
    obtain ⟨_, C, hC, hCA⟩ := mem_smallSubsetClubFilter.mp hA
    obtain ⟨a, ha⟩ := hs.2 C hC
    exact ⟨a, mem_inter_iff.mpr ⟨(mem_inter_iff.mp ha).1, hCA a (mem_inter_iff.mp ha).2⟩⟩
  · intro h
    exact ⟨hS, fun C hC ↦ h C hC.mem_clubFilter⟩

end LO.FirstOrder.SetTheory
