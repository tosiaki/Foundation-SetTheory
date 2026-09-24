module

public import Foundation.FirstOrder.SetTheory.SmallSubsetStationaryProjection
public import Foundation.FirstOrder.SetTheory.SmallSubsetClubBasis

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The projection of a club contains a club. The projection itself need not
be closed: we use the closure club of a monotone finite club map restricted to Y. -/
theorem IsClubInSmallSubsets.projection_contains_club (hAC : HasChoice V) {C X Y κ : V}
    (hC : IsClubInSmallSubsets C X κ) (hκ : IsCardinal κ) (hr : IsRegular κ)
    (hω : (ω : V) ∈ κ) (hYX : Y ⊆ X) :
    ∃ D, IsClubInSmallSubsets D Y κ ∧ D ⊆ smallSubsetProjection C Y κ := by
  obtain ⟨f, hf, hCover, hMono⟩ := hC.exists_monotone_finite_map hAC hκ hr hω
  have hVal (s : V) (hs : s ∈ finiteSubsets Y) :
      (f ‘ s) ∩ Y ∈ subsetsBelowCardinality Y κ := by
    exact hAC.inter_mem_subsetsBelowCardinality hκ (hC.1.1 _
      (range_subset_of_mem_function hf _ (value_mem_range hf (finiteSubsets_mono hYX s hs))))
  obtain ⟨g, hg, hgg⟩ := graph_exists_mem_function_of_definableFunction
    (finiteSubsets Y) (subsetsBelowCardinality Y κ) (fun s ↦ (f ‘ s) ∩ Y)
    (by definability) hVal
  have hgv (s : V) (hs : s ∈ finiteSubsets Y) : g ‘ s = (f ‘ s) ∩ Y :=
    value_eq_of_kpair_mem hg ((hgg s hs _).mpr rfl)
  refine ⟨finiteSubsetFunctionClosedSets g Y κ,
    finiteSubsetFunctionClosedSets_club hAC hκ hr hω hg, ?_⟩
  intro b hb
  obtain ⟨hbP, hbClosed⟩ := mem_finiteSubsetFunctionClosedSets.mp hb
  have hbY := (mem_subsetsBelowCardinality.mp hbP).1
  have hbX : b ⊆ X := subset_trans hbY hYX
  let H := image f (finiteSubsets b)
  have hHC : H ⊆ C := image_subset_of_mem_function hf
  have hImage (s : V) (hs : s ∈ finiteSubsets b) : f ‘ s ∈ H := by
    obtain ⟨a, _, hsa⟩ := exists_of_mem_function hf s (finiteSubsets_mono hbX s hs)
    exact (value_eq_of_kpair_mem hf hsa).symm ▸ mem_image_iff.mpr ⟨s, hs, hsa⟩
  have hDir : IsInclusionDirected H := by
    refine ⟨⟨f ‘ ∅, hImage ∅ (mem_finiteSubsets.mpr
      ⟨empty_subset b, IsFinite.of_mem_ω zero_mem_ω⟩)⟩, fun a ha c hc ↦ ?_⟩
    obtain ⟨s, hs, hsa⟩ := mem_image_iff.mp ha
    obtain ⟨t, ht, htc⟩ := mem_image_iff.mp hc
    have hs' := mem_finiteSubsets.mp hs
    have ht' := mem_finiteSubsets.mp ht
    have hst : s ∪ t ∈ finiteSubsets b := mem_finiteSubsets.mpr
      ⟨fun x hx ↦ (mem_union_iff.mp hx).elim (hs'.1 x) (ht'.1 x), hs'.2.union ht'.2⟩
    refine ⟨f ‘ (s ∪ t), hImage _ hst, ?_, ?_⟩
    · exact value_eq_of_kpair_mem hf hsa ▸ hMono s (finiteSubsets_mono hbX s hs)
        _ (finiteSubsets_mono hbX _ hst) (subset_union_left _ _)
    · exact value_eq_of_kpair_mem hf htc ▸ hMono t (finiteSubsets_mono hbX t ht)
        _ (finiteSubsets_mono hbX _ hst) (subset_union_right _ _)
  have hSmallFin := hAC.finiteSubsets_cardLT hκ hω
    ((hAC.mem_subsetsBelowCardinality_iff hκ).mp hbP).2
  have hle := hAC.image_cardLE_of_subset hf (finiteSubsets_mono hbX)
  have hSmall : H <# κ := ⟨hle.trans hSmallFin.1, fun h ↦ hSmallFin.2 (h.trans hle)⟩
  have hUnionC := hC.1.sUnion_mem_of_directed hAC hκ hDir hHC hSmall
  have hEq : (⋃ˢ H) ∩ Y = b := by
    apply subset_antisymm
    · intro x hx
      obtain ⟨hxU, hxY⟩ := mem_inter_iff.mp hx
      obtain ⟨a, ha, hxa⟩ := mem_sUnion_iff.mp hxU
      obtain ⟨s, hs, hsa⟩ := mem_image_iff.mp ha
      have hxF : x ∈ (f ‘ s) ∩ Y := mem_inter_iff.mpr
        ⟨(value_eq_of_kpair_mem hf hsa).symm ▸ hxa, hxY⟩
      exact hbClosed s hs x ((hgv s (finiteSubsets_mono hbY s hs)).symm ▸ hxF)
    · intro x hx
      have hs : ({x} : V) ∈ finiteSubsets b := mem_finiteSubsets.mpr
        ⟨fun y hy ↦ (mem_singleton_iff.mp hy).symm ▸ hx, IsFinite.singleton x⟩
      exact mem_inter_iff.mpr ⟨mem_sUnion_iff.mpr ⟨f ‘ {x}, hImage _ hs,
        hCover _ (finiteSubsets_mono hbX _ hs) x (by simp)⟩, hbY x hx⟩
  exact mem_smallSubsetProjection.mpr ⟨hbP, ⋃ˢ H, hUnionC, hEq.symm⟩

/-- Stationary sets lift along intersection with a subset of the ambient set. -/
theorem IsStationaryInSmallSubsets.lift (hAC : HasChoice V) {S X Y κ : V}
    (hS : IsStationaryInSmallSubsets S Y κ) (hκ : IsCardinal κ) (hr : IsRegular κ)
    (hω : (ω : V) ∈ κ) (hYX : Y ⊆ X) :
    IsStationaryInSmallSubsets (smallSubsetClubLift S X Y κ) X κ := by
  refine ⟨fun a ha ↦ (mem_smallSubsetClubLift.mp ha).1, fun C hC ↦ ?_⟩
  obtain ⟨D, hD, hDC⟩ := hC.projection_contains_club hAC hκ hr hω hYX
  obtain ⟨b, hb⟩ := hS.2 D hD
  obtain ⟨hbS, hbD⟩ := mem_inter_iff.mp hb
  obtain ⟨_, a, haC, hba⟩ := mem_smallSubsetProjection.mp (hDC b hbD)
  exact ⟨a, mem_inter_iff.mpr
    ⟨mem_smallSubsetClubLift.mpr ⟨hC.1.1 a haC, hba ▸ hbS⟩, haC⟩⟩

end LO.FirstOrder.SetTheory
