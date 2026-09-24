module

public import Foundation.FirstOrder.SetTheory.FiniteSubsetFunctionClub
public import Foundation.FirstOrder.SetTheory.SmallSubsetDirectedClosure

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A monotone assignment of club members, each covering its finite input,
generates a closure club contained in the original club. -/
theorem closedSets_subset_of_monotone_club_map (hAC : HasChoice V) {f C X κ : V}
    (hκ : IsCardinal κ) (hω : (ω : V) ∈ κ) (hC : IsClosedInSmallSubsets C X κ)
    (hf : f ∈ C ^ (finiteSubsets X))
    (hCover : ∀ s ∈ finiteSubsets X, s ⊆ f ‘ s)
    (hMono : ∀ s ∈ finiteSubsets X, ∀ t ∈ finiteSubsets X, s ⊆ t → f ‘ s ⊆ f ‘ t) :
    finiteSubsetFunctionClosedSets f X κ ⊆ C := by
  intro a ha
  obtain ⟨haP, haClosed⟩ := mem_finiteSubsetFunctionClosedSets.mp ha
  have haX := (mem_subsetsBelowCardinality.mp haP).1
  let H := image f (finiteSubsets a)
  have hHC : H ⊆ C := image_subset_of_mem_function hf
  have hImage (s : V) (hs : s ∈ finiteSubsets a) : f ‘ s ∈ H := by
    obtain ⟨b, _, hsb⟩ := exists_of_mem_function hf s (finiteSubsets_mono haX s hs)
    exact (value_eq_of_kpair_mem hf hsb).symm ▸ mem_image_iff.mpr ⟨s, hs, hsb⟩
  have hDir : IsInclusionDirected H := by
    refine ⟨⟨f ‘ ∅, hImage ∅ (mem_finiteSubsets.mpr
      ⟨empty_subset a, IsFinite.of_mem_ω zero_mem_ω⟩)⟩, fun b hb c hc ↦ ?_⟩
    obtain ⟨s, hs, hsb⟩ := mem_image_iff.mp hb
    obtain ⟨t, ht, htc⟩ := mem_image_iff.mp hc
    have hs' := mem_finiteSubsets.mp hs
    have ht' := mem_finiteSubsets.mp ht
    have hst : s ∪ t ∈ finiteSubsets a := mem_finiteSubsets.mpr
      ⟨fun x hx ↦ (mem_union_iff.mp hx).elim (hs'.1 x) (ht'.1 x), hs'.2.union ht'.2⟩
    refine ⟨f ‘ (s ∪ t), hImage _ hst, ?_, ?_⟩
    · exact value_eq_of_kpair_mem hf hsb ▸ hMono s (finiteSubsets_mono haX s hs)
        _ (finiteSubsets_mono haX _ hst) (subset_union_left _ _)
    · exact value_eq_of_kpair_mem hf htc ▸ hMono t (finiteSubsets_mono haX t ht)
        _ (finiteSubsets_mono haX _ hst) (subset_union_right _ _)
  have hSmallFin := hAC.finiteSubsets_cardLT hκ hω
    ((hAC.mem_subsetsBelowCardinality_iff hκ).mp haP).2
  have hle := hAC.image_cardLE_of_subset hf (finiteSubsets_mono haX)
  have hSmall : H <# κ := ⟨hle.trans hSmallFin.1, fun h ↦ hSmallFin.2 (h.trans hle)⟩
  have hEq : ⋃ˢ H = a := by
    apply subset_antisymm
    · intro x hx
      obtain ⟨b, hb, hxb⟩ := mem_sUnion_iff.mp hx
      obtain ⟨s, hs, hsb⟩ := mem_image_iff.mp hb
      exact haClosed s hs x ((value_eq_of_kpair_mem hf hsb).symm ▸ hxb)
    · intro x hx
      have hs : ({x} : V) ∈ finiteSubsets a := mem_finiteSubsets.mpr
        ⟨fun y hy ↦ (mem_singleton_iff.mp hy).symm ▸ hx, IsFinite.singleton x⟩
      exact mem_sUnion_iff.mpr ⟨f ‘ {x}, hImage _ hs,
        hCover _ (finiteSubsets_mono haX _ hs) x (by simp)⟩
  exact hEq ▸ hC.sUnion_mem_of_directed hAC hκ hDir hHC hSmall

end LO.FirstOrder.SetTheory
