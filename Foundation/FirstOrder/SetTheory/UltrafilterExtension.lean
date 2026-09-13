module

public import Foundation.FirstOrder.SetTheory.Ultrafilter
public import Foundation.FirstOrder.SetTheory.Zorn

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- All proper filters extending F form a subset of the double power set. -/
noncomputable def filterExtensions (F X : V) : V :=
  {G ∈ ℘ (℘ X) ; IsFilterOn G X ∧ F ⊆ G}

omit [V ⊧ₘ* 𝗭𝗙] in
lemma mem_filterExtensions {F X G : V} :
    G ∈ filterExtensions F X ↔ IsFilterOn G X ∧ F ⊆ G := by
  simp only [filterExtensions, mem_sep_iff, mem_power_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun A hA ↦ mem_power_iff.mpr (h.1.subset_space A hA), h⟩⟩

theorem exists_ultrafilter_extension [V ⊧ₘ* 𝗔𝗖] {F X : V} (hF : IsFilterOn F X) :
    ∃ U : V, IsUltrafilterOn U X ∧ F ⊆ U := by
  let P := filterExtensions F X
  have hFP : F ∈ P := mem_filterExtensions.mpr ⟨hF, subset_refl F⟩
  obtain ⟨U, hUP, hMax⟩ := zorn_of_choice (inclusionOrder_isPartialOrderOn P) (by
    intro K hK
    rcases eq_empty_or_isNonempty K with rfl | hNe
    · exact ⟨F, hFP, by simp⟩
    · have hEach : ∀ G ∈ K, IsFilterOn G X := fun G hG ↦ (mem_filterExtensions.mp (hK.1 G hG)).1
      have hChain : ∀ G ∈ K, ∀ H ∈ K, G ⊆ H ∨ H ⊆ G := by
        intro G hG H hH
        exact (hK.2 G hG H hH).elim
          (fun h ↦ Or.inl (mem_inclusionOrder.mp h).2.2)
          (fun h ↦ Or.inr (mem_inclusionOrder.mp h).2.2)
      have hUnion := IsFilterOn.sUnion_of_chain hNe hEach hChain
      obtain ⟨G, hG⟩ := hNe
      have hFG : F ⊆ G := (mem_filterExtensions.mp (hK.1 G hG)).2
      have hBound : ⋃ˢ K ∈ P := mem_filterExtensions.mpr
        ⟨hUnion, subset_trans hFG (subset_sUnion_of_mem hG)⟩
      exact ⟨⋃ˢ K, hBound, fun H hH ↦ mem_inclusionOrder.mpr
        ⟨hK.1 H hH, hBound, subset_sUnion_of_mem hH⟩⟩)
  have hU := mem_filterExtensions.mp hUP
  refine ⟨U, IsMaximalFilterOn.isUltrafilter ⟨hU.1, ?_⟩, hU.2⟩
  intro G hG hUG
  have hGP : G ∈ P := mem_filterExtensions.mpr ⟨hG, subset_trans hU.2 hUG⟩
  exact hMax G hGP (mem_inclusionOrder.mpr ⟨hUP, hGP, hUG⟩)

theorem exists_ultrafilter_of_finiteIntersectionProperty [V ⊧ₘ* 𝗔𝗖] {S X : V}
    (hX : IsNonempty X) (hS : ∀ A ∈ S, A ⊆ X) (hFIP : HasFiniteIntersectionProperty S) :
    ∃ U : V, IsUltrafilterOn U X ∧ S ⊆ U := by
  obtain ⟨U, hU, hSub⟩ := exists_ultrafilter_extension (generatedFilter_isFilterOn hX hS hFIP)
  exact ⟨U, hU, subset_trans (subset_generatedFilter hS) hSub⟩

end LO.FirstOrder.SetTheory
