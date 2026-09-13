module

public import Foundation.FirstOrder.SetTheory.BooleanUltrafilter
public import Foundation.FirstOrder.SetTheory.Zorn

@[expose] public section

namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- A set of proper filter extensions, bounded by the power set of B. -/
noncomputable def booleanFilterExtensions (F B j m c z o : V) : V :=
  sep (℘ B) (fun G ↦ IsBooleanFilterOn G B j m c z o ∧ F ⊆ G)
    (by unfold IsBooleanFilterOn booleanOrder booleanDifference; definability)

@[simp] theorem mem_booleanFilterExtensions {F B j m c z o G : V} :
    G ∈ booleanFilterExtensions F B j m c z o ↔ IsBooleanFilterOn G B j m c z o ∧ F ⊆ G := by
  simp only [booleanFilterExtensions, mem_sep_iff, mem_power_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1.1, h⟩⟩

instance booleanFilterExtensions.definable : Language.DefinableFunction ℒₛₑₜ
    (fun v : Fin 7 → V ↦ booleanFilterExtensions (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  have hd : Language.Definable ℒₛₑₜ (fun v : Fin 8 → V ↦ ∀ G,
      G ∈ v 0 ↔ IsBooleanFilterOn G (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) ∧ v 1 ⊆ G) := by
    unfold IsBooleanFilterOn booleanOrder booleanDifference
    definability
  apply hd.of_iff
  intro v
  change v 0 = booleanFilterExtensions (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) ↔ _
  simp only [mem_ext_iff, mem_booleanFilterExtensions]

variable [V ⊧ₘ* 𝗭𝗙] [V ⊧ₘ* 𝗔𝗖]

namespace IsBooleanAlgebraOn
variable {B j m c z o : V} (h : IsBooleanAlgebraOn B j m c z o)
include h

/-- Zorn's lemma applied to the set of all proper extensions of F. -/
theorem exists_booleanUltrafilter_extension {F : V} (hF : IsBooleanFilterOn F B j m c z o) :
    ∃ U : V, IsBooleanUltrafilterOn U B j m c z o ∧ F ⊆ U := by
  let P := booleanFilterExtensions F B j m c z o
  have hFP : F ∈ P := mem_booleanFilterExtensions.mpr ⟨hF, subset_refl F⟩
  obtain ⟨U, hUP, hMax⟩ := zorn_of_choice (inclusionOrder_isPartialOrderOn P) (by
    intro K hK
    rcases eq_empty_or_isNonempty K with rfl | hNe
    · exact ⟨F, hFP, by simp⟩
    · have hEach : ∀ G ∈ K, IsBooleanFilterOn G B j m c z o :=
        fun G hG ↦ (mem_booleanFilterExtensions.mp (hK.1 G hG)).1
      have hChain : ∀ G ∈ K, ∀ H ∈ K, G ⊆ H ∨ H ⊆ G := by
        intro G hG H hH
        exact (hK.2 G hG H hH).elim
          (fun h ↦ Or.inl (mem_inclusionOrder.mp h).2.2)
          (fun h ↦ Or.inr (mem_inclusionOrder.mp h).2.2)
      have hUnion := IsBooleanFilterOn.sUnion_of_chain hNe hEach hChain
      obtain ⟨G, hG⟩ := hNe
      have hFG := (mem_booleanFilterExtensions.mp (hK.1 G hG)).2
      have hBound : ⋃ˢ K ∈ P := mem_booleanFilterExtensions.mpr
        ⟨hUnion, subset_trans hFG (subset_sUnion_of_mem hG)⟩
      exact ⟨⋃ˢ K, hBound, fun H hH ↦ mem_inclusionOrder.mpr
        ⟨hK.1 H hH, hBound, subset_sUnion_of_mem hH⟩⟩)
  have hU := mem_booleanFilterExtensions.mp hUP
  refine ⟨U, h.maximalBooleanFilter_isUltrafilter ⟨hU.1, ?_⟩, hU.2⟩
  intro G hG hUG
  have hGP : G ∈ P := mem_booleanFilterExtensions.mpr ⟨hG, subset_trans hU.2 hUG⟩
  exact hMax G hGP (mem_inclusionOrder.mpr ⟨hUP, hGP, hUG⟩)

/-- The ideal extension theorem follows by duality from the same Zorn argument. -/
theorem exists_primeBooleanIdeal_extension {I : V} (hI : IsBooleanIdealOn I B j m c z o) :
    ∃ P : V, IsPrimeBooleanIdealOn P B j m c z o ∧ I ⊆ P := by
  obtain ⟨P, hP, hIP⟩ := h.dual.exists_booleanUltrafilter_extension (h.ideal_iff_dual_filter.mp hI)
  exact ⟨P, h.primeIdeal_iff_dual_ultrafilter.mpr hP, hIP⟩

theorem exists_booleanUltrafilter_of_fip {S : V} (hS : HasBooleanFIP S B m c z) :
    ∃ U : V, IsBooleanUltrafilterOn U B j m c z o ∧ S ⊆ U := by
  obtain ⟨U, hU, hSub⟩ := h.exists_booleanUltrafilter_extension (h.generatedBooleanFilter_isFilter hS)
  exact ⟨U, hU, subset_trans (h.subset_generatedBooleanFilter hS.1) hSub⟩

end IsBooleanAlgebraOn
end LO.FirstOrder.SetTheory
