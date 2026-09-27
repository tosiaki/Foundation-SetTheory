module

public import Foundation.FirstOrder.SetTheory.RationalTreeChains
public import Foundation.FirstOrder.SetTheory.AronszajnTree

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsRationalLevelSystem.treeLevel_eq {F θ α : V} (h : IsRationalLevelSystem F θ)
    (hα : α ∈ θ) :
    treeLevel (inclusionOrder (⋃ˢ range F)) (⋃ˢ range F) α = F ‘ α := by
  apply mem_ext_iff.mpr
  intro f
  constructor
  · intro hf
    obtain ⟨hfT, hh⟩ := mem_treeLevel.mp hf
    rw [h.nodeHeight_eq hfT] at hh
    exact hh ▸ (h.union_node hfT).2.2.1
  · intro hf
    have hfT := h.mem_union_iff.mpr ⟨α, hα, hf⟩
    exact mem_treeLevel.mpr ⟨hfT, (h.nodeHeight_eq hfT).trans
      (domain_eq_of_mem_function ((h.level hα).2.2 f hf).1.2.1)⟩

theorem IsRationalLevelSystem.countable_treeLevels {F θ : V} (h : IsRationalLevelSystem F θ) :
    HasCountableTreeLevels (inclusionOrder (⋃ˢ range F)) (⋃ˢ range F) := by
  intro α
  by_cases hα : α ∈ θ
  · rw [h.treeLevel_eq hα]
    exact (h.level hα).1
  · apply cardLE_of_subset
    intro f hf
    obtain ⟨hfT, hh⟩ := mem_treeLevel.mp hf
    rw [h.nodeHeight_eq hfT] at hh
    exact (hα (hh ▸ (h.union_node hfT).2.1)).elim

theorem IsRationalLevelSystem.heightSpectrum_eq {F θ : V} (h : IsRationalLevelSystem F θ) :
    treeHeightSpectrum (inclusionOrder (⋃ˢ range F)) (⋃ˢ range F) = θ := by
  apply mem_ext_iff.mpr
  intro α
  constructor
  · intro hα
    obtain ⟨f, hf, rfl⟩ := mem_treeHeightSpectrum.mp hα
    rw [h.nodeHeight_eq hf]
    exact (h.union_node hf).2.1
  · intro hα
    obtain ⟨f, hf⟩ := (h.level hα).2.1
    have hfT := h.mem_union_iff.mpr ⟨α, hα, hf⟩
    refine mem_treeHeightSpectrum.mpr ⟨f, hfT, ?_⟩
    rw [h.nodeHeight_eq hfT, domain_eq_of_mem_function ((h.level hα).2.2 f hf).1.2.1]

theorem IsRationalLevelSystem.heightSup_eq {F θ : V} (h : IsRationalLevelSystem F θ)
    (hl : IsLimitOrdinal θ) :
    treePredecessorHeightSup (inclusionOrder (⋃ˢ range F)) (⋃ˢ range F) = θ := by
  rw [treePredecessorHeightSup, h.heightSpectrum_eq, hl.sUnion_eq]

theorem IsRationalLevelSystem.isAronszajnTree {F : V}
    (h : IsRationalLevelSystem F (hartogs (ω : V))) (hAC : HasChoice V) :
    IsAronszajnTree (inclusionOrder (⋃ˢ range F)) (⋃ˢ range F) := by
  have hκ := hartogs_isCardinal (ω : V)
  have hω : (ω : V) ∈ hartogs (ω : V) :=
    (hartogs_least_cardinal_above_of_isCardinal isCardinal_ω).2.1
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset hκ (hκ.1.transitive _ hω)
  exact ⟨h.isSetTree, h.heightSup_eq hl, h.countable_treeLevels,
    fun _ hC ↦ h.chains_countable hAC hC⟩

/-- ZFC proves the existence of an Aronszajn tree, independently of Suslin-tree existence. -/
theorem exists_aronszajnTree (hAC : HasChoice V) : ∃ R T : V, IsAronszajnTree R T := by
  obtain ⟨F, hF⟩ := exists_omegaOne_rationalLevelSystem hAC
  exact ⟨inclusionOrder (⋃ˢ range F), ⋃ˢ range F, hF.isAronszajnTree hAC⟩

end LO.FirstOrder.SetTheory
