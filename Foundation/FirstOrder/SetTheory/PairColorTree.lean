module

public import Foundation.FirstOrder.SetTheory.PairColorProfiles
public import Foundation.FirstOrder.SetTheory.PrefixClosedFunctionTrees
public import Foundation.FirstOrder.SetTheory.WeaklyCompactTreeReduction

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem pairColorNodes_prefixClosed {c C κ : V} (hκ : IsOrdinal κ) :
    IsPrefixClosedFunctionFamily (pairColorNodes c C κ) C := by
  intro f hf
  have hn := pairColorNode_spec hκ hf
  exact ⟨hκ.of_mem hn.1, (mem_pairColorLevel.mp hn.2).1,
    fun α hα ↦ pairColorNode_restrict hκ hf hα⟩

theorem pairColorNodes_treeLevel {c C κ α : V} (hκ : IsOrdinal κ) (hα : α ∈ κ) :
    treeLevel (inclusionOrder (pairColorNodes c C κ)) (pairColorNodes c C κ) α =
      pairColorLevel c C κ α := by
  apply mem_ext_iff.mpr
  intro f
  constructor
  · intro hf
    obtain ⟨hf, hh⟩ := mem_treeLevel.mp hf
    rw [(pairColorNodes_prefixClosed hκ).nodeHeight_eq hf] at hh
    exact hh ▸ (pairColorNode_spec hκ hf).2
  · intro hf
    have hn := (mem_pairColorNodes hκ).mpr ⟨α, hα, hf⟩
    exact mem_treeLevel.mpr ⟨hn, ((pairColorNodes_prefixClosed hκ).nodeHeight_eq hn).trans
      (domain_eq_of_mem_function (mem_pairColorLevel.mp hf).1)⟩

theorem pairColorNodes_heightSpectrum {c C κ : V} (hκ : IsOrdinal κ)
    (hc : c ∈ C ^ subsetsOfCardinality κ 2) :
    treeHeightSpectrum (inclusionOrder (pairColorNodes c C κ)) (pairColorNodes c C κ) = κ := by
  apply mem_ext_iff.mpr
  intro α
  constructor
  · intro hα
    obtain ⟨f, hf, rfl⟩ := mem_treeHeightSpectrum.mp hα
    rw [(pairColorNodes_prefixClosed hκ).nodeHeight_eq hf]
    exact (pairColorNode_spec hκ hf).1
  · intro hα
    obtain ⟨f, hf⟩ := pairColorLevel_nonempty hκ hc hα
    have hn := (mem_pairColorNodes hκ).mpr ⟨α, hα, hf⟩
    refine mem_treeHeightSpectrum.mpr ⟨f, hn, ?_⟩
    rw [(pairColorNodes_prefixClosed hκ).nodeHeight_eq hn,
      domain_eq_of_mem_function (mem_pairColorLevel.mp hf).1]

/-- A small-color pair coloring on a strong limit produces a kappa-tree. -/
theorem pairColorNodes_isCardinalTree {c C κ : V} (hκ : IsStrongLimitCardinal κ)
    (hAC : HasChoice V) (hC : C <# κ) (hc : c ∈ C ^ subsetsOfCardinality κ 2) :
    IsCardinalTree (inclusionOrder (pairColorNodes c C κ)) (pairColorNodes c C κ) κ := by
  refine ⟨hκ.1, (pairColorNodes_prefixClosed hκ.1.1).isSetTree,
    pairColorNodes_heightSpectrum hκ.1.1 hc, ?_⟩
  intro α hα
  rw [pairColorNodes_treeLevel hκ.1.1 hα]
  exact pairColorLevel_small hκ hAC hC hα

theorem HasTreeProperty.pairColor_chain {κ c C : V} (hTP : HasTreeProperty κ)
    (hκ : IsStrongLimitCardinal κ) (hAC : HasChoice V)
    (hC : C <# κ) (hc : c ∈ C ^ subsetsOfCardinality κ 2) :
    ∃ B, IsChainOn (inclusionOrder (pairColorNodes c C κ)) (pairColorNodes c C κ) B ∧ B ≋ κ :=
  hTP _ _ (pairColorNodes_isCardinalTree hκ hAC hC hc)

end LO.FirstOrder.SetTheory
