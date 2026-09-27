module

public import Foundation.FirstOrder.SetTheory.TreeSelectedLevels

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem omegaOne_isLimit : IsLimitOrdinal (hartogs (ω : V)) := by
  have hc := hartogs_least_cardinal_above_of_isCardinal (V := V) isCardinal_ω
  exact isLimitOrdinal_of_isCardinal_of_ω_subset hc.1 (hc.1.1.transitive _ hc.2.1)

theorem IsSuslinTree.selected_isSuslinTree {R T f : V} (h : IsSuslinTree R T)
    (hAC : HasChoice V)
    (hf : IsStrictIncreasingFunction f (hartogs (ω : V)) (hartogs (ω : V))) :
    IsSuslinTree (treeRestrictedOrder R (treeSelectedLevels R T f)) (treeSelectedLevels R T f) := by
  let κ := hartogs (ω : V)
  have hκ := hartogs_isOrdinal (ω : V)
  have hs := treeSelectedLevels_subset R T f
  apply h.restriction_of_heightSup hs
  apply subset_antisymm
  · intro α hα
    obtain ⟨β,hβ,hαβ⟩ := mem_sUnion_iff.mp hα
    obtain ⟨x,hx,rfl⟩ := mem_treeHeightSpectrum.mp hβ
    obtain ⟨i,hi,he⟩ := selected_node_index hf.1 hx
    rw [h.1.selected_nodeHeight hAC hκ hf (hs _ hx) hi he] at hαβ
    exact hκ.transitive _ hi _ hαβ
  · intro α hα
    have hi : succ α ∈ κ := omegaOne_isLimit.succ_mem hα
    have hfi := range_subset_of_mem_function hf.1 _ (value_mem_range hf.1 hi)
    have hSpec : f ‘ (succ α) ∈ treeHeightSpectrum R T := h.heightSpectrum_eq_hartogs.symm ▸ hfi
    obtain ⟨x,hx,he⟩ := mem_treeHeightSpectrum.mp hSpec
    have hxS := mem_treeSelectedLevels_of_height hf.1 hx hi he.symm
    have hxH := h.1.selected_nodeHeight hAC hκ hf hx hi he.symm
    exact mem_sUnion_iff.mpr ⟨_,mem_treeHeightSpectrum.mpr ⟨x,hxS,rfl⟩,
      hxH.symm ▸ mem_succ_self α⟩

theorem IsSuslinTree.selected_levelExtensions {R T f : V} (h : IsSuslinTree R T)
    (hAC : HasChoice V) (hext : HasTreeLevelExtensions R T)
    (hf : IsStrictIncreasingFunction f (hartogs (ω : V)) (hartogs (ω : V))) :
    HasTreeLevelExtensions (treeRestrictedOrder R (treeSelectedLevels R T f)) (treeSelectedLevels R T f) := by
  have hκ := hartogs_isOrdinal (ω : V)
  have hNew := h.selected_isSuslinTree hAC hf
  have hs := treeSelectedLevels_subset R T f
  intro x hx α hα hlt
  have hακ : α ∈ hartogs (ω : V) := hNew.heightSpectrum_eq_hartogs ▸ hα
  obtain ⟨i,hi,he⟩ := selected_node_index hf.1 hx
  rw [h.1.selected_nodeHeight hAC hκ hf (hs _ hx) hi he] at hlt
  have hfa := range_subset_of_mem_function hf.1 _ (value_mem_range hf.1 hακ)
  have hSpec : f ‘ α ∈ treeHeightSpectrum R T := h.heightSpectrum_eq_hartogs.symm ▸ hfa
  have hxLt : treeNodeHeight R T x ∈ f ‘ α := he.symm ▸ hf.2 i hi α hακ hlt
  obtain ⟨y,hy,hxy⟩ := hext x (hs _ hx) _ hSpec hxLt
  have hy' := mem_treeLevel.mp hy
  have hyS := mem_treeSelectedLevels_of_height hf.1 hy'.1 hακ hy'.2
  refine ⟨y,mem_treeLevel.mpr ⟨hyS,h.1.selected_nodeHeight hAC hκ hf hy'.1 hακ hy'.2⟩,?_⟩
  have hp := mem_treePredecessors.mp hxy
  exact mem_treePredecessors.mpr ⟨hx,kpair_mem_treeRestrictedOrder.mpr ⟨hp.2.1,hx,hyS⟩,hp.2.2⟩

theorem IsSuslinTree.selected_uniqueRoot {R T f : V} (h : IsSuslinTree R T)
    (hAC : HasChoice V) (hroot : HasUniqueTreeRoot R T)
    (hf : IsStrictIncreasingFunction f (hartogs (ω : V)) (hartogs (ω : V)))
    (hf0 : f ‘ (∅ : V) = ∅) :
    HasUniqueTreeRoot (treeRestrictedOrder R (treeSelectedLevels R T f)) (treeSelectedLevels R T f) := by
  have hκ := hartogs_isOrdinal (ω : V)
  have hω := (hartogs_least_cardinal_above_of_isCardinal (V := V) isCardinal_ω).2.1
  have h0 : (∅ : V) ∈ hartogs (ω : V) := hκ.transitive _ hω _ (by simp)
  have hs := treeSelectedLevels_subset R T f
  have hTree := h.1.restriction hs
  obtain ⟨r,hr,hrP,hrUnique⟩ := hroot
  have hrH := (h.1.nodeHeight_zero_iff hr).mpr hrP
  have hrEq : treeNodeHeight R T r = f ‘ (∅ : V) := hrH.trans hf0.symm
  have hrS := mem_treeSelectedLevels_of_height hf.1 hr h0 hrEq
  have hrNew := h.1.selected_nodeHeight hAC hκ hf hr h0 hrEq
  refine ⟨r,hrS,(hTree.nodeHeight_zero_iff hrS).mp hrNew,?_⟩
  intro s hsS hsP
  obtain ⟨i,hi,he⟩ := selected_node_index hf.1 hsS
  have hsi := h.1.selected_nodeHeight hAC hκ hf (hs _ hsS) hi he
  have hs0 := (hTree.nodeHeight_zero_iff hsS).mpr hsP
  have hi0 : i = ∅ := hsi.symm.trans hs0
  rw [hi0,hf0] at he
  exact hrUnique s (hs _ hsS) ((h.1.nodeHeight_zero_iff (hs _ hsS)).mp he)

/-- Infinite gaps become infinite immediate splitting in the restricted tree. -/
theorem IsSuslinTree.selected_infiniteSplitting {R T f : V} (h : IsSuslinTree R T)
    (hAC : HasChoice V)
    (hf : IsStrictIncreasingFunction f (hartogs (ω : V)) (hartogs (ω : V)))
    (hgap : HasInfiniteTreeLevelGaps R T f (hartogs (ω : V))) :
    HasInfiniteTreeSplitting (treeRestrictedOrder R (treeSelectedLevels R T f)) (treeSelectedLevels R T f) := by
  let S := treeSelectedLevels R T f
  let Q := treeRestrictedOrder R S
  have hs : S ⊆ T := treeSelectedLevels_subset R T f
  have hTree := h.1.restriction hs
  have hκ := hartogs_isOrdinal (ω : V)
  intro x hx _
  obtain ⟨i,hi,he⟩ := selected_node_index hf.1 hx
  have hsi := omegaOne_isLimit.succ_mem hi
  have hGap := hgap i hi (succ i) hsi (mem_succ_self i) x (mem_treeLevel.mpr ⟨hs _ hx,he⟩)
  apply hGap.trans (cardLE_of_subset ?_)
  intro y hy
  have hy' := mem_treeLevelAbove.mp hy
  have hyS := mem_treeSelectedLevels_of_height hf.1 hy'.1 hsi hy'.2.2
  have hxH := h.1.selected_nodeHeight hAC hκ hf (hs _ hx) hi he
  have hyH := h.1.selected_nodeHeight hAC hκ hf hy'.1 hsi hy'.2.2
  have hne : x ≠ y := by
    intro heq
    have hh := congrArg (treeNodeHeight Q S) heq
    rw [hxH,hyH] at hh
    have hm : i ∈ succ i := mem_succ_self i
    rw [← hh] at hm
    exact mem_irrefl i hm
  refine mem_treeImmediateSuccessors.mpr ⟨hyS,hx,hyS,
    mem_treePredecessors.mpr ⟨hx,kpair_mem_treeRestrictedOrder.mpr ⟨hy'.2.1,hx,hyS⟩,hne⟩,?_⟩
  rintro ⟨z,hz,hxz,hzy⟩
  have h1 := hTree.nodeHeight_mem hz hxz
  have h2 := hTree.nodeHeight_mem hyS hzy
  rw [hxH] at h1
  rw [hyH] at h2
  rcases mem_succ_iff.mp h2 with heq | hm
  · exact mem_irrefl i (heq ▸ h1)
  · exact mem_asymm h1 hm

end LO.FirstOrder.SetTheory
