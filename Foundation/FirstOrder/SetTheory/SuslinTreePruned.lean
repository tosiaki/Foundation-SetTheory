module

public import Foundation.FirstOrder.SetTheory.SuslinTreeCore

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A downward-closed subtree with countable complement retains Suslin height. -/
theorem IsSuslinTree.restriction_of_countable_complement {R T S : V}
    (h : IsSuslinTree R T) (hAC : HasChoice V)
    (hS : IsDownwardClosedTreeSubset R T S) (hc : T \ S ≤# (ω : V)) :
    IsSuslinTree (treeRestrictedOrder R S) S := by
  apply h.restriction_of_heightSup hS.1
  let γ := treePredecessorHeightSup (treeRestrictedOrder R S) S
  have hγ : IsOrdinal γ := (h.1.restriction hS.1).predecessorHeightSup_isOrdinal
  letI : IsOrdinal γ := hγ
  letI : IsOrdinal (hartogs (ω : V)) := hartogs_isOrdinal _
  have hγκ : γ ⊆ hartogs (ω : V) := by
    rw [← h.2.1]
    intro α hα
    obtain ⟨δ,hδ,hαδ⟩ := mem_sUnion_iff.mp hα
    obtain ⟨x,hx,rfl⟩ := mem_treeHeightSpectrum.mp hδ
    rw [hS.nodeHeight_eq hx] at hαδ
    exact mem_sUnion_iff.mpr ⟨treeNodeHeight R T x,
      mem_treeHeightSpectrum.mpr ⟨x,hS.1 _ hx,rfl⟩,hαδ⟩
  rcases IsOrdinal.subset_iff.mp hγκ with he | hm
  · exact he
  exfalso
  obtain ⟨β,_hβ,hβc,hBound⟩ := h.countable_height_bound hAC
    (fun _ hx ↦ (mem_sdiff_iff.mp hx).1) hc
  have hU : γ ∪ β ≤# (ω : V) := hAC.union_cardLE_of_bound isCardinal_ω
    (subset_refl _) (cardLE_of_mem_hartogs hm) hβc
  apply hartogs_not_cardLE (ω : V)
  apply (cardLE_of_subset (Y := γ ∪ β) ?_).trans hU
  rw [← h.2.1]
  intro α hα
  obtain ⟨δ,hδ,hαδ⟩ := mem_sUnion_iff.mp hα
  obtain ⟨x,hx,rfl⟩ := mem_treeHeightSpectrum.mp hδ
  by_cases hxS : x ∈ S
  · apply mem_union_iff.mpr ∘ Or.inl
    exact mem_sUnion_iff.mpr ⟨treeNodeHeight (treeRestrictedOrder R S) S x,
      mem_treeHeightSpectrum.mpr ⟨x,hxS,rfl⟩,(hS.nodeHeight_eq hxS).symm ▸ hαδ⟩
  · exact mem_union_iff.mpr (Or.inr (hBound x (mem_sdiff_iff.mpr ⟨hx,hxS⟩) α hαδ))

theorem IsSuslinTree.uncountableCore_isSuslinTree {R T : V} (h : IsSuslinTree R T)
    (hAC : HasChoice V) :
    IsSuslinTree (treeRestrictedOrder R (treeUncountableCore R T)) (treeUncountableCore R T) :=
  h.restriction_of_countable_complement hAC h.1.uncountableCore_downwardClosed
    (h.outside_uncountableCore_countable hAC)

/-- A countable collection of levels has countably many nodes. -/
theorem IsSuslinTree.countable_of_height_range {R T A I : V} (h : IsSuslinTree R T)
    (hAC : HasChoice V) (hA : A ⊆ T) (hI : I ≤# (ω : V))
    (hRange : ∀ x ∈ A, treeNodeHeight R T x ∈ I) : A ≤# (ω : V) := by
  obtain ⟨q,hq,hs⟩ := graph_exists_mem_function_of_definableFunction I (℘ T)
    (treeLevel R T) (by definability) (fun _ _ ↦ mem_power_iff.mpr sep_subset)
  have hv (α : V) (hα : α ∈ I) : q ‘ α = treeLevel R T α :=
    value_eq_of_kpair_mem hq ((hs α hα _).mpr rfl)
  have hU : ⋃ˢ range q ≤# (ω : V) := hAC.sUnion_cardLE_of_bound isCardinal_ω
    (subset_refl _) ((hAC.range_cardLE hq).trans hI) (by
      intro U hU
      obtain ⟨α,hαU⟩ := mem_range_iff.mp hU
      have hα := (mem_of_mem_functions hq hαU).1
      have he := value_eq_of_kpair_mem hq hαU
      rw [hv α hα] at he
      exact he ▸ h.countable_levels α)
  apply (cardLE_of_subset (Y := ⋃ˢ range q) ?_).trans hU
  intro x hx
  have hi := hRange x hx
  exact mem_sUnion_iff.mpr ⟨q ‘ (treeNodeHeight R T x),value_mem_range hq hi,
    (hv _ hi).symm ▸ mem_treeLevel.mpr ⟨hA _ hx,rfl⟩⟩

/-- An uncountable set of nodes has a node above any specified countable height. -/
theorem IsSuslinTree.exists_node_above_height {R T A α : V} (h : IsSuslinTree R T)
    (hAC : HasChoice V) (hA : A ⊆ T) (hn : ¬ A ≤# (ω : V))
    (hα : IsOrdinal α) (hc : α ≤# (ω : V)) :
    ∃ x ∈ A, α ∈ treeNodeHeight R T x := by
  by_contra hh
  push_neg at hh
  apply hn
  have hs : succ α ≤# (ω : V) := by
    have he : succ α = {α} ∪ α := by ext z; simp [mem_succ_iff]
    rw [he]
    exact hAC.union_cardLE_of_bound isCardinal_ω (subset_refl _)
      ((IsFinite.singleton α).cardLE_of_omega_subset (subset_refl _)) hc
  apply h.countable_of_height_range hAC hA hs
  intro x hx
  letI : IsOrdinal α := hα
  letI : IsOrdinal (treeNodeHeight R T x) := (h.1.nodeHeight_spec (hA _ hx)).1
  rcases IsOrdinal.mem_trichotomy (treeNodeHeight R T x) α with hm | he | hm
  · exact mem_succ_iff.mpr (Or.inr hm)
  · exact mem_succ_iff.mpr (Or.inl he)
  · exact (hh x hx hm).elim

/-- Removing the countable discarded part does not make a retained upper cone countable. -/
theorem IsSuslinTree.core_upperCone_uncountable {R T x : V} (h : IsSuslinTree R T)
    (hAC : HasChoice V) (hx : x ∈ treeUncountableCore R T) :
    ¬ treeUpperCone R T x ∩ treeUncountableCore R T ≤# (ω : V) := by
  intro hc
  apply (mem_treeUncountableCore.mp hx).2
  have hb := h.outside_uncountableCore_countable hAC
  have hU := hAC.union_cardLE_of_bound isCardinal_ω (subset_refl _) hc hb
  apply (cardLE_of_subset (Y := (treeUpperCone R T x ∩ treeUncountableCore R T) ∪
    (T \ treeUncountableCore R T)) ?_).trans hU
  intro y hy
  by_cases hyS : y ∈ treeUncountableCore R T
  · exact mem_union_iff.mpr (Or.inl (mem_inter_iff.mpr ⟨hy,hyS⟩))
  · exact mem_union_iff.mpr (Or.inr (mem_sdiff_iff.mpr ⟨(mem_treeUpperCone.mp hy).1,hyS⟩))

/-- The pruned tree extends every node to every higher occupied level. -/
theorem IsSuslinTree.uncountableCore_levelExtensions {R T : V} (h : IsSuslinTree R T)
    (hAC : HasChoice V) :
    HasTreeLevelExtensions (treeRestrictedOrder R (treeUncountableCore R T))
      (treeUncountableCore R T) := by
  let S := treeUncountableCore R T
  have hd := h.1.uncountableCore_downwardClosed
  intro x hx α hα hlt
  obtain ⟨v,hv,hαeq⟩ := mem_treeHeightSpectrum.mp hα
  rw [hd.nodeHeight_eq hv] at hαeq
  rw [hd.nodeHeight_eq hx] at hlt
  have hαord : IsOrdinal α := hαeq ▸ (h.1.nodeHeight_spec (hd.1 _ hv)).1
  have hαc : α ≤# (ω : V) := hαeq ▸ h.nodeHeight_countable (hd.1 _ hv)
  obtain ⟨z,hz,hαz⟩ := h.exists_node_above_height hAC
    (fun _ hy ↦ (mem_treeUpperCone.mp (mem_inter_iff.mp hy).1).1)
    (h.core_upperCone_uncountable hAC hx) hαord hαc
  have hz' := mem_inter_iff.mp hz
  have hzT := (mem_treeUpperCone.mp hz'.1).1
  have hxzR := (mem_treeUpperCone.mp hz'.1).2
  have hxzNe : x ≠ z := by
    intro he
    subst z
    exact mem_asymm hlt hαz
  have hxz := mem_treePredecessors.mpr ⟨hd.1 _ hx,hxzR,hxzNe⟩
  obtain ⟨y,⟨hyz,hyHeight⟩,_⟩ := h.1.existsUnique_predecessor_at_height hzT hαz
  have hyS := hd.2 z hz'.2 y hyz
  have hyT := hd.1 y hyS
  have hxyNe : x ≠ y := by
    intro he
    subst y
    rw [hyHeight] at hlt
    exact mem_irrefl α hlt
  have hxyR : ⟨x,y⟩ₖ ∈ R := by
    rcases (h.1.predecessors_chain hzT).2 x hxz y hyz with hr | hr
    · exact hr
    · have hh := h.1.nodeHeight_mem (hd.1 _ hx)
        (mem_treePredecessors.mpr ⟨hyT,hr,hxyNe.symm⟩)
      rw [hyHeight] at hh
      exact (mem_asymm hlt hh).elim
  refine ⟨y,mem_treeLevel.mpr ⟨hyS,?_⟩,?_⟩
  · exact (hd.nodeHeight_eq hyS).trans hyHeight
  · exact mem_treePredecessors.mpr ⟨hx,
      kpair_mem_treeRestrictedOrder.mpr ⟨hxyR,hx,hyS⟩,hxyNe⟩

/-- Every retained node has two incomparable extensions in the retained tree.
They need not be immediate successors; that is a later normalization step. -/
theorem IsSuslinTree.uncountableCore_incomparableExtensions {R T x : V}
    (h : IsSuslinTree R T) (hAC : HasChoice V) (hx : x ∈ treeUncountableCore R T) :
    ∃ y ∈ treeUncountableCore R T, ∃ z ∈ treeUncountableCore R T,
      ⟨x,y⟩ₖ ∈ R ∧ ⟨x,z⟩ₖ ∈ R ∧ ⟨y,z⟩ₖ ∉ R ∧ ⟨z,y⟩ₖ ∉ R := by
  by_contra hn
  apply h.core_upperCone_uncountable hAC hx
  apply h.chain_countable
  refine ⟨fun _ hy ↦ (mem_treeUpperCone.mp (mem_inter_iff.mp hy).1).1,?_⟩
  intro y hy z hz
  have hy' := mem_inter_iff.mp hy
  have hz' := mem_inter_iff.mp hz
  by_cases hyz : ⟨y,z⟩ₖ ∈ R
  · exact Or.inl hyz
  · right
    by_contra hzy
    exact hn ⟨y,hy'.2,z,hz'.2,(mem_treeUpperCone.mp hy'.1).2,
      (mem_treeUpperCone.mp hz'.1).2,hyz,hzy⟩

/-- First normalization stage: a downward-closed Suslin subtree with extensions
to all higher levels, obtained by deleting only countably many nodes. -/
theorem IsSuslinTree.exists_pruned_subtree {R T : V} (h : IsSuslinTree R T)
    (hAC : HasChoice V) :
    ∃ S, IsDownwardClosedTreeSubset R T S ∧ T \ S ≤# (ω : V) ∧
      IsSuslinTree (treeRestrictedOrder R S) S ∧
      HasCountableTreeLevels (treeRestrictedOrder R S) S ∧
      HasTreeLevelExtensions (treeRestrictedOrder R S) S := by
  have hp := h.uncountableCore_isSuslinTree hAC
  exact ⟨treeUncountableCore R T,h.1.uncountableCore_downwardClosed,
    h.outside_uncountableCore_countable hAC,hp,hp.countable_levels,
    h.uncountableCore_levelExtensions hAC⟩

end LO.FirstOrder.SetTheory
