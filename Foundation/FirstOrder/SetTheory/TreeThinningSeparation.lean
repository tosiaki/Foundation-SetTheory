module

public import Foundation.FirstOrder.SetTheory.SuslinLevelThinning

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsNormalOrdinalFunction.value_isLimit {f κ L i : V}
    (hf : IsNormalOrdinalFunction f κ L) (hi : i ∈ κ) (hl : IsLimitOrdinal i) :
    IsLimitOrdinal (f ‘ i) := by
  have hs := hf.2.2.1
  have hval := range_subset_of_mem_function hs.1 _ (value_mem_range hs.1 hi)
  have hc := hf.2.2.2 i hi hl
  refine ⟨hf.2.1.of_mem hval,?_,?_⟩
  · intro he
    have hn : i ≠ ∅ := by simpa only [zero_def] using hl.2.1
    obtain ⟨j,hj⟩ := ne_empty_iff_isNonempty.mp hn
    have hh := hs.2 j (hf.1.transitive _ hi _ hj) i hi hj
    rw [he] at hh
    exact not_mem_empty (show f ‘ j ∈ (∅ : V) by simpa only [zero_def] using hh)
  · rintro ⟨δ,he⟩
    have hδ : δ ∈ f ‘ i := he.symm ▸ mem_succ_self δ
    rw [hc] at hδ
    obtain ⟨γ,hγ,hδγ⟩ := mem_sUnion_iff.mp hδ
    obtain ⟨j,hj,hjγ⟩ := mem_image_iff.mp hγ
    have heval := value_eq_of_kpair_mem hs.1 hjγ
    have hjκ := hf.1.transitive _ hi _ hj
    have hji := hs.2 j hjκ i hi hj
    rw [heval,he] at hji
    rcases mem_succ_iff.mp hji with heq | hm
    · exact mem_irrefl δ (heq ▸ hδγ)
    · exact mem_asymm hδγ hm

/-- At a continuous limit level, the retained predecessors recover every
original predecessor, not just those on the selected levels. -/
theorem IsSetTree.predecessors_eq_of_selected_eq_at_limit {R T f κ L x y i : V}
    (h : IsSetTree R T) (hf : IsNormalOrdinalFunction f κ L)
    (hi : i ∈ κ) (hl : IsLimitOrdinal i)
    (hx : x ∈ T) (hy : y ∈ T)
    (hxH : treeNodeHeight R T x = f ‘ i) (hyH : treeNodeHeight R T y = f ‘ i)
    (he : treePredecessors (treeRestrictedOrder R (treeSelectedLevels R T f)) (treeSelectedLevels R T f) x =
      treePredecessors (treeRestrictedOrder R (treeSelectedLevels R T f)) (treeSelectedLevels R T f) y) :
    treePredecessors R T x = treePredecessors R T y := by
  let S := treeSelectedLevels R T f
  let Q := treeRestrictedOrder R S
  have hs := hf.2.2.1
  have hSub : S ⊆ T := treeSelectedLevels_subset R T f
  have hIncl (u v : V) (hu : u ∈ T) (hv : v ∈ T)
      (huH : treeNodeHeight R T u = f ‘ i) (hvH : treeNodeHeight R T v = f ‘ i)
      (hUV : treePredecessors Q S u ⊆ treePredecessors Q S v) :
      treePredecessors R T u ⊆ treePredecessors R T v := by
    have huS : u ∈ S := mem_treeSelectedLevels_of_height hs.1 hu hi huH
    have hvS : v ∈ S := mem_treeSelectedLevels_of_height hs.1 hv hi hvH
    intro z hz
    have hzH := h.nodeHeight_mem hu hz
    rw [huH,hf.2.2.2 i hi hl] at hzH
    obtain ⟨γ,hγ,hzγ⟩ := mem_sUnion_iff.mp hzH
    obtain ⟨j,hji,hjγ⟩ := mem_image_iff.mp hγ
    have hjκ := hf.1.transitive _ hi _ hji
    have hjVal := value_eq_of_kpair_mem hs.1 hjγ
    have hjLt : f ‘ j ∈ treeNodeHeight R T u := huH.symm ▸ hs.2 j hjκ i hi hji
    obtain ⟨w,⟨hwP,hwH⟩,_⟩ := h.existsUnique_predecessor_at_height hu hjLt
    have hwS : w ∈ S := mem_treeSelectedLevels_of_height hs.1
      (mem_treePredecessors.mp hwP).1 hjκ hwH
    have hwPu : w ∈ treePredecessors Q S u := by
      have hp := mem_treePredecessors.mp hwP
      exact mem_treePredecessors.mpr ⟨hwS,kpair_mem_treeRestrictedOrder.mpr ⟨hp.2.1,hwS,huS⟩,hp.2.2⟩
    have hwPv := hUV w hwPu
    have hwPvOld : w ∈ treePredecessors R T v := by
      have hh := (treePredecessors_restriction (R := R) hSub hvS) ▸ hwPv
      exact (mem_inter_iff.mp hh).1
    have hzwH : treeNodeHeight R T z ∈ treeNodeHeight R T w := by
      rw [hwH,hjVal]
      exact hzγ
    have hzw := h.predecessor_of_height_mem_on_chain (h.predecessors_chain hu) hz hwP hzwH
    exact h.predecessors_subset hv hwPvOld z hzw
  exact subset_antisymm (hIncl x y hx hy hxH hyH (he ▸ subset_refl _))
    (hIncl y x hy hx hyH hxH (he ▸ subset_refl _))

theorem IsSuslinTree.selected_limitSeparation {R T f : V} (h : IsSuslinTree R T)
    (hAC : HasChoice V) (hsep : HasTreeLimitSeparation R T)
    (hf : IsNormalOnCardinal f (hartogs (ω : V))) :
    HasTreeLimitSeparation (treeRestrictedOrder R (treeSelectedLevels R T f)) (treeSelectedLevels R T f) := by
  have hs := hf.2.2.2.1
  have hκ := hf.1.1
  have hSub := treeSelectedLevels_subset R T f
  intro x hx y hy hl he
  obtain ⟨i,hi,hxH⟩ := selected_node_index hs.1 hx
  obtain ⟨j,hj,hyH⟩ := selected_node_index hs.1 hy
  have hxNew := h.1.selected_nodeHeight hAC hκ hs (hSub _ hx) hi hxH
  have hyNew := h.1.selected_nodeHeight hAC hκ hs (hSub _ hy) hj hyH
  have hij := treeNodeHeight_eq_of_predecessors_eq he
  rw [hxNew,hyNew] at hij
  rw [← hij] at hyH
  rw [hxNew] at hl
  have hOldLimit : IsLimitOrdinal (treeNodeHeight R T x) := hxH.symm ▸ hf.2.value_isLimit hi hl
  exact hsep x (hSub _ hx) y (hSub _ hy) hOldLimit
    (h.1.predecessors_eq_of_selected_eq_at_limit hf.2 hi hl (hSub _ hx) (hSub _ hy) hxH hyH he)

end LO.FirstOrder.SetTheory
