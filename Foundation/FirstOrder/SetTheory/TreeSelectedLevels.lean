module

public import Foundation.FirstOrder.SetTheory.SuslinSplittingSequence

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsStrictIncreasingFunction.value_mem_iff {f κ L i j : V}
    (hf : IsStrictIncreasingFunction f κ L) (hκ : IsOrdinal κ) (hi : i ∈ κ) (hj : j ∈ κ) :
    f ‘ i ∈ f ‘ j ↔ i ∈ j := by
  constructor
  · intro hh
    letI : IsOrdinal i := hκ.of_mem hi
    letI : IsOrdinal j := hκ.of_mem hj
    rcases IsOrdinal.mem_trichotomy i j with hm | he | hm
    · exact hm
    · exact (mem_irrefl _ (he ▸ hh)).elim
    · exact (mem_asymm hh (hf.2 j hj i hi hm)).elim
  · exact hf.2 i hi j hj

theorem IsStrictIncreasingFunction.value_injective {f κ L i j : V}
    (hf : IsStrictIncreasingFunction f κ L) (hκ : IsOrdinal κ) (hi : i ∈ κ) (hj : j ∈ κ)
    (he : f ‘ i = f ‘ j) : i = j := by
  letI : IsOrdinal i := hκ.of_mem hi
  letI : IsOrdinal j := hκ.of_mem hj
  rcases IsOrdinal.mem_trichotomy i j with hm | heq | hm
  · exact (mem_irrefl _ (he ▸ hf.2 i hi j hj hm)).elim
  · exact heq
  · exact (mem_irrefl _ (he ▸ hf.2 j hj i hi hm)).elim

noncomputable def treeSelectedLevels (R T f : V) : V :=
  {x ∈ T ; treeNodeHeight R T x ∈ range f}

@[simp] lemma mem_treeSelectedLevels {R T f x : V} :
    x ∈ treeSelectedLevels R T f ↔ x ∈ T ∧ treeNodeHeight R T x ∈ range f := mem_sep_iff

instance treeSelectedLevels.definable : ℒₛₑₜ-function₃[V] treeSelectedLevels := by
  have hd : ℒₛₑₜ-relation₄[V] (fun S R T f ↦ ∀ x,
    x ∈ S ↔ x ∈ T ∧ treeNodeHeight R T x ∈ range f) := by definability
  apply hd.of_iff
  intro v
  change v 0 = treeSelectedLevels (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff,mem_treeSelectedLevels]

lemma treeSelectedLevels_subset (R T f : V) : treeSelectedLevels R T f ⊆ T := sep_subset

lemma mem_treeSelectedLevels_of_height {R T f κ L x i : V} (hf : f ∈ L ^ κ)
    (hx : x ∈ T) (hi : i ∈ κ) (he : treeNodeHeight R T x = f ‘ i) :
    x ∈ treeSelectedLevels R T f :=
  mem_treeSelectedLevels.mpr ⟨hx,he.symm ▸ value_mem_range hf hi⟩

lemma selected_node_index {R T f κ L x : V} (hf : f ∈ L ^ κ)
    (hx : x ∈ treeSelectedLevels R T f) : ∃ i ∈ κ, treeNodeHeight R T x = f ‘ i := by
  obtain ⟨i,hix⟩ := mem_range_iff.mp (mem_treeSelectedLevels.mp hx).2
  exact ⟨i,(mem_of_mem_functions hf hix).1,(value_eq_of_kpair_mem hf hix).symm⟩

/-- Selecting increasing levels reindexes the height of a retained node. -/
theorem IsSetTree.selected_nodeHeight {R T f κ L x i : V} (h : IsSetTree R T)
    (hAC : HasChoice V) (hκ : IsOrdinal κ) (hf : IsStrictIncreasingFunction f κ L)
    (hx : x ∈ T) (hi : i ∈ κ) (he : treeNodeHeight R T x = f ‘ i) :
    treeNodeHeight (treeRestrictedOrder R (treeSelectedLevels R T f)) (treeSelectedLevels R T f) x = i := by
  let S := treeSelectedLevels R T f
  let Q := treeRestrictedOrder R S
  have hs : S ⊆ T := treeSelectedLevels_subset R T f
  have hxS : x ∈ S := mem_treeSelectedLevels_of_height hf.1 hx hi he
  have hTree := h.restriction hs
  let P := treePredecessors Q S x
  have hPE : P = treePredecessors R T x ∩ S := treePredecessors_restriction (R := R) hs hxS
  obtain ⟨q,hq,hqSpec⟩ := hAC.select_definable_relation i P
    (fun j y ↦ treeNodeHeight R T y = f ‘ j) (by definability) (by
      intro j hj
      have hjκ := hκ.transitive _ hi _ hj
      have hh : f ‘ j ∈ treeNodeHeight R T x := he.symm ▸ hf.2 j hjκ i hi hj
      obtain ⟨y,⟨hy,hyh⟩,_⟩ := h.existsUnique_predecessor_at_height hx hh
      have hyS := mem_treeSelectedLevels_of_height hf.1 (mem_treePredecessors.mp hy).1 hjκ hyh
      refine ⟨y,?_,hyh⟩
      rw [hPE]
      exact mem_inter_iff.mpr ⟨hy,hyS⟩)
  have hqP (j : V) (hj : j ∈ i) : q ‘ j ∈ P :=
    range_subset_of_mem_function hq _ (value_mem_range hq hj)
  have hOldP (j : V) (hj : j ∈ i) : q ‘ j ∈ treePredecessors R T x := by
    have hh := hqP j hj
    rw [hPE] at hh
    exact (mem_inter_iff.mp hh).1
  have hIso : IsOrderIso (IsOrdinal.memRelOn i) i (treePredecessorOrder Q S x) P q := by
    refine ⟨hq,?_,?_,?_⟩
    · intro j k y hjy hky
      have hj := (mem_of_mem_functions hq hjy).1
      have hk := (mem_of_mem_functions hq hky).1
      have hjh := hqSpec j hj
      have hkh := hqSpec k hk
      rw [value_eq_of_kpair_mem hq hjy] at hjh
      rw [value_eq_of_kpair_mem hq hky] at hkh
      exact hf.value_injective hκ (hκ.transitive _ hi _ hj) (hκ.transitive _ hi _ hk)
        (hjh.symm.trans hkh)
    · apply subset_antisymm (range_subset_of_mem_function hq)
      intro y hy
      have hy' := hy
      rw [hPE] at hy'
      have hyP := (mem_inter_iff.mp hy').1
      have hyS := (mem_inter_iff.mp hy').2
      obtain ⟨j,hj,hjh⟩ := selected_node_index hf.1 hyS
      have hLt := h.nodeHeight_mem hx hyP
      rw [hjh,he] at hLt
      have hji := (hf.value_mem_iff hκ hj hi).mp hLt
      obtain ⟨z,hz,hjz⟩ := exists_of_mem_function hq j hji
      have hzh := hqSpec j hji
      rw [value_eq_of_kpair_mem hq hjz] at hzh
      have hzP := hz
      rw [hPE] at hzP
      have hh : f ‘ j ∈ treeNodeHeight R T x := hjh ▸ h.nodeHeight_mem hx hyP
      have hu := h.existsUnique_predecessor_at_height hx hh
      have hzy : z = y := hu.unique ⟨(mem_inter_iff.mp hzP).1,hzh⟩ ⟨hyP,hjh⟩
      exact mem_range_iff.mpr ⟨j,hzy ▸ hjz⟩
    · intro j hj k hk
      have hjκ := hκ.transitive _ hi _ hj
      have hkκ := hκ.transitive _ hi _ hk
      constructor
      · intro hjk
        have hjk' := (IsOrdinal.kpair_mem_memRelOn_iff.mp hjk).2.2
        have hh : treeNodeHeight R T (q ‘ j) ∈ treeNodeHeight R T (q ‘ k) := by
          rw [hqSpec j hj,hqSpec k hk]
          exact hf.2 j hjκ k hkκ hjk'
        have hp := h.predecessor_of_height_mem_on_chain (h.predecessors_chain hx)
          (hOldP j hj) (hOldP k hk) hh
        have hp' := mem_treePredecessors.mp hp
        have hjS := (mem_treePredecessors.mp (hqP j hj)).1
        have hkS := (mem_treePredecessors.mp (hqP k hk)).1
        exact kpair_mem_treePredecessorOrder.mpr ⟨hqP j hj,hqP k hk,
          kpair_mem_treeRestrictedOrder.mpr ⟨hp'.2.1,hjS,hkS⟩,hp'.2.2⟩
      · intro hr
        have hr' := kpair_mem_treePredecessorOrder.mp hr
        have hp : q ‘ j ∈ treePredecessors R T (q ‘ k) := mem_treePredecessors.mpr
          ⟨(mem_treePredecessors.mp (hOldP j hj)).1,
            (kpair_mem_treeRestrictedOrder.mp hr'.2.2.1).1,hr'.2.2.2⟩
        have hh := h.nodeHeight_mem (mem_treePredecessors.mp (hOldP k hk)).1 hp
        rw [hqSpec j hj,hqSpec k hk] at hh
        exact IsOrdinal.kpair_mem_memRelOn_iff.mpr ⟨hj,hk,(hf.value_mem_iff hκ hjκ hkκ).mp hh⟩
  have hw := hTree.2 x hxS
  have heq := (Ordinal.wellOrderTypeVal_eq_iff_isOrderIso hw).mpr ⟨hκ.of_mem hi,⟨q,hIso⟩⟩
  change Ordinal.wellOrderTypeValTotal (treePredecessorOrder (treeRestrictedOrder R S) S x)
    (treePredecessors (treeRestrictedOrder R S) S x) = i
  rw [Ordinal.wellOrderTypeValTotal_of_wellOrderOn hw]
  exact heq.symm

theorem IsSetTree.nodeHeight_zero_iff {R T x : V} (h : IsSetTree R T) (hx : x ∈ T) :
    treeNodeHeight R T x = ∅ ↔ treePredecessors R T x = ∅ := by
  obtain ⟨_,f,hf⟩ := h.nodeHeight_spec hx
  constructor
  · intro he
    apply subset_empty_iff_eq_empty.mp
    intro y hy
    have hyR : y ∈ range f := hf.range_eq.symm ▸ hy
    obtain ⟨i,hiy⟩ := mem_range_iff.mp hyR
    have hi := (mem_of_mem_functions hf.mem_function hiy).1
    rw [he] at hi
    exact (not_mem_empty hi).elim
  · intro he
    apply subset_empty_iff_eq_empty.mp
    intro i hi
    have hy := range_subset_of_mem_function hf.mem_function _ (value_mem_range hf.mem_function hi)
    rw [he] at hy
    exact (not_mem_empty hy).elim

end LO.FirstOrder.SetTheory
