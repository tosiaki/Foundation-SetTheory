module

public import Foundation.FirstOrder.SetTheory.TreeCutOrder
public import Foundation.FirstOrder.SetTheory.StationaryCofinalMatrix

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsSetTree.cut_chain_union {R T A : V} (h : IsSetTree R T)
    (hA : IsChainOn (treeCutOrder R T) (treeCutCarrier R T) A) : IsChainOn R T (⋃ˢ A) := by
  refine ⟨?_,?_⟩
  · intro x hx
    obtain ⟨C,hC,hxC⟩ := mem_sUnion_iff.mp hx
    exact (mem_treeCutCarrier.mp (hA.1 _ hC)).1.1 _ hxC
  · intro x hx y hy
    obtain ⟨C,hC,hxC⟩ := mem_sUnion_iff.mp hx
    obtain ⟨D,hD,hyD⟩ := mem_sUnion_iff.mp hy
    rcases hA.2 C hC D hD with hr | hr
    · exact (h.cut_chain (hA.1 _ hD)).2 x ((kpair_mem_treeCutOrder.mp hr).2.2 _ hxC) y hyD
    · exact (h.cut_chain (hA.1 _ hC)).2 x hxC y ((kpair_mem_treeCutOrder.mp hr).2.2 _ hyD)

theorem cut_union_downwardClosed {R T A : V} (hA : A ⊆ treeCutCarrier R T) :
    IsDownwardClosedTreeSubset R T (⋃ˢ A) := by
  refine ⟨?_,?_⟩
  · intro x hx
    obtain ⟨C,hC,hxC⟩ := mem_sUnion_iff.mp hx
    exact (mem_treeCutCarrier.mp (hA _ hC)).1.1 _ hxC
  · intro x hx y hy
    obtain ⟨C,hC,hxC⟩ := mem_sUnion_iff.mp hx
    exact mem_sUnion_iff.mpr ⟨C,hC,(mem_treeCutCarrier.mp (hA _ hC)).1.2 x hxC y hy⟩

/-- A chain of cuts is determined by its countable union: every proper cut
is the predecessor chain of the first node it omits, with at most one final cut. -/
theorem IsSuslinTree.cut_chain_countable {R T A : V} (h : IsSuslinTree R T)
    (hAC : HasChoice V) (hA : IsChainOn (treeCutOrder R T) (treeCutCarrier R T) A) :
    A ≤# (ω : V) := by
  have hU := h.1.cut_chain_union hA
  have hUd := cut_union_downwardClosed hA.1
  have hUc := h.chain_countable hU
  obtain ⟨q,hq,hs⟩ := graph_exists_mem_function_of_definableFunction (⋃ˢ A) (℘ T)
    (treePredecessors R T) (by definability)
    (fun _ _ ↦ mem_power_iff.mpr (fun _ hx ↦ (mem_treePredecessors.mp hx).1))
  have hRange := (hAC.range_cardLE hq).trans hUc
  have hBound : {⋃ˢ A} ∪ range q ≤# (ω : V) := hAC.union_cardLE_of_bound isCardinal_ω
    (subset_refl _) ((IsFinite.singleton _).cardLE_of_omega_subset (subset_refl _)) hRange
  apply (cardLE_of_subset (Y := {⋃ˢ A} ∪ range q) ?_).trans hBound
  intro C hC
  by_cases he : C = ⋃ˢ A
  · exact mem_union_iff.mpr (Or.inl (mem_singleton_iff.mpr he))
  obtain ⟨y,hy,heq⟩ := h.1.proper_downwardClosed_eq_predecessors hU hUd
    (mem_treeCutCarrier.mp (hA.1 _ hC)).1 (subset_sUnion_of_mem hC) he
  exact mem_union_iff.mpr (Or.inr (mem_range_iff.mpr ⟨y,(hs y hy C).mpr heq⟩))

private lemma cut_code_bounds {R T C x : V}
    (hc : C = treePredecessors R T x ∨ C = treeClosedPredecessors R T x) :
    treePredecessors R T x ⊆ C ∧ C ⊆ treeClosedPredecessors R T x := by
  have hi : treePredecessors R T x ⊆ treeClosedPredecessors R T x :=
    fun _ hy ↦ mem_insert.mpr (Or.inr hy)
  rcases hc with rfl | rfl
  · exact ⟨subset_refl _,hi⟩
  · exact ⟨hi,subset_refl _⟩

private lemma cut_code_strict_mono {R T C D x y : V} (h : IsSetTree R T)
    (hx : x ∈ T) (hy : y ∈ T) (hne : x ≠ y) (hr : ⟨x,y⟩ₖ ∈ R)
    (hc : C = treePredecessors R T x ∨ C = treeClosedPredecessors R T x)
    (hd : D = treePredecessors R T y ∨ D = treeClosedPredecessors R T y) : C ⊆ D := by
  have hxy := mem_treePredecessors.mpr ⟨hx,hr,hne⟩
  have hSub : treeClosedPredecessors R T x ⊆ treePredecessors R T y := by
    intro z hz
    rcases mem_insert.mp hz with he | hzP
    · exact he.symm ▸ hxy
    · exact h.predecessors_subset hy hxy z hzP
  exact subset_trans (cut_code_bounds hc).2 (subset_trans hSub (cut_code_bounds hd).1)

/-- Choosing an original witness for each incomparable cut gives an injective
map into an antichain of the original tree. -/
theorem IsSuslinTree.cut_antichain_countable {R T A : V} (h : IsSuslinTree R T)
    (hAC : HasChoice V) (hA : IsTreeAntichain (treeCutOrder R T) (treeCutCarrier R T) A) :
    A ≤# (ω : V) := by
  obtain ⟨f,hf,hs⟩ := hAC.select_definable_relation A T
    (fun C x ↦ C = treePredecessors R T x ∨ C = treeClosedPredecessors R T x)
    (by definability) (fun _ hC ↦ h.1.cut_cases (hA.1 _ hC))
  have hinj : Injective f := by
    intro C D x hCx hDx
    have hC := (mem_of_mem_functions hf hCx).1
    have hD := (mem_of_mem_functions hf hDx).1
    have hc := hs C hC
    have hd := hs D hD
    rw [value_eq_of_kpair_mem hf hCx] at hc
    rw [value_eq_of_kpair_mem hf hDx] at hd
    by_contra hn
    have ha := hA.2 C hC D hD hn
    rcases hc with hc | hc <;> rcases hd with hd | hd
    · exact hn (hc.trans hd.symm)
    · exact ha.1 (kpair_mem_treeCutOrder.mpr ⟨hA.1 _ hC,hA.1 _ hD,
        hc.symm ▸ hd.symm ▸ (cut_code_bounds (Or.inl rfl)).2⟩)
    · exact ha.2 (kpair_mem_treeCutOrder.mpr ⟨hA.1 _ hD,hA.1 _ hC,
        hd.symm ▸ hc.symm ▸ (cut_code_bounds (Or.inl rfl)).2⟩)
    · exact hn (hc.trans hd.symm)
  have hRange : IsTreeAntichain R T (range f) := by
    refine ⟨range_subset_of_mem_function hf,?_⟩
    intro x hx y hy hne
    obtain ⟨C,hCx⟩ := mem_range_iff.mp hx
    obtain ⟨D,hDy⟩ := mem_range_iff.mp hy
    have hC := (mem_of_mem_functions hf hCx).1
    have hD := (mem_of_mem_functions hf hDy).1
    have hxT := (mem_of_mem_functions hf hCx).2
    have hyT := (mem_of_mem_functions hf hDy).2
    have hc := hs C hC
    have hd := hs D hD
    rw [value_eq_of_kpair_mem hf hCx] at hc
    rw [value_eq_of_kpair_mem hf hDy] at hd
    have hCD : C ≠ D := by
      intro he
      subst D
      letI : IsFunction f := IsFunction.of_mem hf
      exact hne (IsFunction.unique hCx hDy)
    have ha := hA.2 C hC D hD hCD
    exact ⟨fun hr ↦ ha.1 (kpair_mem_treeCutOrder.mpr ⟨hA.1 _ hC,hA.1 _ hD,
      cut_code_strict_mono h.1 hxT hyT hne hr hc hd⟩),
      fun hr ↦ ha.2 (kpair_mem_treeCutOrder.mpr ⟨hA.1 _ hD,hA.1 _ hC,
        cut_code_strict_mono h.1 hyT hxT hne.symm hr hd hc⟩)⟩
  exact (CardEQ.of_bijective ⟨mem_function_range_of_mem_function hf,hinj,rfl⟩).le.trans
    (h.antichain_countable hRange)

end LO.FirstOrder.SetTheory
