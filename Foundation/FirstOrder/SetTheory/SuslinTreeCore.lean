module

public import Foundation.FirstOrder.SetTheory.SuslinTreePruning
public import Foundation.FirstOrder.SetTheory.TreeHeights
public import Foundation.FirstOrder.SetTheory.SmallSubsets

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The elements of A with no strict predecessor in A. -/
noncomputable def treeMinimalElements (R T A : V) : V :=
  {x ∈ A ; ∀ y ∈ treePredecessors R T x, y ∉ A}

@[simp] lemma mem_treeMinimalElements {R T A x : V} :
    x ∈ treeMinimalElements R T A ↔ x ∈ A ∧ ∀ y ∈ treePredecessors R T x, y ∉ A :=
  mem_sep_iff

instance treeMinimalElements.definable : ℒₛₑₜ-function₃[V] treeMinimalElements := by
  have hd : ℒₛₑₜ-relation₄[V] (fun M R T A ↦ ∀ x,
    x ∈ M ↔ x ∈ A ∧ ∀ y ∈ treePredecessors R T x, y ∉ A) := by definability
  apply hd.of_iff
  intro v
  change v 0 = treeMinimalElements (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff,mem_treeMinimalElements]

theorem treeMinimalElements_antichain {R T A : V} (hA : A ⊆ T) :
    IsTreeAntichain R T (treeMinimalElements R T A) := by
  refine ⟨fun _ hx ↦ hA _ (mem_treeMinimalElements.mp hx).1,?_⟩
  intro x hx y hy hne
  have hx' := mem_treeMinimalElements.mp hx
  have hy' := mem_treeMinimalElements.mp hy
  exact ⟨fun hr ↦ hy'.2 x (mem_treePredecessors.mpr ⟨hA _ hx'.1,hr,hne⟩) hx'.1,
    fun hr ↦ hx'.2 y (mem_treePredecessors.mpr ⟨hA _ hy'.1,hr,hne.symm⟩) hy'.1⟩

theorem IsSetTree.exists_minimal_ancestor {R T A x : V} (h : IsSetTree R T)
    (hA : A ⊆ T) (hx : x ∈ A) :
    ∃ m ∈ treeMinimalElements R T A, ⟨m,x⟩ₖ ∈ R := by
  by_cases hn : ∀ y ∈ treePredecessors R T x, y ∉ A
  · exact ⟨x,mem_treeMinimalElements.mpr ⟨hx,hn⟩,h.1.2.1 x (hA _ hx)⟩
  push_neg at hn
  obtain ⟨y,hyP,hyA⟩ := hn
  let B := treePredecessors R T x ∩ A
  have hBP : B ⊆ treePredecessors R T x := fun _ hb ↦ (mem_inter_iff.mp hb).1
  have hBn : B ≠ ∅ := ne_empty_iff_isNonempty.mpr ⟨y,mem_inter_iff.mpr ⟨hyP,hyA⟩⟩
  obtain ⟨m,hm⟩ := (h.2 x (hA _ hx)).2 B hBP hBn
  have hm' := mem_inter_iff.mp hm.1
  refine ⟨m,mem_treeMinimalElements.mpr ⟨hm'.2,?_⟩,(mem_treePredecessors.mp hm'.1).2.1⟩
  intro z hzP hzA
  have hzX := h.predecessors_subset (hA _ hx) hm'.1 z hzP
  rcases hm.2 z (mem_inter_iff.mpr ⟨hzX,hzA⟩) with he | hr
  · exact (mem_treePredecessors.mp hzP).2.2 he
  · have hzm : ⟨z,m⟩ₖ ∈ treePredecessorOrder R T x :=
      kpair_mem_treePredecessorOrder.mpr
        ⟨hzX,hm'.1,(mem_treePredecessors.mp hzP).2.1,(mem_treePredecessors.mp hzP).2.2⟩
    exact (h.2 x (hA _ hx)).1.asymm hm'.1 hzX hr hzm

/-- In a Suslin tree, a set of nodes with countable upper cones is countable. -/
theorem IsSuslinTree.countable_of_countable_upperCones {R T A : V} (h : IsSuslinTree R T)
    (hAC : HasChoice V) (hA : A ⊆ T)
    (hc : ∀ x ∈ A, treeUpperCone R T x ≤# (ω : V)) : A ≤# (ω : V) := by
  let M := treeMinimalElements R T A
  obtain ⟨q,hq,hs⟩ := graph_exists_mem_function_of_definableFunction M (℘ T)
    (treeUpperCone R T) (by definability) (fun _ _ ↦ mem_power_iff.mpr sep_subset)
  have hv (x : V) (hx : x ∈ M) : q ‘ x = treeUpperCone R T x :=
    value_eq_of_kpair_mem hq ((hs x hx _).mpr rfl)
  have hUnion : ⋃ˢ range q ≤# (ω : V) := hAC.sUnion_cardLE_of_bound isCardinal_ω
    (subset_refl _) ((hAC.range_cardLE hq).trans (h.antichain_countable
      (treeMinimalElements_antichain hA))) (by
        intro U hU
        obtain ⟨x,hxU⟩ := mem_range_iff.mp hU
        have hx := (mem_of_mem_functions hq hxU).1
        have he := value_eq_of_kpair_mem hq hxU
        rw [hv x hx] at he
        exact he ▸ hc x (mem_treeMinimalElements.mp hx).1)
  apply (cardLE_of_subset (Y := ⋃ˢ range q) ?_).trans hUnion
  intro x hx
  obtain ⟨m,hm,hmx⟩ := h.1.exists_minimal_ancestor hA hx
  exact mem_sUnion_iff.mpr ⟨q ‘ m,value_mem_range hq hm,
    (hv m hm).symm ▸ mem_treeUpperCone.mpr ⟨hA _ hx,hmx⟩⟩

/-- The first pruning deletes only countably many nodes (under AC). -/
theorem IsSuslinTree.outside_uncountableCore_countable {R T : V} (h : IsSuslinTree R T)
    (hAC : HasChoice V) : T \ treeUncountableCore R T ≤# (ω : V) := by
  apply h.countable_of_countable_upperCones hAC (fun _ hx ↦ (mem_sdiff_iff.mp hx).1)
  intro x hx
  have hx' := mem_sdiff_iff.mp hx
  by_contra hn
  exact hx'.2 (mem_treeUncountableCore.mpr ⟨hx'.1,hn⟩)

/-- Countable subsets of a Suslin tree have countably bounded heights. -/
theorem IsSuslinTree.countable_height_bound {R T A : V} (h : IsSuslinTree R T)
    (hAC : HasChoice V) (hA : A ⊆ T) (hc : A ≤# (ω : V)) :
    ∃ β, IsOrdinal β ∧ β ≤# (ω : V) ∧ ∀ x ∈ A, treeNodeHeight R T x ⊆ β := by
  obtain ⟨q,hq,hs⟩ := graph_exists_mem_function_of_definableFunction A (treeHeightSpectrum R T)
    (treeNodeHeight R T) (by definability)
    (fun x hx ↦ mem_treeHeightSpectrum.mpr ⟨x,hA _ hx,rfl⟩)
  have hv (x : V) (hx : x ∈ A) : q ‘ x = treeNodeHeight R T x :=
    value_eq_of_kpair_mem hq ((hs x hx _).mpr rfl)
  have hSpec (α : V) (hα : α ∈ range q) : ∃ x ∈ A, α = treeNodeHeight R T x := by
    obtain ⟨x,hxα⟩ := mem_range_iff.mp hα
    have hx := (mem_of_mem_functions hq hxα).1
    exact ⟨x,hx,(value_eq_of_kpair_mem hq hxα).symm.trans (hv x hx)⟩
  refine ⟨⋃ˢ range q,IsOrdinal.sUnion (fun α hα ↦ ?_),?_,?_⟩
  · obtain ⟨x,hx,rfl⟩ := hSpec α hα
    exact (h.1.nodeHeight_spec (hA _ hx)).1
  · apply hAC.sUnion_cardLE_of_bound isCardinal_ω (subset_refl _)
      ((hAC.range_cardLE hq).trans hc)
    intro α hα
    obtain ⟨x,hx,rfl⟩ := hSpec α hα
    exact h.nodeHeight_countable (hA _ hx)
  · intro x hx
    rw [← hv x hx]
    exact subset_sUnion_of_mem (value_mem_range hq hx)

end LO.FirstOrder.SetTheory
