module

public import Foundation.FirstOrder.SetTheory.TreeCutOrder
public import Foundation.FirstOrder.SetTheory.TreeImmediateHeights

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Each old node lies immediately above its shared open predecessor chain. -/
theorem IsSetTree.cut_closed_immediate {R T x : V} (h : IsSetTree R T) (hx : x ∈ T) :
    IsImmediateTreeSuccessor (treeCutOrder R T) (treeCutCarrier R T)
      (treePredecessors R T x) (treeClosedPredecessors R T x) := by
  have hp := h.predecessors_mem_cuts hx
  have hc := h.closedPredecessors_mem_cuts hx
  have hxC : x ∈ treeClosedPredecessors R T x := mem_insert.mpr (Or.inl rfl)
  refine ⟨hp,hc,(h.cut_predecessors_iff hc).mpr ⟨x,hxC,rfl⟩,?_⟩
  rintro ⟨B,hB,hpB,hBC⟩
  have hpB' := (mem_treeCutPredecessors hB).mp hpB
  have hBC' := (mem_treeCutPredecessors hc).mp hBC
  by_cases hxB : x ∈ B
  · apply hBC'.2.2
    apply subset_antisymm hBC'.2.1
    intro y hy
    rcases mem_insert.mp hy with he | hyP
    · exact he.symm ▸ hxB
    · exact hpB'.2.1 _ hyP
  · apply hpB'.2.2
    apply subset_antisymm hpB'.2.1
    intro y hy
    rcases mem_insert.mp (hBC'.2.1 _ hy) with he | hyP
    · exact (hxB (he ▸ hy)).elim
    · exact hyP

/-- A limit-level cut is the union of all its predecessors. -/
theorem IsSetTree.cut_eq_union_predecessors_of_limit {R T C : V} (h : IsSetTree R T)
    (hC : C ∈ treeCutCarrier R T)
    (hl : IsLimitOrdinal (treeNodeHeight (treeCutOrder R T) (treeCutCarrier R T) C)) :
    C = ⋃ˢ treePredecessors (treeCutOrder R T) (treeCutCarrier R T) C := by
  have hd := (mem_treeCutCarrier.mp hC).1
  apply subset_antisymm
  · intro y hy
    have hyT := hd.1 _ hy
    have hD := h.closedPredecessors_mem_cuts hyT
    have hSub : treeClosedPredecessors R T y ⊆ C := by
      intro z hz
      rcases mem_insert.mp hz with he | hzP
      · exact he.symm ▸ hy
      · exact hd.2 y hy z hzP
    have hNe : treeClosedPredecessors R T y ≠ C := by
      intro he
      have hh := h.cut_isSetTree.not_limitHeight_of_immediate (h.cut_closed_immediate hyT)
      exact hh (he.symm ▸ hl)
    exact mem_sUnion_iff.mpr ⟨treeClosedPredecessors R T y,
      (mem_treeCutPredecessors hC).mpr ⟨hD,hSub,hNe⟩,mem_insert.mpr (Or.inl rfl)⟩
  · intro y hy
    obtain ⟨B,hB,hyB⟩ := mem_sUnion_iff.mp hy
    exact ((mem_treeCutPredecessors hC).mp hB).2.1 y hyB

/-- Equal predecessor sets cannot conceal two different limit-level cuts. -/
theorem IsSetTree.cut_limitSeparation {R T : V} (h : IsSetTree R T) :
    HasTreeLimitSeparation (treeCutOrder R T) (treeCutCarrier R T) := by
  intro C hC D hD hl he
  have hh := treeNodeHeight_eq_of_predecessors_eq he
  have hlD := hh ▸ hl
  rw [h.cut_eq_union_predecessors_of_limit hC hl,
    h.cut_eq_union_predecessors_of_limit hD hlD,he]

/-- A rooted, limit-separated tree containing the original tree as closed chains.
Preservation of Suslinness and higher-level extensions is handled separately. -/
theorem IsSetTree.exists_rooted_limitSeparated_tree {R T : V} (h : IsSetTree R T)
    (hn : T ≠ ∅) :
    ∃ S U : V, IsSetTree S U ∧ HasUniqueTreeRoot S U ∧ HasTreeLimitSeparation S U ∧
      ∃ f ∈ U ^ T, Injective f ∧ ∀ x ∈ T, ∀ y ∈ T,
        (⟨x,y⟩ₖ ∈ R ↔ ⟨f ‘ x,f ‘ y⟩ₖ ∈ S) := by
  obtain ⟨f,hf,hs⟩ := graph_exists_mem_function_of_definableFunction T (treeCutCarrier R T)
    (treeClosedPredecessors R T) (by definability) (fun _ hx ↦ h.closedPredecessors_mem_cuts hx)
  have hv (x : V) (hx : x ∈ T) : f ‘ x = treeClosedPredecessors R T x :=
    value_eq_of_kpair_mem hf ((hs x hx _).mpr rfl)
  refine ⟨treeCutOrder R T,treeCutCarrier R T,h.cut_isSetTree,h.cut_uniqueRoot hn,
    h.cut_limitSeparation,f,hf,?_,?_⟩
  · intro x y B hxB hyB
    have hx := (mem_of_mem_functions hf hxB).1
    have hy := (mem_of_mem_functions hf hyB).1
    exact h.closedPredecessors_injective hx hy
      (((hs x hx B).mp hxB).symm.trans ((hs y hy B).mp hyB))
  · intro x hx y hy
    rw [hv x hx,hv y hy,kpair_mem_treeCutOrder]
    simp only [h.closedPredecessors_mem_cuts hx,h.closedPredecessors_mem_cuts hy,true_and]
    exact (h.closedPredecessors_subset_iff hx hy).symm

end LO.FirstOrder.SetTheory
