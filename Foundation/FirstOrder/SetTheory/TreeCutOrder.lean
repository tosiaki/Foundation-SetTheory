module

public import Foundation.FirstOrder.SetTheory.TreeCuts
public import Foundation.FirstOrder.SetTheory.OrderIsoWellOrder

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

instance inclusionOrder.definable : ℒₛₑₜ-function₁[V] inclusionOrder := by
  have hd : ℒₛₑₜ-relation[V] (fun O P ↦ ∀ p,
    p ∈ O ↔ p ∈ P ×ˢ P ∧ kpair.π₁ p ⊆ kpair.π₂ p) := by definability
  apply hd.of_iff
  intro v
  change v 0 = inclusionOrder (v 1) ↔ _
  simp only [inclusionOrder,mem_ext_iff,mem_sep_iff]

noncomputable def treeCutOrder (R T : V) : V := inclusionOrder (treeCutCarrier R T)

instance treeCutOrder.definable : ℒₛₑₜ-function₂[V] treeCutOrder := by
  unfold treeCutOrder
  definability

@[simp] lemma kpair_mem_treeCutOrder {R T B C : V} :
    ⟨B,C⟩ₖ ∈ treeCutOrder R T ↔ B ∈ treeCutCarrier R T ∧ C ∈ treeCutCarrier R T ∧ B ⊆ C :=
  mem_inclusionOrder

theorem treeCutOrder_isPartialOrderOn (R T : V) :
    IsPartialOrderOn (treeCutOrder R T) (treeCutCarrier R T) :=
  inclusionOrder_isPartialOrderOn _

lemma mem_treeCutPredecessors {R T B C : V} (hC : C ∈ treeCutCarrier R T) :
    B ∈ treePredecessors (treeCutOrder R T) (treeCutCarrier R T) C ↔
      B ∈ treeCutCarrier R T ∧ B ⊆ C ∧ B ≠ C := by
  simp only [mem_treePredecessors,kpair_mem_treeCutOrder,hC,and_true]
  tauto

theorem IsSetTree.cut_predecessors_iff {R T B C : V} (h : IsSetTree R T)
    (hC : C ∈ treeCutCarrier R T) :
    B ∈ treePredecessors (treeCutOrder R T) (treeCutCarrier R T) C ↔
      ∃ y ∈ C, B = treePredecessors R T y := by
  constructor
  · intro hB
    have hh := (mem_treeCutPredecessors hC).mp hB
    exact h.proper_downwardClosed_eq_predecessors (h.cut_chain hC)
      (mem_treeCutCarrier.mp hC).1 (mem_treeCutCarrier.mp hh.1).1 hh.2.1 hh.2.2
  · rintro ⟨y,hy,rfl⟩
    have hd := (mem_treeCutCarrier.mp hC).1
    refine (mem_treeCutPredecessors hC).mpr ⟨h.predecessors_mem_cuts (hd.1 _ hy),hd.2 y hy,?_⟩
    intro he
    have hyP : y ∈ treePredecessors R T y := he.symm ▸ hy
    exact (mem_treePredecessors.mp hyP).2.2 rfl

theorem IsSetTree.predecessors_injective_on_chain {R T C x y : V} (h : IsSetTree R T)
    (hC : IsChainOn R T C) (hx : x ∈ C) (hy : y ∈ C)
    (he : treePredecessors R T x = treePredecessors R T y) : x = y := by
  by_contra hn
  rcases hC.2 x hx y hy with hr | hr
  · have hp : x ∈ treePredecessors R T y := mem_treePredecessors.mpr ⟨hC.1 _ hx,hr,hn⟩
    rw [← he] at hp
    exact (mem_treePredecessors.mp hp).2.2 rfl
  · have hp : y ∈ treePredecessors R T x := mem_treePredecessors.mpr ⟨hC.1 _ hy,hr,Ne.symm hn⟩
    rw [he] at hp
    exact (mem_treePredecessors.mp hp).2.2 rfl

theorem IsSetTree.cut_predecessor_relation {R T C x y : V} (h : IsSetTree R T)
    (hC : C ∈ treeCutCarrier R T) (hx : x ∈ C) (hy : y ∈ C) :
    ⟨treePredecessors R T x,treePredecessors R T y⟩ₖ ∈
      treePredecessorOrder (treeCutOrder R T) (treeCutCarrier R T) C ↔
        ⟨x,y⟩ₖ ∈ treeChainOrder R T C := by
  have hc := h.cut_chain hC
  have hxP := (h.cut_predecessors_iff hC).mpr ⟨x,hx,rfl⟩
  have hyP := (h.cut_predecessors_iff hC).mpr ⟨y,hy,rfl⟩
  constructor
  · intro hr
    have hr' := kpair_mem_treePredecessorOrder.mp hr
    have hSub := (kpair_mem_treeCutOrder.mp hr'.2.2.1).2.2
    have hne : x ≠ y := fun he ↦ hr'.2.2.2 (he ▸ rfl)
    refine (kpair_mem_treeChainOrder hc.1).mpr ⟨hx,hy,?_,hne⟩
    rcases hc.2 x hx y hy with hr | hr
    · exact hr
    · have hyp : y ∈ treePredecessors R T y :=
        hSub y (mem_treePredecessors.mpr ⟨hc.1 _ hy,hr,hne.symm⟩)
      exact ((mem_treePredecessors.mp hyp).2.2 rfl).elim
  · intro hr
    have hr' := (kpair_mem_treeChainOrder hc.1).mp hr
    have hxy := mem_treePredecessors.mpr ⟨hc.1 _ hx,hr'.2.2.1,hr'.2.2.2⟩
    refine kpair_mem_treePredecessorOrder.mpr ⟨hxP,hyP,
      kpair_mem_treeCutOrder.mpr ⟨h.predecessors_mem_cuts (hc.1 _ hx),
        h.predecessors_mem_cuts (hc.1 _ hy),h.predecessors_subset (hc.1 _ hy) hxy⟩,?_⟩
    intro he
    exact hr'.2.2.2 (h.predecessors_injective_on_chain hc hx hy he)

/-- A cut's predecessors are order-isomorphic to its original nodes,
via the map sending a node to its open predecessor chain. -/
theorem IsSetTree.cut_predecessor_iso {R T C : V} (h : IsSetTree R T)
    (hC : C ∈ treeCutCarrier R T) :
    ∃ f, IsOrderIso (treeChainOrder R T C) C
      (treePredecessorOrder (treeCutOrder R T) (treeCutCarrier R T) C)
      (treePredecessors (treeCutOrder R T) (treeCutCarrier R T) C) f := by
  let P := treePredecessors (treeCutOrder R T) (treeCutCarrier R T) C
  obtain ⟨f,hf,hs⟩ := graph_exists_mem_function_of_definableFunction C P
    (treePredecessors R T) (by definability)
    (fun y hy ↦ (h.cut_predecessors_iff hC).mpr ⟨y,hy,rfl⟩)
  have hv (y : V) (hy : y ∈ C) : f ‘ y = treePredecessors R T y :=
    value_eq_of_kpair_mem hf ((hs y hy _).mpr rfl)
  refine ⟨f,hf,?_,?_,?_⟩
  · intro x y B hxB hyB
    have hx := (mem_of_mem_functions hf hxB).1
    have hy := (mem_of_mem_functions hf hyB).1
    exact h.predecessors_injective_on_chain (h.cut_chain hC) hx hy
      (((hs x hx B).mp hxB).symm.trans ((hs y hy B).mp hyB))
  · apply subset_antisymm (range_subset_of_mem_function hf)
    intro B hB
    obtain ⟨y,hy,he⟩ := (h.cut_predecessors_iff hC).mp hB
    exact mem_range_iff.mpr ⟨y,(hs y hy B).mpr he⟩
  · intro x hx y hy
    rw [hv x hx,hv y hy]
    exact (h.cut_predecessor_relation hC hx hy).symm

/-- Inserting shared predecessor chains produces a tree, in ZF. -/
theorem IsSetTree.cut_isSetTree {R T : V} (h : IsSetTree R T) :
    IsSetTree (treeCutOrder R T) (treeCutCarrier R T) := by
  refine ⟨treeCutOrder_isPartialOrderOn R T,?_⟩
  intro C hC
  obtain ⟨f,hf⟩ := h.cut_predecessor_iso hC
  exact hf.wellOrderOn (h.chain_wellOrder (h.cut_chain hC))
    (fun _ hp ↦ (mem_inter_iff.mp hp).2)

/-- All roots of the old tree share the new empty-chain root. -/
theorem IsSetTree.cut_uniqueRoot {R T : V} (h : IsSetTree R T) (hn : T ≠ ∅) :
    HasUniqueTreeRoot (treeCutOrder R T) (treeCutCarrier R T) := by
  obtain ⟨x,hx⟩ := ne_empty_iff_isNonempty.mp hn
  have he : (∅ : V) ∈ treeCutCarrier R T := mem_treeCutCarrier.mpr
    ⟨⟨by simp,by simp⟩,x,hx,by simp⟩
  refine ⟨∅,he,?_,?_⟩
  · apply mem_ext
    intro B
    constructor
    · intro hB
      obtain ⟨y,hy,_⟩ := (h.cut_predecessors_iff he).mp hB
      simp at hy
    · simp
  · intro C hC hp
    apply mem_ext
    intro y
    constructor
    · intro hy
      have hP := (h.cut_predecessors_iff hC).mpr ⟨y,hy,rfl⟩
      rw [hp] at hP
      simp at hP
    · simp

end LO.FirstOrder.SetTheory
