module

public import Foundation.FirstOrder.SetTheory.SuslinTreeCore

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The strict tree order induced on an arbitrary chain. -/
noncomputable def treeChainOrder (R T C : V) : V :=
  treeRestrictedOrder (treeStrictOrder R T) C

instance treeChainOrder.definable : ℒₛₑₜ-function₃[V] treeChainOrder := by
  unfold treeChainOrder
  definability

lemma kpair_mem_treeChainOrder {R T C x y : V} (hC : C ⊆ T) :
    ⟨x,y⟩ₖ ∈ treeChainOrder R T C ↔ x ∈ C ∧ y ∈ C ∧ ⟨x,y⟩ₖ ∈ R ∧ x ≠ y := by
  simp only [treeChainOrder,kpair_mem_treeRestrictedOrder,treeStrictOrder,
    mem_sdiff_iff,kpair_mem_identity_iff]
  constructor
  · rintro ⟨⟨hr,hn⟩,hx,hy⟩
    exact ⟨hx,hy,hr,fun he ↦ hn ⟨hC _ hx,he⟩⟩
  · rintro ⟨hx,hy,hr,hn⟩
    exact ⟨⟨hr,fun he ↦ hn he.2⟩,hx,hy⟩

/-- Every chain in a tree is well-ordered, even when it has no upper bound. -/
theorem IsSetTree.chain_wellOrder {R T C : V} (h : IsSetTree R T)
    (hC : IsChainOn R T C) : IsWellOrderOn (treeChainOrder R T C) C := by
  refine ⟨⟨fun _ hp ↦ (mem_inter_iff.mp hp).2,?_,?_,?_⟩,?_⟩
  · intro x hx hh
    exact ((kpair_mem_treeChainOrder hC.1).mp hh).2.2.2 rfl
  · intro x hx y hy z hz hxy hyz
    have hxy' := (kpair_mem_treeChainOrder hC.1).mp hxy
    have hyz' := (kpair_mem_treeChainOrder hC.1).mp hyz
    refine (kpair_mem_treeChainOrder hC.1).mpr ⟨hx,hz,
      h.1.2.2.2 x (hC.1 _ hx) y (hC.1 _ hy) z (hC.1 _ hz) hxy'.2.2.1 hyz'.2.2.1,?_⟩
    intro he
    subst z
    exact hxy'.2.2.2 (h.1.2.2.1 x (hC.1 _ hx) y (hC.1 _ hy)
      hxy'.2.2.1 hyz'.2.2.1)
  · intro x hx y hy
    by_cases he : x = y
    · exact Or.inr (Or.inl he)
    rcases hC.2 x hx y hy with hr | hr
    · exact Or.inl ((kpair_mem_treeChainOrder hC.1).mpr ⟨hx,hy,hr,he⟩)
    · exact Or.inr (Or.inr ((kpair_mem_treeChainOrder hC.1).mpr ⟨hy,hx,hr,Ne.symm he⟩))
  · intro A hA hn
    obtain ⟨x,hx⟩ := ne_empty_iff_isNonempty.mp hn
    obtain ⟨m,hm,_⟩ := h.exists_minimal_ancestor (subset_trans hA hC.1) hx
    have hm' := mem_treeMinimalElements.mp hm
    refine ⟨m,hm'.1,?_⟩
    intro a ha
    by_cases he : a = m
    · exact Or.inl he
    right
    rcases hC.2 m (hA _ hm'.1) a (hA _ ha) with hr | hr
    · exact (kpair_mem_treeChainOrder hC.1).mpr ⟨hA _ hm'.1,hA _ ha,hr,Ne.symm he⟩
    · exact (hm'.2 a (mem_treePredecessors.mpr ⟨hC.1 _ (hA _ ha),hr,he⟩) ha).elim

/-- The closed predecessor chain representing an original node. -/
noncomputable def treeClosedPredecessors (R T x : V) : V := insert x (treePredecessors R T x)

instance treeClosedPredecessors.definable : ℒₛₑₜ-function₃[V] treeClosedPredecessors := by
  unfold treeClosedPredecessors
  definability

lemma mem_treeClosedPredecessors {R T x y : V} (h : IsSetTree R T) (hx : x ∈ T) :
    y ∈ treeClosedPredecessors R T x ↔ y ∈ T ∧ ⟨y,x⟩ₖ ∈ R := by
  simp only [treeClosedPredecessors,mem_insert,mem_treePredecessors]
  constructor
  · rintro (rfl | ⟨hy,hr,_⟩)
    · exact ⟨hx,h.1.2.1 _ hx⟩
    · exact ⟨hy,hr⟩
  · rintro ⟨hy,hr⟩
    by_cases he : y = x
    · exact Or.inl he
    · exact Or.inr ⟨hy,hr,he⟩

theorem IsSetTree.closedPredecessors_chain {R T x : V} (h : IsSetTree R T) (hx : x ∈ T) :
    IsChainOn R T (treeClosedPredecessors R T x) := by
  refine ⟨fun _ hy ↦ ((mem_treeClosedPredecessors h hx).mp hy).1,?_⟩
  intro u hu v hv
  rcases (mem_insert.mp hu) with he | huP
  · subst u
    exact Or.inr ((mem_treeClosedPredecessors h hx).mp hv).2
  rcases (mem_insert.mp hv) with he | hvP
  · subst v
    exact Or.inl ((mem_treeClosedPredecessors h hx).mp hu).2
  exact (h.predecessors_chain hx).2 u huP v hvP

theorem IsSetTree.closedPredecessors_downwardClosed {R T x : V}
    (h : IsSetTree R T) (hx : x ∈ T) :
    IsDownwardClosedTreeSubset R T (treeClosedPredecessors R T x) := by
  refine ⟨fun _ hy ↦ ((mem_treeClosedPredecessors h hx).mp hy).1,?_⟩
  intro y hy z hz
  have hy' := (mem_treeClosedPredecessors h hx).mp hy
  have hz' := mem_treePredecessors.mp hz
  exact (mem_treeClosedPredecessors h hx).mpr ⟨hz'.1,
    h.1.2.2.2 z hz'.1 y hy'.1 x hx hz'.2.1 hy'.2⟩

theorem IsSetTree.predecessors_downwardClosed {R T x : V}
    (h : IsSetTree R T) (hx : x ∈ T) :
    IsDownwardClosedTreeSubset R T (treePredecessors R T x) :=
  ⟨fun _ hy ↦ (mem_treePredecessors.mp hy).1,fun _ hy ↦ h.predecessors_subset hx hy⟩

/-- Bounded, downward-closed chains. This includes both open and closed
predecessor chains and identifies equal open chains automatically. -/
noncomputable def treeCutCarrier (R T : V) : V :=
  {C ∈ ℘ T ; IsDownwardClosedTreeSubset R T C ∧
    ∃ x ∈ T, C ⊆ treeClosedPredecessors R T x}

@[simp] lemma mem_treeCutCarrier {R T C : V} :
    C ∈ treeCutCarrier R T ↔ IsDownwardClosedTreeSubset R T C ∧
      ∃ x ∈ T, C ⊆ treeClosedPredecessors R T x := by
  simp only [treeCutCarrier,mem_sep_iff,mem_power_iff]
  exact ⟨fun h ↦ h.2,fun h ↦ ⟨h.1.1,h⟩⟩

instance treeCutCarrier.definable : ℒₛₑₜ-function₂[V] treeCutCarrier := by
  have hd : ℒₛₑₜ-relation₃[V] (fun K R T ↦ ∀ C,
    C ∈ K ↔ IsDownwardClosedTreeSubset R T C ∧
      ∃ x ∈ T, C ⊆ treeClosedPredecessors R T x) := by definability
  apply hd.of_iff
  intro v
  change v 0 = treeCutCarrier (v 1) (v 2) ↔ _
  simp only [mem_ext_iff,mem_treeCutCarrier]

theorem IsSetTree.cut_chain {R T C : V} (h : IsSetTree R T) (hC : C ∈ treeCutCarrier R T) :
    IsChainOn R T C := by
  obtain ⟨hd,x,hx,hb⟩ := mem_treeCutCarrier.mp hC
  exact ⟨hd.1,fun u hu v hv ↦ (h.closedPredecessors_chain hx).2 u (hb _ hu) v (hb _ hv)⟩

theorem IsSetTree.closedPredecessors_mem_cuts {R T x : V} (h : IsSetTree R T) (hx : x ∈ T) :
    treeClosedPredecessors R T x ∈ treeCutCarrier R T :=
  mem_treeCutCarrier.mpr ⟨h.closedPredecessors_downwardClosed hx,x,hx,subset_refl _⟩

theorem IsSetTree.predecessors_mem_cuts {R T x : V} (h : IsSetTree R T) (hx : x ∈ T) :
    treePredecessors R T x ∈ treeCutCarrier R T :=
  mem_treeCutCarrier.mpr ⟨h.predecessors_downwardClosed hx,x,hx,
    fun _ hy ↦ mem_insert.mpr (Or.inr hy)⟩

/-- A proper downward-closed part of a chain is the open predecessor chain
of its first omitted node. -/
theorem IsSetTree.proper_downwardClosed_eq_predecessors {R T B C : V}
    (h : IsSetTree R T) (hC : IsChainOn R T C)
    (hdC : IsDownwardClosedTreeSubset R T C) (hdB : IsDownwardClosedTreeSubset R T B)
    (hBC : B ⊆ C) (hne : B ≠ C) :
    ∃ y ∈ C, B = treePredecessors R T y := by
  have hn : C \ B ≠ ∅ := by
    apply ne_empty_iff_isNonempty.mpr
    by_contra hh
    apply hne
    apply subset_antisymm hBC
    intro y hy
    by_contra hyB
    exact hh ⟨y,mem_sdiff_iff.mpr ⟨hy,hyB⟩⟩
  have hSub : C \ B ⊆ C := fun _ hy ↦ (mem_sdiff_iff.mp hy).1
  obtain ⟨y,hy,hleast⟩ := (h.chain_wellOrder hC).2 (C \ B) hSub hn
  have hy' := mem_sdiff_iff.mp hy
  refine ⟨y,hy'.1,subset_antisymm ?_ ?_⟩
  · intro z hz
    have hneZY : z ≠ y := fun he ↦ hy'.2 (he ▸ hz)
    rcases hC.2 z (hBC _ hz) y hy'.1 with hr | hr
    · exact mem_treePredecessors.mpr ⟨hdB.1 _ hz,hr,hneZY⟩
    · exact (hy'.2 (hdB.2 z hz y (mem_treePredecessors.mpr
        ⟨hC.1 _ hy'.1,hr,hneZY.symm⟩))).elim
  · intro z hz
    by_contra hzB
    have hzC := hdC.2 y hy'.1 z hz
    rcases hleast z (mem_sdiff_iff.mpr ⟨hzC,hzB⟩) with he | hr
    · exact (mem_treePredecessors.mp hz).2.2 he
    · have hyz := (kpair_mem_treeChainOrder hC.1).mp hr
      exact hyz.2.2.2 (h.1.2.2.1 y (hC.1 _ hy'.1) z (hC.1 _ hzC)
        hyz.2.2.1 (mem_treePredecessors.mp hz).2.1)

/-- There are no extra cuts: each cut is an open or closed predecessor chain. -/
theorem IsSetTree.cut_cases {R T C : V} (h : IsSetTree R T) (hC : C ∈ treeCutCarrier R T) :
    ∃ x ∈ T, C = treePredecessors R T x ∨ C = treeClosedPredecessors R T x := by
  obtain ⟨hd,x,hx,hb⟩ := mem_treeCutCarrier.mp hC
  by_cases he : C = treeClosedPredecessors R T x
  · exact ⟨x,hx,Or.inr he⟩
  obtain ⟨y,hy,he⟩ := h.proper_downwardClosed_eq_predecessors (h.closedPredecessors_chain hx)
    (h.closedPredecessors_downwardClosed hx) hd hb he
  exact ⟨y,((mem_treeClosedPredecessors h hx).mp hy).1,Or.inl he⟩

/-- The original reflexive tree order is exactly inclusion of closed chains. -/
theorem IsSetTree.closedPredecessors_subset_iff {R T x y : V} (h : IsSetTree R T)
    (hx : x ∈ T) (hy : y ∈ T) :
    treeClosedPredecessors R T x ⊆ treeClosedPredecessors R T y ↔ ⟨x,y⟩ₖ ∈ R := by
  constructor
  · intro hs
    exact ((mem_treeClosedPredecessors h hy).mp (hs x (mem_insert.mpr (Or.inl rfl)))).2
  · intro hr z hz
    have hz' := (mem_treeClosedPredecessors h hx).mp hz
    exact (mem_treeClosedPredecessors h hy).mpr ⟨hz'.1,
      h.1.2.2.2 z hz'.1 x hx y hy hz'.2 hr⟩

theorem IsSetTree.closedPredecessors_injective {R T x y : V} (h : IsSetTree R T)
    (hx : x ∈ T) (hy : y ∈ T)
    (he : treeClosedPredecessors R T x = treeClosedPredecessors R T y) : x = y :=
  h.1.2.2.1 x hx y hy ((h.closedPredecessors_subset_iff hx hy).mp (he ▸ subset_refl _))
    ((h.closedPredecessors_subset_iff hy hx).mp (he ▸ subset_refl _))

end LO.FirstOrder.SetTheory
