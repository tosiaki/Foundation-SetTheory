module

public import Foundation.FirstOrder.SetTheory.TreeRestrictions

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

@[simp] lemma kpair_mem_treePredecessorOrder {R T x u v : V} :
    ⟨u,v⟩ₖ ∈ treePredecessorOrder R T x ↔
      u ∈ treePredecessors R T x ∧ v ∈ treePredecessors R T x ∧
        ⟨u,v⟩ₖ ∈ R ∧ u ≠ v := by
  simp only [treePredecessorOrder,treeStrictOrder,mem_inter_iff,mem_sdiff_iff,
    kpair_mem_identity_iff]
  simp only [show ⟨u,v⟩ₖ ∈ treePredecessors R T x ×ˢ treePredecessors R T x ↔
    u ∈ treePredecessors R T x ∧ v ∈ treePredecessors R T x from by simp]
  constructor
  · rintro ⟨⟨hr,hn⟩,hu,hv⟩
    exact ⟨hu,hv,hr,fun he ↦ hn ⟨(mem_treePredecessors.mp hu).1,he⟩⟩
  · rintro ⟨hu,hv,hr,hn⟩
    exact ⟨⟨hr,fun hh ↦ hn hh.2⟩,hu,hv⟩

theorem IsSetTree.predecessors_chain {R T x : V} (h : IsSetTree R T) (hx : x ∈ T) :
    IsChainOn R T (treePredecessors R T x) := by
  refine ⟨fun _ hy ↦ (mem_treePredecessors.mp hy).1,?_⟩
  intro u hu v hv
  rcases (h.2 x hx).1.trichotomy hu hv with hr | he | hr
  · exact Or.inl (kpair_mem_treePredecessorOrder.mp hr).2.2.1
  · subst v
    exact Or.inl (h.1.2.1 u (mem_treePredecessors.mp hu).1)
  · exact Or.inr (kpair_mem_treePredecessorOrder.mp hr).2.2.1

theorem IsSetTree.predecessors_subset {R T x y : V} (h : IsSetTree R T)
    (hy : y ∈ T) (hxy : x ∈ treePredecessors R T y) :
    treePredecessors R T x ⊆ treePredecessors R T y := by
  have hx := mem_treePredecessors.mp hxy
  intro z hz
  have hz' := mem_treePredecessors.mp hz
  refine mem_treePredecessors.mpr ⟨hz'.1,
    h.1.2.2.2 z hz'.1 x hx.1 y hy hz'.2.1 hx.2.1,?_⟩
  intro he
  subst z
  exact hx.2.2 (h.1.2.2.1 x hx.1 y hy hx.2.1 hz'.2.1)

theorem IsSetTree.predecessors_initialSegment {R T x y : V} (h : IsSetTree R T)
    (hy : y ∈ T) (hxy : x ∈ treePredecessors R T y) :
    initialSegment (treePredecessorOrder R T y) (treePredecessors R T y) x =
      treePredecessors R T x := by
  apply mem_ext
  intro z
  rw [mem_initialSegment_iff,kpair_mem_treePredecessorOrder]
  constructor
  · rintro ⟨hz,_,_,hr,hn⟩
    exact mem_treePredecessors.mpr ⟨(mem_treePredecessors.mp hz).1,hr,hn⟩
  · intro hz
    have hz' := h.predecessors_subset hy hxy z hz
    have hs := mem_treePredecessors.mp hz
    exact ⟨hz',hz',hxy,hs.2.1,hs.2.2⟩

/-- A predecessor enumerated at index alpha has height alpha. -/
theorem IsSetTree.nodeHeight_of_enumeration {R T y f α x : V} (h : IsSetTree R T)
    (hy : y ∈ T)
    (hf : IsOrderIso (IsOrdinal.memRelOn (treeNodeHeight R T y)) (treeNodeHeight R T y)
      (treePredecessorOrder R T y) (treePredecessors R T y) f)
    (hα : α ∈ treeNodeHeight R T y) (hαx : ⟨α,x⟩ₖ ∈ f) :
    treeNodeHeight R T x = α := by
  have hOrd := (h.nodeHeight_spec hy).1
  letI : IsOrdinal (treeNodeHeight R T y) := hOrd
  have hxP := (mem_of_mem_functions hf.mem_function hαx).2
  have hx := (mem_treePredecessors.mp hxP).1
  have hs := hf.restrict_initialSegment hα hαx
  rw [IsOrdinal.initialSegment_memRelOn_eq hα,h.predecessors_initialSegment hy hxP] at hs
  have hi : IsOrderIso (IsOrdinal.memRelOn α) α
      (treePredecessorOrder R T x) (treePredecessors R T x) (f ↾ α) := by
    refine ⟨hs.mem_function,hs.injective,hs.range_eq,?_⟩
    intro u hu v hv
    have huH := hOrd.transitive _ hα _ hu
    have hvH := hOrd.transitive _ hα _ hv
    have huP := range_subset_of_mem_function hs.mem_function _ (value_mem_range hs.mem_function hu)
    have hvP := range_subset_of_mem_function hs.mem_function _ (value_mem_range hs.mem_function hv)
    have huY := h.predecessors_subset hy hxP _ huP
    have hvY := h.predecessors_subset hy hxP _ hvP
    have hr := hs.rel_iff hu hv
    simpa only [IsOrdinal.kpair_mem_memRelOn_iff,kpair_mem_treePredecessorOrder,
      hu,hv,huH,hvH,huP,hvP,huY,hvY,true_and] using hr
  have he := (Ordinal.wellOrderTypeVal_eq_iff_isOrderIso (h.2 x hx)).mpr
    ⟨hOrd.of_mem hα,⟨_,hi⟩⟩
  simpa only [treeNodeHeight,Ordinal.wellOrderTypeValTotal_of_wellOrderOn (h.2 x hx)] using he.symm

theorem IsSetTree.nodeHeight_mem {R T x y : V} (h : IsSetTree R T)
    (hy : y ∈ T) (hxy : x ∈ treePredecessors R T y) :
    treeNodeHeight R T x ∈ treeNodeHeight R T y := by
  obtain ⟨_,f,hf⟩ := h.nodeHeight_spec hy
  have hxR : x ∈ range f := hf.range_eq.symm ▸ hxy
  obtain ⟨α,hαx⟩ := mem_range_iff.mp hxR
  have hα := (mem_of_mem_functions hf.mem_function hαx).1
  rw [h.nodeHeight_of_enumeration hy hf hα hαx]
  exact hα

/-- Every smaller height occurs exactly once below a node. -/
theorem IsSetTree.existsUnique_predecessor_at_height {R T y α : V} (h : IsSetTree R T)
    (hy : y ∈ T) (hα : α ∈ treeNodeHeight R T y) :
    ∃! x, x ∈ treePredecessors R T y ∧ treeNodeHeight R T x = α := by
  obtain ⟨_,f,hf⟩ := h.nodeHeight_spec hy
  obtain ⟨x,hxP,hαx⟩ := exists_of_mem_function hf.mem_function α hα
  refine ⟨x,⟨hxP,h.nodeHeight_of_enumeration hy hf hα hαx⟩,?_⟩
  intro z hz
  have hzR : z ∈ range f := hf.range_eq.symm ▸ hz.1
  obtain ⟨β,hβz⟩ := mem_range_iff.mp hzR
  have hβ := (mem_of_mem_functions hf.mem_function hβz).1
  have he : β = α := (h.nodeHeight_of_enumeration hy hf hβ hβz).symm.trans hz.2
  subst β
  letI : IsFunction f := IsFunction.of_mem hf.mem_function
  exact IsFunction.unique hβz hαx

theorem IsSetTree.level_antichain {R T : V} (h : IsSetTree R T) (α : V) :
    IsTreeAntichain R T (treeLevel R T α) := by
  refine ⟨fun _ hx ↦ (mem_treeLevel.mp hx).1,?_⟩
  intro x hx y hy hne
  have hx' := mem_treeLevel.mp hx
  have hy' := mem_treeLevel.mp hy
  have hn (u v : V) (hu : u ∈ T) (hv : v ∈ T)
      (heu : treeNodeHeight R T u = α) (hev : treeNodeHeight R T v = α)
      (hne : u ≠ v) (hr : ⟨u,v⟩ₖ ∈ R) : False := by
    have hh := h.nodeHeight_mem hv (mem_treePredecessors.mpr ⟨hu,hr,hne⟩)
    rw [heu,hev] at hh
    exact mem_irrefl α hh
  exact ⟨hn x y hx'.1 hy'.1 hx'.2 hy'.2 hne,
    hn y x hy'.1 hx'.1 hy'.2 hx'.2 hne.symm⟩

theorem IsSuslinTree.countable_levels {R T : V} (h : IsSuslinTree R T) :
    HasCountableTreeLevels R T := fun α ↦ h.antichain_countable (h.1.level_antichain α)

theorem IsSuslinTree.predecessors_countable {R T x : V} (h : IsSuslinTree R T)
    (hx : x ∈ T) : treePredecessors R T x ≤# (ω : V) :=
  h.chain_countable (h.1.predecessors_chain hx)

theorem IsSuslinTree.nodeHeight_countable {R T x : V} (h : IsSuslinTree R T)
    (hx : x ∈ T) : treeNodeHeight R T x ≤# (ω : V) := by
  obtain ⟨_,f,hf⟩ := h.1.nodeHeight_spec hx
  exact (CardEQ.of_bijective hf.bijective).le.trans (h.predecessors_countable hx)

end LO.FirstOrder.SetTheory
