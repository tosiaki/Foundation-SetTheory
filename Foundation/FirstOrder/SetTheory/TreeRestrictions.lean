module

public import Foundation.FirstOrder.SetTheory.SetTrees
public import Foundation.FirstOrder.SetTheory.BinaryTwoColorPartition

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The induced reflexive order on a smaller carrier. -/
noncomputable def treeRestrictedOrder (R S : V) : V := R ∩ (S ×ˢ S)

instance treeRestrictedOrder.definable : ℒₛₑₜ-function₂[V] treeRestrictedOrder := by
  unfold treeRestrictedOrder
  definability

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma kpair_mem_treeRestrictedOrder {R S x y : V} :
    ⟨x,y⟩ₖ ∈ treeRestrictedOrder R S ↔ ⟨x,y⟩ₖ ∈ R ∧ x ∈ S ∧ y ∈ S := by
  simp [treeRestrictedOrder]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem IsPartialOrderOn.treeRestriction {R T S : V} (h : IsPartialOrderOn R T)
    (hS : S ⊆ T) : IsPartialOrderOn (treeRestrictedOrder R S) S := by
  refine ⟨fun _ hp ↦ (mem_inter_iff.mp hp).2, ?_, ?_, ?_⟩
  · intro x hx
    exact kpair_mem_treeRestrictedOrder.mpr ⟨h.2.1 x (hS _ hx),hx,hx⟩
  · intro x hx y hy hxy hyx
    exact h.2.2.1 x (hS _ hx) y (hS _ hy)
      (kpair_mem_treeRestrictedOrder.mp hxy).1 (kpair_mem_treeRestrictedOrder.mp hyx).1
  · intro x hx y hy z hz hxy hyz
    exact kpair_mem_treeRestrictedOrder.mpr ⟨h.2.2.2 x (hS _ hx) y (hS _ hy)
      z (hS _ hz) (kpair_mem_treeRestrictedOrder.mp hxy).1
        (kpair_mem_treeRestrictedOrder.mp hyz).1,hx,hz⟩

omit [V ⊧ₘ* 𝗭𝗙] in
theorem treePredecessors_restriction {R T S x : V} (hS : S ⊆ T) (hx : x ∈ S) :
    treePredecessors (treeRestrictedOrder R S) S x = treePredecessors R T x ∩ S := by
  apply mem_ext
  intro y
  simp only [mem_treePredecessors,kpair_mem_treeRestrictedOrder,mem_inter_iff]
  constructor
  · rintro ⟨hy,⟨hr,_,_⟩,hne⟩
    exact ⟨⟨hS _ hy,hr,hne⟩,hy⟩
  · rintro ⟨⟨_,hr,hne⟩,hy⟩
    exact ⟨hy,⟨hr,hy,hx⟩,hne⟩

theorem treePredecessorOrder_restriction {R T S x : V} (hS : S ⊆ T) (hx : x ∈ S) :
    treePredecessorOrder (treeRestrictedOrder R S) S x =
      treePredecessorOrder R T x ∩
        ((treePredecessors R T x ∩ S) ×ˢ (treePredecessors R T x ∩ S)) := by
  rw [treePredecessorOrder,treePredecessors_restriction hS hx]
  apply mem_ext
  intro p
  constructor
  · intro hp
    obtain ⟨hs,hp⟩ := mem_inter_iff.mp hp
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod_iff.mp hp
    have ha' := mem_inter_iff.mp ha
    have hb' := mem_inter_iff.mp hb
    have hr := (mem_inter_iff.mp (mem_sdiff_iff.mp hs).1).1
    have hn : a ≠ b := by
      intro he
      exact (mem_sdiff_iff.mp hs).2 (kpair_mem_identity_iff.mpr ⟨ha'.2,he⟩)
    apply mem_inter_iff.mpr
    refine ⟨mem_inter_iff.mpr ⟨?_,by simp [ha'.1,hb'.1]⟩,by simp [ha,hb]⟩
    exact mem_sdiff_iff.mpr ⟨hr,by simp [hn]⟩
  · intro hp
    obtain ⟨ho,hp⟩ := mem_inter_iff.mp hp
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod_iff.mp hp
    have ha' := mem_inter_iff.mp ha
    have hb' := mem_inter_iff.mp hb
    have hs := mem_sdiff_iff.mp (mem_inter_iff.mp ho).1
    refine mem_inter_iff.mpr ⟨mem_sdiff_iff.mpr ⟨?_,?_⟩,by simp [ha,hb]⟩
    · exact kpair_mem_treeRestrictedOrder.mpr ⟨hs.1,ha'.2,hb'.2⟩
    · intro hi
      have he := (kpair_mem_identity_iff.mp hi).2
      exact hs.2 (kpair_mem_identity_iff.mpr ⟨hS _ ha'.2,he⟩)

/-- Arbitrary induced suborders of trees are trees; their heights may change. -/
theorem IsSetTree.restriction {R T S : V} (h : IsSetTree R T) (hS : S ⊆ T) :
    IsSetTree (treeRestrictedOrder R S) S := by
  refine ⟨h.1.treeRestriction hS,fun x hx ↦ ?_⟩
  rw [treePredecessorOrder_restriction hS hx,treePredecessors_restriction hS hx]
  exact (h.2 x (hS _ hx)).restrict_subset (fun _ hp ↦ (mem_inter_iff.mp hp).1)

omit [V ⊧ₘ* 𝗭𝗙] in
theorem IsChainOn.of_treeRestriction {R T S C : V} (hS : S ⊆ T)
    (h : IsChainOn (treeRestrictedOrder R S) S C) : IsChainOn R T C := by
  refine ⟨subset_trans h.1 hS,fun x hx y hy ↦ ?_⟩
  exact (h.2 x hx y hy).imp
    (fun hr ↦ (kpair_mem_treeRestrictedOrder.mp hr).1)
    (fun hr ↦ (kpair_mem_treeRestrictedOrder.mp hr).1)

omit [V ⊧ₘ* 𝗭𝗙] in
theorem IsTreeAntichain.of_treeRestriction {R T S A : V} (hS : S ⊆ T)
    (h : IsTreeAntichain (treeRestrictedOrder R S) S A) : IsTreeAntichain R T A := by
  refine ⟨subset_trans h.1 hS,fun x hx y hy hne ↦ ?_⟩
  have hh := h.2 x hx y hy hne
  exact ⟨fun hr ↦ hh.1 (kpair_mem_treeRestrictedOrder.mpr ⟨hr,h.1 _ hx,h.1 _ hy⟩),
    fun hr ↦ hh.2 (kpair_mem_treeRestrictedOrder.mpr ⟨hr,h.1 _ hy,h.1 _ hx⟩)⟩

/-- Downward closure is the precise condition that preserves predecessor heights. -/
def IsDownwardClosedTreeSubset (R T S : V) : Prop :=
  S ⊆ T ∧ ∀ x ∈ S, treePredecessors R T x ⊆ S

instance IsDownwardClosedTreeSubset.definable :
    ℒₛₑₜ-relation₃[V] IsDownwardClosedTreeSubset := by
  unfold IsDownwardClosedTreeSubset
  definability

theorem IsDownwardClosedTreeSubset.predecessors_eq {R T S x : V}
    (h : IsDownwardClosedTreeSubset R T S) (hx : x ∈ S) :
    treePredecessors (treeRestrictedOrder R S) S x = treePredecessors R T x := by
  rw [treePredecessors_restriction h.1 hx]
  apply mem_ext
  intro y
  exact ⟨fun hp ↦ (mem_inter_iff.mp hp).1,
    fun hp ↦ mem_inter_iff.mpr ⟨hp,h.2 x hx y hp⟩⟩

theorem IsDownwardClosedTreeSubset.predecessorOrder_eq {R T S x : V}
    (h : IsDownwardClosedTreeSubset R T S) (hx : x ∈ S) :
    treePredecessorOrder (treeRestrictedOrder R S) S x = treePredecessorOrder R T x := by
  rw [treePredecessorOrder_restriction h.1 hx]
  have he : treePredecessors R T x ∩ S = treePredecessors R T x := by
    rw [← treePredecessors_restriction h.1 hx,h.predecessors_eq hx]
  rw [he]
  apply mem_ext
  intro p
  exact ⟨fun hp ↦ (mem_inter_iff.mp hp).1,
    fun hp ↦ mem_inter_iff.mpr ⟨hp,(mem_inter_iff.mp hp).2⟩⟩

theorem IsDownwardClosedTreeSubset.nodeHeight_eq {R T S x : V}
    (h : IsDownwardClosedTreeSubset R T S) (hx : x ∈ S) :
    treeNodeHeight (treeRestrictedOrder R S) S x = treeNodeHeight R T x := by
  simp only [treeNodeHeight,h.predecessorOrder_eq hx,h.predecessors_eq hx]

theorem IsSuslinTree.restriction_of_heightSup {R T S : V} (h : IsSuslinTree R T)
    (hS : S ⊆ T)
    (hHeight : treePredecessorHeightSup (treeRestrictedOrder R S) S = hartogs (ω : V)) :
    IsSuslinTree (treeRestrictedOrder R S) S := by
  exact ⟨h.1.restriction hS,hHeight,
    fun _ hC ↦ h.chain_countable (hC.of_treeRestriction hS),
    fun _ hA ↦ h.antichain_countable (hA.of_treeRestriction hS)⟩

end LO.FirstOrder.SetTheory
