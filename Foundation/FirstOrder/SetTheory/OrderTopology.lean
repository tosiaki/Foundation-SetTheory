module

public import Foundation.FirstOrder.SetTheory.Topology

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

noncomputable def orderLowerRay (R X a : V) : V := initialSegment R X a
noncomputable def orderUpperRay (R X a : V) : V := initialSegment (inverse R) X a

instance orderLowerRay.definable : ℒₛₑₜ-function₃[V] orderLowerRay := by
  unfold orderLowerRay; definability
instance orderUpperRay.definable : ℒₛₑₜ-function₃[V] orderUpperRay := by
  unfold orderUpperRay; definability

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma mem_orderLowerRay {R X a x : V} :
    x ∈ orderLowerRay R X a ↔ x ∈ X ∧ ⟨x,a⟩ₖ ∈ R := mem_initialSegment_iff

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma mem_orderUpperRay {R X a x : V} :
    x ∈ orderUpperRay R X a ↔ x ∈ X ∧ ⟨a,x⟩ₖ ∈ R := by
  simp [orderUpperRay,mem_initialSegment_iff]

noncomputable def orderOpenInterval (R X a b : V) : V :=
  orderUpperRay R X a ∩ orderLowerRay R X b

instance orderOpenInterval.definable : ℒₛₑₜ-function₄[V] orderOpenInterval := by
  unfold orderOpenInterval; definability

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma mem_orderOpenInterval {R X a b x : V} :
    x ∈ orderOpenInterval R X a b ↔ x ∈ X ∧ ⟨a,x⟩ₖ ∈ R ∧ ⟨x,b⟩ₖ ∈ R := by
  simp only [orderOpenInterval,mem_inter_iff,mem_orderUpperRay,mem_orderLowerRay]
  constructor
  · rintro ⟨⟨hx,ha⟩,_,hb⟩
    exact ⟨hx,ha,hb⟩
  · rintro ⟨hx,ha,hb⟩
    exact ⟨⟨hx,ha⟩,hx,hb⟩

/-- Rays generate the order topology. Including the whole carrier is harmless
and ensures this is a covering subbasis even for empty and singleton orders. -/
noncomputable def orderRaySubbasis (R X : V) : V :=
  {U ∈ ℘ X ; U = X ∨ ∃ a ∈ X, U = orderLowerRay R X a ∨ U = orderUpperRay R X a}

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] lemma mem_orderRaySubbasis {R X U : V} :
    U ∈ orderRaySubbasis R X ↔ U ⊆ X ∧
      (U = X ∨ ∃ a ∈ X, U = orderLowerRay R X a ∨ U = orderUpperRay R X a) := by
  simp [orderRaySubbasis]

instance orderRaySubbasis.definable : ℒₛₑₜ-function₂[V] orderRaySubbasis := by
  have hd : ℒₛₑₜ-relation₃[V] (fun S R X ↦ ∀ U, U ∈ S ↔ U ⊆ X ∧
    (U = X ∨ ∃ a ∈ X, U = orderLowerRay R X a ∨ U = orderUpperRay R X a)) := by definability
  apply hd.of_iff
  intro v
  change v 0 = orderRaySubbasis (v 1) (v 2) ↔ _
  simp only [mem_ext_iff,mem_orderRaySubbasis]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem orderRaySubbasis_isSubbasis (R X : V) : IsSubbasisOn (orderRaySubbasis R X) X := by
  apply subset_antisymm
  · intro x hx
    obtain ⟨U,hU,hxU⟩ := mem_sUnion_iff.mp hx
    exact (mem_orderRaySubbasis.mp hU).1 x hxU
  · intro x hx
    exact mem_sUnion_iff.mpr ⟨X,mem_orderRaySubbasis.mpr ⟨subset_refl _,Or.inl rfl⟩,hx⟩

noncomputable def orderTopology (R X : V) : V := subbasisTopology (orderRaySubbasis R X) X
noncomputable def orderSpace (R X : V) : V := Topology.mk X (orderTopology R X)

instance orderTopology.definable : ℒₛₑₜ-function₂[V] orderTopology := by
  unfold orderTopology; definability
instance orderSpace.definable : ℒₛₑₜ-function₂[V] orderSpace := by
  unfold orderSpace; definability

theorem orderTopology_isTopology (R X : V) : IsTopologyOn (orderTopology R X) X :=
  (orderRaySubbasis_isSubbasis R X).subbasisTopology_isTopology

theorem orderSpace_isTopologicalSpace (R X : V) : IsTopologicalSpace (orderSpace R X) := by
  simpa only [IsTopologicalSpace,orderSpace,Topology.space_mk,Topology.topology_mk] using
    orderTopology_isTopology R X

theorem orderOpenInterval_mem_topology {R X a b : V} (ha : a ∈ X) (hb : b ∈ X) :
    orderOpenInterval R X a b ∈ orderTopology R X := by
  apply (orderTopology_isTopology R X).inter_mem
  · apply (orderRaySubbasis_isSubbasis R X).mem_subbasisTopology
    exact mem_orderRaySubbasis.mpr ⟨initialSegment_subset _ _ _,Or.inr ⟨a,ha,Or.inr rfl⟩⟩
  · apply (orderRaySubbasis_isSubbasis R X).mem_subbasisTopology
    exact mem_orderRaySubbasis.mpr ⟨initialSegment_subset _ _ _,Or.inr ⟨b,hb,Or.inl rfl⟩⟩

def IsDenselyOrderedOn (R X : V) : Prop :=
  IsStrictLinearOrderOn R X ∧ ∀ a ∈ X, ∀ b ∈ X, ⟨a,b⟩ₖ ∈ R →
    ∃ x ∈ X, ⟨a,x⟩ₖ ∈ R ∧ ⟨x,b⟩ₖ ∈ R

instance IsDenselyOrderedOn.definable : ℒₛₑₜ-relation[V] IsDenselyOrderedOn := by
  unfold IsDenselyOrderedOn IsStrictLinearOrderOn
  definability

def IsOrderDenseSubset (R X D : V) : Prop :=
  D ⊆ X ∧ ∀ a ∈ X, ∀ b ∈ X, ⟨a,b⟩ₖ ∈ R →
    ∃ x ∈ D, ⟨a,x⟩ₖ ∈ R ∧ ⟨x,b⟩ₖ ∈ R

instance IsOrderDenseSubset.definable : ℒₛₑₜ-relation₃[V] IsOrderDenseSubset := by
  unfold IsOrderDenseSubset
  definability

/-- Topological density meets every interval in a densely ordered set. -/
theorem IsDense.orderDenseSubset {R X D : V} (h : IsDense (orderSpace R X) D)
    (hR : IsDenselyOrderedOn R X) : IsOrderDenseSubset R X D := by
  refine ⟨by simpa only [orderSpace,Topology.space_mk] using h.1,?_⟩
  intro a ha b hb hab
  obtain ⟨z,hz,haz,hzb⟩ := hR.2 a ha b hb hab
  have hzI : z ∈ orderOpenInterval R X a b := mem_orderOpenInterval.mpr ⟨hz,haz,hzb⟩
  have hn : IsNeighborhood (orderSpace R X) z (orderOpenInterval R X a b) := by
    refine ⟨?_,orderOpenInterval R X a b,?_,hzI,subset_refl _⟩
    · simpa only [orderSpace,Topology.space_mk] using
        (show orderOpenInterval R X a b ⊆ X from fun x hx ↦ (mem_orderOpenInterval.mp hx).1)
    · simpa only [orderSpace,Topology.topology_mk] using orderOpenInterval_mem_topology ha hb
  obtain ⟨x,hx⟩ := h.meets_neighborhood (by simpa only [orderSpace,Topology.space_mk] using hz) hn
  have hi := mem_orderOpenInterval.mp (mem_inter_iff.mp hx).1
  exact ⟨x,(mem_inter_iff.mp hx).2,hi.2⟩

end LO.FirstOrder.SetTheory
