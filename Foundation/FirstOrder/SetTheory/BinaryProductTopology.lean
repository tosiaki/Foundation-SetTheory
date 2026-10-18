module

public import Foundation.FirstOrder.SetTheory.Topology

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Open rectangles, using ordered pairs rather than function-coded points. -/
noncomputable def binaryProductBasis (S T : V) : V :=
  {R ∈ ℘ (Topology.space S ×ˢ Topology.space T);
    ∃ U ∈ Topology.topology S, ∃ W ∈ Topology.topology T, R = U ×ˢ W}

theorem rectangle_mem_binaryProductBasis {S T U W : V}
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T)
    (hU : U ∈ Topology.topology S) (hW : W ∈ Topology.topology T) :
    U ×ˢ W ∈ binaryProductBasis S T :=
  mem_sep_iff.mpr ⟨mem_power_iff.mpr (prod_subset_prod_of_subset
    (hS.member_subset_space hU) (hT.member_subset_space hW)), U, hU, W, hW, rfl⟩

theorem binaryProductBasis_isBasis {S T : V}
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T) :
    IsBasisOn (binaryProductBasis S T) (Topology.space S ×ˢ Topology.space T) := by
  refine ⟨sep_subset, ?_, ?_⟩
  · intro p hp
    exact ⟨_, rectangle_mem_binaryProductBasis hS hT hS.space_mem_topology
      hT.space_mem_topology, hp⟩
  · intro R hR Q hQ p hp
    obtain ⟨_, U, hU, W, hW, rfl⟩ := mem_sep_iff.mp hR
    obtain ⟨_, U', hU', W', hW', rfl⟩ := mem_sep_iff.mp hQ
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp (mem_inter_iff.mp hp).1
    obtain ⟨hx', hy'⟩ := kpair_mem_iff.mp (mem_inter_iff.mp hp).2
    refine ⟨(U ∩ U') ×ˢ (W ∩ W'),
      rectangle_mem_binaryProductBasis hS hT (hS.inter_mem hU hU') (hT.inter_mem hW hW'),
      kpair_mem_iff.mpr ⟨mem_inter_iff.mpr ⟨hx, hx'⟩, mem_inter_iff.mpr ⟨hy, hy'⟩⟩, ?_⟩
    intro q hq
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hq
    exact mem_inter_iff.mpr ⟨kpair_mem_iff.mpr
      ⟨(mem_inter_iff.mp ha).1, (mem_inter_iff.mp hb).1⟩,
      kpair_mem_iff.mpr ⟨(mem_inter_iff.mp ha).2, (mem_inter_iff.mp hb).2⟩⟩

/-- The binary product topology on ordered pairs. -/
noncomputable def binaryProductSpace (S T : V) : V :=
  Topology.mk (Topology.space S ×ˢ Topology.space T)
    (basisTopology (binaryProductBasis S T) (Topology.space S ×ˢ Topology.space T))

@[simp] theorem space_binaryProductSpace (S T : V) :
    Topology.space (binaryProductSpace S T) = Topology.space S ×ˢ Topology.space T := by
  simp [binaryProductSpace]

@[simp] theorem topology_binaryProductSpace (S T : V) :
    Topology.topology (binaryProductSpace S T) =
      basisTopology (binaryProductBasis S T) (Topology.space S ×ˢ Topology.space T) := by
  simp [binaryProductSpace]

theorem binaryProductSpace_isTopologicalSpace {S T : V}
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T) :
    IsTopologicalSpace (binaryProductSpace S T) := by
  simpa only [IsTopologicalSpace, space_binaryProductSpace, topology_binaryProductSpace] using
    (binaryProductBasis_isBasis hS hT).basisTopology_isTopology

theorem mem_binaryProductSpace_of_local_rectangles {S T A : V}
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T)
    (hA : A ⊆ Topology.space S ×ˢ Topology.space T)
    (hLocal : ∀ x ∈ Topology.space S, ∀ y ∈ Topology.space T, ⟨x, y⟩ₖ ∈ A →
      ∃ U ∈ Topology.topology S, ∃ W ∈ Topology.topology T,
        x ∈ U ∧ y ∈ W ∧ U ×ˢ W ⊆ A) :
    A ∈ Topology.topology (binaryProductSpace S T) := by
  rw [topology_binaryProductSpace]
  refine mem_basisTopology_iff.mpr ⟨hA, ?_⟩
  intro p hp
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp (hA p hp)
  obtain ⟨U, hU, W, hW, hxU, hyW, hSub⟩ := hLocal x hx y hy hp
  exact ⟨U ×ˢ W, rectangle_mem_binaryProductBasis hS hT hU hW,
    kpair_mem_iff.mpr ⟨hxU, hyW⟩, hSub⟩

end LO.FirstOrder.SetTheory
