module

public import Foundation.FirstOrder.SetTheory.BorelContinuousPreimage

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The subsets of the codomain with open inverse image form a topology. -/
noncomputable def preimageTopology (f S Y : V) : V :=
  {U ∈ ℘ Y; filterPreimage f (Topology.space S) U ∈ Topology.topology S}

theorem preimageTopology_isTopology {f S Y : V} (hS : IsTopologicalSpace S)
    (hf : f ∈ Y ^ (Topology.space S)) : IsTopologyOn (preimageTopology f S Y) Y := by
  have hEmpty : filterPreimage f (Topology.space S) (∅ : V) = ∅ := by ext x; simp
  have hFull : filterPreimage f (Topology.space S) Y = Topology.space S := by
    ext x
    exact mem_filterPreimage.trans ⟨And.left, fun hx ↦
      ⟨hx, range_subset_of_mem_function hf _ (value_mem_range hf hx)⟩⟩
  refine ⟨sep_subset, mem_sep_iff.mpr ⟨by simp, ?_⟩,
    mem_sep_iff.mpr ⟨by simp, ?_⟩, ?_, ?_⟩
  · rw [hEmpty]; exact hS.empty_mem_topology
  · rw [hFull]; exact hS.space_mem_topology
  · intro H hH
    have hHsub := mem_power_iff.mp hH
    have hHY : ⋃ˢ H ⊆ Y := by
      intro x hx
      obtain ⟨U, hU, hxU⟩ := mem_sUnion_iff.mp hx
      exact mem_power_iff.mp (mem_sep_iff.mp (hHsub U hU)).1 x hxU
    refine mem_sep_iff.mpr ⟨mem_power_iff.mpr hHY, ?_⟩
    let K := {O ∈ Topology.topology S; ∃ U ∈ H, O = filterPreimage f (Topology.space S) U}
    have hEq : filterPreimage f (Topology.space S) (⋃ˢ H) = ⋃ˢ K := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxS, U, hU, hxU⟩ :=
          (show x ∈ Topology.space S ∧ ∃ U ∈ H, f ‘ x ∈ U from
            ⟨(mem_filterPreimage.mp hx).1, mem_sUnion_iff.mp (mem_filterPreimage.mp hx).2⟩)
        exact mem_sUnion_iff.mpr ⟨_, mem_sep_iff.mpr
          ⟨(mem_sep_iff.mp (hHsub U hU)).2, U, hU, rfl⟩,
          mem_filterPreimage.mpr ⟨hxS, hxU⟩⟩
      · intro hx
        obtain ⟨O, hO, hxO⟩ := mem_sUnion_iff.mp hx
        obtain ⟨_, U, hU, rfl⟩ := mem_sep_iff.mp hO
        obtain ⟨hxS, hxU⟩ := mem_filterPreimage.mp hxO
        exact mem_filterPreimage.mpr ⟨hxS, mem_sUnion_iff.mpr ⟨U, hU, hxU⟩⟩
    rw [hEq]
    exact hS.sUnion_mem (fun _ hO ↦ (mem_sep_iff.mp hO).1)
  · intro U hU W hW
    obtain ⟨hUY, hUopen⟩ := mem_sep_iff.mp hU
    obtain ⟨_, hWopen⟩ := mem_sep_iff.mp hW
    have hEq : filterPreimage f (Topology.space S) (U ∩ W) =
        filterPreimage f (Topology.space S) U ∩ filterPreimage f (Topology.space S) W := by
      ext x; simp only [mem_filterPreimage, mem_inter_iff]; tauto
    refine mem_sep_iff.mpr ⟨mem_power_iff.mpr (fun x hx ↦
      mem_power_iff.mp hUY x (mem_inter_iff.mp hx).1), ?_⟩
    rw [hEq]
    exact hS.inter_mem hUopen hWopen

/-- Checking inverse images of a subbasis suffices for continuity. -/
theorem isContinuousMap_of_subbasis {f S T B : V}
    (hS : IsTopologicalSpace S) (hf : f ∈ (Topology.space T) ^ (Topology.space S))
    (hTopology : Topology.topology T = subbasisTopology B (Topology.space T))
    (hB : B ⊆ ℘ (Topology.space T))
    (hOpen : ∀ U ∈ B, filterPreimage f (Topology.space S) U ∈ Topology.topology S) :
    IsContinuousMap f S T := by
  refine ⟨hf, ?_⟩
  intro U hU
  rw [hTopology] at hU
  have hSub : B ⊆ preimageTopology f S (Topology.space T) :=
    fun U hU ↦ mem_sep_iff.mpr ⟨hB U hU, hOpen U hU⟩
  exact (mem_sep_iff.mp ((preimageTopology_isTopology hS hf).subbasisTopology_subset_of_subset hSub U hU)).2

end LO.FirstOrder.SetTheory
