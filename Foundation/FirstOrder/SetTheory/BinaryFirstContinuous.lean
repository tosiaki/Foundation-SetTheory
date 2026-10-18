module

public import Foundation.FirstOrder.SetTheory.ClosedBaireProjection

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Apply a map to the first coordinate, retaining the witness coordinate. -/
noncomputable def binaryFirstMap (X Y Z f : V) : V :=
  {q ∈ (X ×ˢ Z) ×ˢ (Y ×ˢ Z);
    kpair.π₂ q = ⟨f ‘ (kpair.π₁ (kpair.π₁ q)), kpair.π₂ (kpair.π₁ q)⟩ₖ}

theorem binaryFirstMap_mem {X Y Z f : V} (hf : f ∈ Y ^ X) :
    binaryFirstMap X Y Z f ∈ (Y ×ˢ Z) ^ (X ×ˢ Z) := by
  apply mem_function.intro sep_subset
  intro p hp
  obtain ⟨x, hx, z, hz, rfl⟩ := mem_prod_iff.mp hp
  have hfx := range_subset_of_mem_function hf _ (value_mem_range hf hx)
  refine ⟨⟨f ‘ x, z⟩ₖ, ?_, ?_⟩
  · simp only [binaryFirstMap, mem_sep_iff, kpair_mem_iff,
      kpair.π₁_kpair, kpair.π₂_kpair]
    exact ⟨⟨⟨hx, hz⟩, hfx, hz⟩, trivial⟩
  · intro q hq
    simpa only [binaryFirstMap, mem_sep_iff, kpair.π₁_kpair, kpair.π₂_kpair] using
      (mem_sep_iff.mp hq).2

theorem binaryFirstMap_value {X Y Z f x z : V} (hf : f ∈ Y ^ X)
    (hx : x ∈ X) (hz : z ∈ Z) :
    (binaryFirstMap X Y Z f) ‘ ⟨x, z⟩ₖ = ⟨f ‘ x, z⟩ₖ := by
  apply value_eq_of_kpair_mem (binaryFirstMap_mem hf)
  have hfx := range_subset_of_mem_function hf _ (value_mem_range hf hx)
  simp only [binaryFirstMap, mem_sep_iff, kpair_mem_iff,
    kpair.π₁_kpair, kpair.π₂_kpair]
  exact ⟨⟨⟨hx, hz⟩, hfx, hz⟩, trivial⟩

theorem IsContinuousMap.binaryFirstMap {S T W f : V}
    (hf : IsContinuousMap f S T) (hS : IsTopologicalSpace S)
    (hW : IsTopologicalSpace W) :
    IsContinuousMap (binaryFirstMap (Topology.space S) (Topology.space T)
      (Topology.space W) f) (binaryProductSpace S W) (binaryProductSpace T W) := by
  refine ⟨by simpa only [space_binaryProductSpace] using
    binaryFirstMap_mem (Z := Topology.space W) hf.1, ?_⟩
  intro A hA
  rw [topology_binaryProductSpace] at hA
  obtain ⟨_, hLocal⟩ := mem_basisTopology_iff.mp hA
  apply mem_binaryProductSpace_of_local_rectangles hS hW
  · intro p hp
    simpa only [space_binaryProductSpace] using (mem_filterPreimage.mp hp).1
  · intro x hx w hw hxw
    have hfxw := (mem_filterPreimage.mp hxw).2
    rw [binaryFirstMap_value hf.1 hx hw] at hfxw
    obtain ⟨Q, hQ, hfxwQ, hQA⟩ := hLocal _ hfxw
    obtain ⟨_, U, hU, O, hO, rfl⟩ := mem_sep_iff.mp hQ
    obtain ⟨hfxU, hwO⟩ := kpair_mem_iff.mp hfxwQ
    refine ⟨filterPreimage f (Topology.space S) U, hf.2 U hU, O, hO,
      mem_filterPreimage.mpr ⟨hx, hfxU⟩, hwO, ?_⟩
    intro p hp
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hp
    obtain ⟨haS, hfaU⟩ := mem_filterPreimage.mp ha
    have hbW := hW.member_subset_space hO b hb
    refine mem_filterPreimage.mpr ⟨?_, ?_⟩
    · rw [space_binaryProductSpace]
      exact kpair_mem_iff.mpr ⟨haS, hbW⟩
    · rw [binaryFirstMap_value hf.1 haS hbW]
      exact hQA _ (kpair_mem_iff.mpr ⟨hfaU, hb⟩)

/-- Pullback commutes with existential projection along a retained coordinate. -/
theorem firstProjection_binaryFirstMap_preimage {X Y Z f R : V}
    (hf : f ∈ Y ^ X) :
    firstProjection (filterPreimage (binaryFirstMap X Y Z f) (X ×ˢ Z) R) X Z =
      filterPreimage f X (firstProjection R Y Z) := by
  ext x
  constructor
  · intro hx
    obtain ⟨hxX, z, hz, hpair⟩ := mem_firstProjection.mp hx
    have hp := (mem_filterPreimage.mp hpair).2
    rw [binaryFirstMap_value hf hxX hz] at hp
    exact mem_filterPreimage.mpr ⟨hxX, mem_firstProjection.mpr
      ⟨range_subset_of_mem_function hf _ (value_mem_range hf hxX), z, hz, hp⟩⟩
  · intro hx
    obtain ⟨hxX, hfx⟩ := mem_filterPreimage.mp hx
    obtain ⟨_, z, hz, hp⟩ := mem_firstProjection.mp hfx
    apply mem_firstProjection.mpr
    refine ⟨hxX, z, hz, mem_filterPreimage.mpr ⟨kpair_mem_iff.mpr ⟨hxX, hz⟩, ?_⟩⟩
    rwa [binaryFirstMap_value hf hxX hz]

end LO.FirstOrder.SetTheory
