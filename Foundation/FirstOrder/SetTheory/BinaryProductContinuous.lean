module

public import Foundation.FirstOrder.SetTheory.BinaryProductTopology
public import Foundation.FirstOrder.SetTheory.BorelContinuousPreimage

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Apply a function to the second coordinate, leaving the first unchanged. -/
noncomputable def binarySecondMap (X Y Z f : V) : V :=
  {q ∈ (X ×ˢ Y) ×ˢ (X ×ˢ Z);
    kpair.π₂ q = ⟨kpair.π₁ (kpair.π₁ q), f ‘ (kpair.π₂ (kpair.π₁ q))⟩ₖ}

instance binarySecondMap.definable : ℒₛₑₜ-function₄[V] binarySecondMap := by
  have hd : ℒₛₑₜ-relation₅[V] (fun g X Y Z f ↦ ∀ q,
      q ∈ g ↔ q ∈ (X ×ˢ Y) ×ˢ (X ×ˢ Z) ∧
        kpair.π₂ q = ⟨kpair.π₁ (kpair.π₁ q), f ‘ (kpair.π₂ (kpair.π₁ q))⟩ₖ) := by definability
  apply hd.of_iff
  intro v
  change v 0 = binarySecondMap (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, binarySecondMap, mem_sep_iff]

theorem binarySecondMap_mem {X Y Z f : V} (hf : f ∈ Z ^ Y) :
    binarySecondMap X Y Z f ∈ (X ×ˢ Z) ^ (X ×ˢ Y) := by
  apply mem_function.intro sep_subset
  intro p hp
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hp
  have hfy := range_subset_of_mem_function hf _ (value_mem_range hf hy)
  refine ⟨⟨x, f ‘ y⟩ₖ, ?_, ?_⟩
  · simp only [binarySecondMap, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
    exact ⟨⟨⟨hx, hy⟩, hx, hfy⟩, trivial⟩
  · intro q hq
    simpa only [binarySecondMap, mem_sep_iff, kpair.π₁_kpair, kpair.π₂_kpair] using
      (mem_sep_iff.mp hq).2

theorem binarySecondMap_value {X Y Z f x y : V} (hf : f ∈ Z ^ Y)
    (hx : x ∈ X) (hy : y ∈ Y) :
    (binarySecondMap X Y Z f) ‘ ⟨x, y⟩ₖ = ⟨x, f ‘ y⟩ₖ := by
  apply value_eq_of_kpair_mem (binarySecondMap_mem hf)
  have hfy := range_subset_of_mem_function hf _ (value_mem_range hf hy)
  simp only [binarySecondMap, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  exact ⟨⟨⟨hx, hy⟩, hx, hfy⟩, trivial⟩

theorem IsContinuousMap.binarySecondMap {S T W f : V}
    (hf : IsContinuousMap f T W) (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T) :
    IsContinuousMap (binarySecondMap (Topology.space S) (Topology.space T) (Topology.space W) f)
      (binaryProductSpace S T) (binaryProductSpace S W) := by
  refine ⟨by simpa only [space_binaryProductSpace] using binarySecondMap_mem (X := Topology.space S) hf.1, ?_⟩
  intro A hA
  rw [topology_binaryProductSpace] at hA
  obtain ⟨hAS, hLocal⟩ := mem_basisTopology_iff.mp hA
  apply mem_binaryProductSpace_of_local_rectangles hS hT
  · intro p hp
    simpa only [space_binaryProductSpace] using (mem_filterPreimage.mp hp).1
  · intro x hx y hy hxy
    have hfxy := (mem_filterPreimage.mp hxy).2
    rw [binarySecondMap_value hf.1 hx hy] at hfxy
    obtain ⟨Q, hQ, hxyQ, hQA⟩ := hLocal _ hfxy
    obtain ⟨_, U, hU, O, hO, rfl⟩ := mem_sep_iff.mp hQ
    obtain ⟨hxU, hfyO⟩ := kpair_mem_iff.mp hxyQ
    refine ⟨U, hU, filterPreimage f (Topology.space T) O, hf.2 O hO,
      hxU, mem_filterPreimage.mpr ⟨hy, hfyO⟩, ?_⟩
    intro p hp
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hp
    obtain ⟨hbT, hfb⟩ := mem_filterPreimage.mp hb
    have haS := hS.member_subset_space hU a ha
    refine mem_filterPreimage.mpr ⟨?_, ?_⟩
    · rw [space_binaryProductSpace]
      exact kpair_mem_iff.mpr ⟨haS, hbT⟩
    · rw [binarySecondMap_value hf.1 haS hbT]
      exact hQA _ (kpair_mem_iff.mpr ⟨ha, hfb⟩)

end LO.FirstOrder.SetTheory
