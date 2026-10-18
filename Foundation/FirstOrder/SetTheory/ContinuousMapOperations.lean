module

public import Foundation.FirstOrder.SetTheory.ContinuousClosedGraph

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsContinuousMap.comp {f g S T W : V}
    (hf : IsContinuousMap f S T) (hg : IsContinuousMap g T W) :
    IsContinuousMap (compose f g) S W := by
  refine ⟨compose_function hf.1 hg.1, ?_⟩
  intro O hO
  have heq : filterPreimage (compose f g) (Topology.space S) O =
      filterPreimage f (Topology.space S) (filterPreimage g (Topology.space T) O) := by
    ext x
    simp only [mem_filterPreimage]
    constructor
    · rintro ⟨hx, h⟩
      rw [value_compose_eq hf.1 hg.1 hx] at h
      exact ⟨hx, range_subset_of_mem_function hf.1 _ (value_mem_range hf.1 hx), h⟩
    · rintro ⟨hx, _, h⟩
      exact ⟨hx, by rwa [value_compose_eq hf.1 hg.1 hx]⟩
  rw [heq]
  exact hf.2 _ (hg.2 O hO)

/-- Pair two functions with the same domain. -/
noncomputable def binaryPairMap (X Y Z f g : V) : V :=
  {q ∈ X ×ˢ (Y ×ˢ Z); kpair.π₂ q = ⟨f ‘ (kpair.π₁ q), g ‘ (kpair.π₁ q)⟩ₖ}

omit [V ⊧ₘ* 𝗭𝗙] in
theorem binaryPairMap_mem {X Y Z f g : V} (hf : f ∈ Y ^ X) (hg : g ∈ Z ^ X) :
    binaryPairMap X Y Z f g ∈ (Y ×ˢ Z) ^ X := by
  apply mem_function.intro sep_subset
  intro x hx
  have hfx := range_subset_of_mem_function hf _ (value_mem_range hf hx)
  have hgx := range_subset_of_mem_function hg _ (value_mem_range hg hx)
  refine ⟨⟨f ‘ x, g ‘ x⟩ₖ, ?_, ?_⟩
  · simp only [mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
    exact ⟨⟨hx, hfx, hgx⟩, trivial⟩
  · intro y hy
    simpa only [binaryPairMap, mem_sep_iff, kpair.π₁_kpair, kpair.π₂_kpair] using
      (mem_sep_iff.mp hy).2

omit [V ⊧ₘ* 𝗭𝗙] in
theorem binaryPairMap_value {X Y Z f g x : V}
    (hf : f ∈ Y ^ X) (hg : g ∈ Z ^ X) (hx : x ∈ X) :
    (binaryPairMap X Y Z f g) ‘ x = ⟨f ‘ x, g ‘ x⟩ₖ := by
  apply value_eq_of_kpair_mem (binaryPairMap_mem hf hg)
  simp only [binaryPairMap, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  exact ⟨⟨hx, range_subset_of_mem_function hf _ (value_mem_range hf hx),
    range_subset_of_mem_function hg _ (value_mem_range hg hx)⟩, trivial⟩

theorem IsContinuousMap.pair_continuous {f g S T W : V}
    (hf : IsContinuousMap f S T) (hg : IsContinuousMap g S W)
    (hS : IsTopologicalSpace S) :
    IsContinuousMap (binaryPairMap (Topology.space S) (Topology.space T)
      (Topology.space W) f g) S (binaryProductSpace T W) := by
  refine ⟨by simpa only [space_binaryProductSpace] using binaryPairMap_mem hf.1 hg.1, ?_⟩
  intro O hO
  rw [topology_binaryProductSpace] at hO
  obtain ⟨_, hLocal⟩ := mem_basisTopology_iff.mp hO
  apply hS.basisTopology_subset (B := Topology.topology S) (subset_refl _)
  refine mem_basisTopology_iff.mpr ⟨fun x hx ↦ (mem_filterPreimage.mp hx).1, ?_⟩
  intro x hx
  obtain ⟨hxS, hxO⟩ := mem_filterPreimage.mp hx
  rw [binaryPairMap_value hf.1 hg.1 hxS] at hxO
  obtain ⟨R, hR, hxR, hRO⟩ := hLocal _ hxO
  obtain ⟨_, U, hU, Z, hZ, rfl⟩ := mem_sep_iff.mp hR
  obtain ⟨hfxU, hgxZ⟩ := kpair_mem_iff.mp hxR
  refine ⟨filterPreimage f (Topology.space S) U ∩ filterPreimage g (Topology.space S) Z,
    hS.inter_mem (hf.2 _ hU) (hg.2 _ hZ),
    mem_inter_iff.mpr ⟨mem_filterPreimage.mpr ⟨hxS, hfxU⟩,
      mem_filterPreimage.mpr ⟨hxS, hgxZ⟩⟩, ?_⟩
  intro y hy
  obtain ⟨hyf, hyg⟩ := mem_inter_iff.mp hy
  obtain ⟨hyS, hfy⟩ := mem_filterPreimage.mp hyf
  have hgy := (mem_filterPreimage.mp hyg).2
  apply mem_filterPreimage.mpr
  refine ⟨hyS, ?_⟩
  rw [binaryPairMap_value hf.1 hg.1 hyS]
  exact hRO _ (kpair_mem_iff.mpr ⟨hfy, hgy⟩)

end LO.FirstOrder.SetTheory
