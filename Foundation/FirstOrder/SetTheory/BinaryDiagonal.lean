module

public import Foundation.FirstOrder.SetTheory.BinaryProductContinuous

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- The internal diagonal function, sending x to the ordered pair (x,x). -/
noncomputable def binaryDiagonalMap (X : V) : V :=
  {p ∈ X ×ˢ (X ×ˢ X); kpair.π₂ p = ⟨kpair.π₁ p, kpair.π₁ p⟩ₖ}

instance binaryDiagonalMap.definable : ℒₛₑₜ-function₁[V] binaryDiagonalMap := by
  have hd : ℒₛₑₜ-relation[V] (fun f X ↦ ∀ p,
      p ∈ f ↔ p ∈ X ×ˢ (X ×ˢ X) ∧ kpair.π₂ p = ⟨kpair.π₁ p, kpair.π₁ p⟩ₖ) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = binaryDiagonalMap (v 1) ↔ _
  simp only [mem_ext_iff, binaryDiagonalMap, mem_sep_iff]

theorem binaryDiagonalMap_mem (X : V) : binaryDiagonalMap X ∈ (X ×ˢ X) ^ X := by
  apply mem_function.intro sep_subset
  intro x hx
  refine ⟨⟨x, x⟩ₖ, ?_, ?_⟩
  · simp only [mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
    exact ⟨⟨hx, hx, hx⟩, trivial⟩
  · intro p hp
    simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using (mem_sep_iff.mp hp).2

theorem binaryDiagonalMap_value {X x : V} (hx : x ∈ X) :
    (binaryDiagonalMap X) ‘ x = ⟨x, x⟩ₖ := by
  apply value_eq_of_kpair_mem (binaryDiagonalMap_mem X)
  simp only [binaryDiagonalMap, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  exact ⟨⟨hx, hx, hx⟩, trivial⟩

variable [V ⊧ₘ* 𝗭𝗙]

/-- The diagonal is continuous for every topological space. -/
theorem IsTopologicalSpace.binaryDiagonalMap_continuous {T : V} (hT : IsTopologicalSpace T) :
    IsContinuousMap (binaryDiagonalMap (Topology.space T)) T (binaryProductSpace T T) := by
  refine ⟨by simpa only [space_binaryProductSpace] using binaryDiagonalMap_mem (Topology.space T), ?_⟩
  intro A hA
  rw [topology_binaryProductSpace] at hA
  obtain ⟨_, hLocal⟩ := mem_basisTopology_iff.mp hA
  apply hT.basisTopology_subset (B := Topology.topology T) (subset_refl _)
  refine mem_basisTopology_iff.mpr ⟨fun x hx ↦ (mem_filterPreimage.mp hx).1, ?_⟩
  intro x hx
  obtain ⟨hxT, hxA⟩ := mem_filterPreimage.mp hx
  rw [binaryDiagonalMap_value hxT] at hxA
  obtain ⟨R, hR, hxxR, hRA⟩ := hLocal _ hxA
  obtain ⟨_, U, hU, W, hW, rfl⟩ := mem_sep_iff.mp hR
  obtain ⟨hxU, hxW⟩ := kpair_mem_iff.mp hxxR
  refine ⟨U ∩ W, hT.inter_mem hU hW, mem_inter_iff.mpr ⟨hxU, hxW⟩, ?_⟩
  intro y hy
  obtain ⟨hyU, hyW⟩ := mem_inter_iff.mp hy
  have hyT := hT.member_subset_space hU y hyU
  apply mem_filterPreimage.mpr
  refine ⟨hyT, ?_⟩
  rw [binaryDiagonalMap_value hyT]
  exact hRA _ (kpair_mem_iff.mpr ⟨hyU, hyW⟩)

end LO.FirstOrder.SetTheory
