module

public import Foundation.FirstOrder.SetTheory.BinaryProductContinuous

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsContinuousMap.closed_preimage {f S T A : V}
    (hf : IsContinuousMap f S T) (hA : IsClosed T A) :
    IsClosed S (filterPreimage f (Topology.space S) A) := by
  refine ⟨fun x hx ↦ (mem_filterPreimage.mp hx).1, ?_⟩
  rw [← filterPreimage_complement hf.1]
  exact hf.2 _ hA.2

/-- The reversed graph is closed when the target is Hausdorff. No choice
axiom is required, and no separation assumption on the source is needed. -/
theorem IsContinuousMap.inverse_isClosed {f S T : V}
    (hf : IsContinuousMap f S T) (hS : IsTopologicalSpace S)
    (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T) :
    IsClosed (binaryProductSpace T S) (inverse f) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    obtain ⟨y, x, hyx, rfl⟩ := mem_inverse_iff.mp hp
    rw [space_binaryProductSpace]
    obtain ⟨hy, hx⟩ := mem_of_mem_functions hf.1 hyx
    exact kpair_mem_iff.mpr ⟨hx, hy⟩
  · apply mem_binaryProductSpace_of_local_rectangles hT hS
    · intro p hp
      simpa only [space_binaryProductSpace] using (mem_sdiff_iff.mp hp).1
    · intro x hx y hy hxy
      have hfy := range_subset_of_mem_function hf.1 _ (value_mem_range hf.1 hy)
      have hne : x ≠ f ‘ y := by
        intro heq
        obtain ⟨z, _, hyz⟩ := exists_of_mem_function hf.1 y hy
        have hz := value_eq_of_kpair_mem hf.1 hyz
        have : ⟨x, y⟩ₖ ∈ inverse f := by
          apply kpair_mem_inverse_iff.mpr
          simpa only [← hz, ← heq] using hyz
        exact (mem_sdiff_iff.mp hxy).2 this
      obtain ⟨U, hU, hxU, W, hW, hfyW, hUW⟩ :=
        hHaus.exists_disjoint_open hx hfy hne
      refine ⟨U, hU, filterPreimage f (Topology.space S) W, hf.2 _ hW,
        hxU, mem_filterPreimage.mpr ⟨hy, hfyW⟩, ?_⟩
      intro p hp
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hp
      obtain ⟨hbS, hfbW⟩ := mem_filterPreimage.mp hb
      refine mem_sdiff_iff.mpr ⟨?_, ?_⟩
      · rw [space_binaryProductSpace]
        exact kpair_mem_iff.mpr ⟨hT.member_subset_space hU a ha, hbS⟩
      · intro hgraph
        have heq := value_eq_of_kpair_mem hf.1 (kpair_mem_inverse_iff.mp hgraph)
        have : a ∈ U ∩ W := mem_inter_iff.mpr ⟨ha, by simpa only [heq] using hfbW⟩
        rw [hUW] at this
        exact not_mem_empty this

end LO.FirstOrder.SetTheory
