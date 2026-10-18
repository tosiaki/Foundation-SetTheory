module

public import Foundation.FirstOrder.SetTheory.BinaryFirstContinuous
public import Foundation.FirstOrder.SetTheory.ProjectiveHierarchy

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsContinuousMap.projectiveSigma_preimage (n : ℕ) {f S T A : V}
    (hf : IsContinuousMap f S T) (hS : IsTopologicalSpace S)
    (hT : IsTopologicalSpace T) (hA : A ∈ projectiveSigma n T) :
    filterPreimage f (Topology.space S) A ∈ projectiveSigma n S := by
  induction n generalizing f S T A with
  | zero =>
    obtain ⟨C, hC, rfl⟩ := mem_projectiveSigma_zero.mp hA
    apply mem_projectiveSigma_zero.mpr
    refine ⟨_, (hf.binaryFirstMap hS baireSpace_isTopologicalSpace).closed_preimage hC, ?_⟩
    simpa only [space_binaryProductSpace] using
      firstProjection_binaryFirstMap_preimage (Z := Topology.space (baireSpace : V))
        (R := C) hf.1
  | succ n ih =>
    obtain ⟨C, hC, rfl⟩ := mem_projectiveSigma_succ.mp hA
    let g := LO.FirstOrder.SetTheory.binaryFirstMap (Topology.space S) (Topology.space T)
      (Topology.space (baireSpace : V)) f
    have hg : IsContinuousMap g (binaryProductSpace S (baireSpace : V))
        (binaryProductSpace T (baireSpace : V)) :=
      hf.binaryFirstMap hS baireSpace_isTopologicalSpace
    have hComp := ih hg
      (binaryProductSpace_isTopologicalSpace hS baireSpace_isTopologicalSpace)
      (binaryProductSpace_isTopologicalSpace hT baireSpace_isTopologicalSpace)
      (projectivePi_complement hC)
    have hPull : filterPreimage g
        (Topology.space (binaryProductSpace S (baireSpace : V))) C ∈
        projectivePi n (binaryProductSpace S (baireSpace : V)) := by
      apply mem_projectivePi.mpr
      refine ⟨fun _ hx ↦ (mem_filterPreimage.mp hx).1, ?_⟩
      rw [← filterPreimage_complement hg.1]
      exact hComp
    apply mem_projectiveSigma_succ.mpr
    refine ⟨_, hPull, ?_⟩
    simpa only [space_binaryProductSpace, g] using
      firstProjection_binaryFirstMap_preimage (Z := Topology.space (baireSpace : V))
        (R := C) hf.1

theorem IsContinuousMap.projectivePi_preimage {n : ℕ} {f S T A : V}
    (hf : IsContinuousMap f S T) (hS : IsTopologicalSpace S)
    (hT : IsTopologicalSpace T) (hA : A ∈ projectivePi n T) :
    filterPreimage f (Topology.space S) A ∈ projectivePi n S := by
  apply mem_projectivePi.mpr
  refine ⟨fun _ hx ↦ (mem_filterPreimage.mp hx).1, ?_⟩
  rw [← filterPreimage_complement hf.1]
  exact hf.projectiveSigma_preimage n hS hT (projectivePi_complement hA)

end LO.FirstOrder.SetTheory
