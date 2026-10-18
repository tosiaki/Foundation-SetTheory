module

public import Foundation.FirstOrder.SetTheory.InternalProjectivePreimage
public import Foundation.FirstOrder.SetTheory.UniversalProjectiveExistence

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

instance IsUniversalFamily.definable : ℒₛₑₜ-relation₄[V] IsUniversalFamily := by
  unfold IsUniversalFamily
  definability

def IsInternalUniversalProjectiveSigma (R T n : V) : Prop :=
  R ∈ internalProjectiveSigma (binaryProductSpace T (baireSpace : V)) n ∧
    IsUniversalFamily R (Topology.space T) (Topology.space (baireSpace : V))
      (internalProjectiveSigma T n)

def IsInternalUniversalProjectivePi (R T n : V) : Prop :=
  R ∈ internalProjectivePi (binaryProductSpace T (baireSpace : V)) n ∧
    IsUniversalFamily R (Topology.space T) (Topology.space (baireSpace : V))
      (internalProjectivePi T n)

instance IsInternalUniversalProjectiveSigma.definable :
    ℒₛₑₜ-relation₃[V] IsInternalUniversalProjectiveSigma := by
  unfold IsInternalUniversalProjectiveSigma
  definability

theorem IsInternalUniversalProjectiveSigma.complement {R T n : V}
    (hR : IsInternalUniversalProjectiveSigma R T n) :
    IsInternalUniversalProjectivePi
      ((Topology.space T ×ˢ Topology.space (baireSpace : V)) \ R) T n := by
  constructor
  · apply mem_internalProjectivePi.mpr
    refine ⟨by simpa only [space_binaryProductSpace] using
      (show (Topology.space T ×ˢ Topology.space (baireSpace : V)) \ R ⊆
        Topology.space T ×ˢ Topology.space (baireSpace : V) from
        fun _ hx ↦ (mem_sdiff_iff.mp hx).1), ?_⟩
    have hSub := (mem_internalProjectiveSigma.mp hR.1).1
    rw [space_binaryProductSpace] at hSub ⊢
    rw [relativeComplement_involutive hSub]
    exact hR.1
  · exact hR.2.complement

theorem IsInternalUniversalProjectivePi.project {R T n : V}
    (hn : n ∈ (ω : V)) (hT : IsTopologicalSpace T)
    (hR : IsInternalUniversalProjectivePi R (binaryProductSpace T (baireSpace : V)) n) :
    IsInternalUniversalProjectiveSigma
      (universalProjection R (Topology.space T) (Topology.space (baireSpace : V))
        (Topology.space (baireSpace : V))) T (succ n) := by
  obtain ⟨g, hg, hv⟩ := exists_continuous_witnessParameterSwap hT
    baireSpace_isTopologicalSpace baireSpace_isTopologicalSpace
  have hProd := binaryProductSpace_isTopologicalSpace hT baireSpace_isTopologicalSpace
  have hPull := hg.internalProjectivePi_preimage hn
    (binaryProductSpace_isTopologicalSpace hProd baireSpace_isTopologicalSpace)
    (binaryProductSpace_isTopologicalSpace hProd baireSpace_isTopologicalSpace) hR.1
  constructor
  · rw [internalProjectiveSigma_succ hn, mem_projectionFamily]
    refine ⟨by rw [space_binaryProductSpace]; exact sep_subset, _, hPull, ?_⟩
    ext q
    constructor
    · intro hq
      obtain ⟨hqX, y, hy, hqy⟩ := mem_firstProjection.mp hq
      rw [space_binaryProductSpace] at hqX
      obtain ⟨x, hx, p, hp, rfl⟩ := mem_prod_iff.mp hqX
      have hr := (mem_filterPreimage.mp hqy).2
      rw [hv x hx p hp y hy] at hr
      exact pair_mem_universalProjection.mpr ⟨hx, hp, y, hy, hr⟩
    · intro hq
      have hqXP : q ∈ Topology.space T ×ˢ Topology.space (baireSpace : V) :=
        (mem_sep_iff.mp hq).1
      obtain ⟨x, hx, p, hp, rfl⟩ := mem_prod_iff.mp hqXP
      obtain ⟨_, _, y, hy, hr⟩ := pair_mem_universalProjection.mp hq
      have hxp : ⟨x, p⟩ₖ ∈ Topology.space (binaryProductSpace T (baireSpace : V)) := by
        rw [space_binaryProductSpace]; exact kpair_mem_iff.mpr ⟨hx, hp⟩
      apply mem_firstProjection.mpr
      refine ⟨hxp, y, hy, mem_filterPreimage.mpr ⟨?_, ?_⟩⟩
      · rw [space_binaryProductSpace]; exact kpair_mem_iff.mpr ⟨hxp, hy⟩
      · rwa [hv x hx p hp y hy]
  · have hUniv : IsUniversalFamily R
        (Topology.space T ×ˢ Topology.space (baireSpace : V))
        (Topology.space (baireSpace : V))
        (internalProjectivePi (binaryProductSpace T (baireSpace : V)) n) := by
      simpa only [space_binaryProductSpace] using hR.2
    rw [internalProjectiveSigma_succ hn]
    exact hUniv.projection

end LO.FirstOrder.SetTheory
