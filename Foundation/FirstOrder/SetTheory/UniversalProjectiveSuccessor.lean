module

public import Foundation.FirstOrder.SetTheory.UniversalProjectiveSets
public import Foundation.FirstOrder.SetTheory.BinaryCoordinateMaps
public import Foundation.FirstOrder.SetTheory.ProjectiveContinuousPreimage

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Exchange witness and parameter coordinates without changing the point. -/
theorem exists_continuous_witnessParameterSwap {S P Y : V}
    (hS : IsTopologicalSpace S) (hP : IsTopologicalSpace P)
    (hY : IsTopologicalSpace Y) :
    ∃ g, IsContinuousMap g (binaryProductSpace (binaryProductSpace S P) Y)
        (binaryProductSpace (binaryProductSpace S Y) P) ∧
      ∀ x ∈ Topology.space S, ∀ p ∈ Topology.space P, ∀ y ∈ Topology.space Y,
        g ‘ ⟨⟨x, p⟩ₖ, y⟩ₖ = ⟨⟨x, y⟩ₖ, p⟩ₖ := by
  let X := Topology.space S
  let Q := Topology.space P
  let Z := Topology.space Y
  let a := binaryCoordinateMap true (X ×ˢ Q) Z
  let b := binaryCoordinateMap false (X ×ˢ Q) Z
  let c := binaryCoordinateMap true X Q
  let d := binaryCoordinateMap false X Q
  have ha : IsContinuousMap a (binaryProductSpace (binaryProductSpace S P) Y)
      (binaryProductSpace S P) := by
    simpa only [a, X, Q, Z, if_true, space_binaryProductSpace] using
      binaryCoordinateMap_continuous true (binaryProductSpace_isTopologicalSpace hS hP) hY
  have hb : IsContinuousMap b (binaryProductSpace (binaryProductSpace S P) Y) Y := by
    simpa only [b, X, Q, Z, Bool.false_eq_true, if_false, space_binaryProductSpace] using
      binaryCoordinateMap_continuous false (binaryProductSpace_isTopologicalSpace hS hP) hY
  have hc : IsContinuousMap c (binaryProductSpace S P) S := by
    simpa only [c, X, Q, if_true] using binaryCoordinateMap_continuous true hS hP
  have hd : IsContinuousMap d (binaryProductSpace S P) P := by
    simpa only [d, X, Q, Bool.false_eq_true, if_false] using binaryCoordinateMap_continuous false hS hP
  let D := Topology.space (binaryProductSpace (binaryProductSpace S P) Y)
  have hD := binaryProductSpace_isTopologicalSpace
    (binaryProductSpace_isTopologicalSpace hS hP) hY
  let e := binaryPairMap D X Z (compose a c) b
  have he : IsContinuousMap e (binaryProductSpace (binaryProductSpace S P) Y)
      (binaryProductSpace S Y) := (ha.comp hc).pair_continuous hb hD
  let g := binaryPairMap D (Topology.space (binaryProductSpace S Y)) Q e (compose a d)
  have hg : IsContinuousMap g (binaryProductSpace (binaryProductSpace S P) Y)
      (binaryProductSpace (binaryProductSpace S Y) P) := by
    simpa only [g, D, Q] using
      he.pair_continuous (ha.comp hd) hD
  refine ⟨g, hg, ?_⟩
  intro x hx p hp y hy
  have hxp : ⟨x, p⟩ₖ ∈ X ×ˢ Q := kpair_mem_iff.mpr ⟨hx, hp⟩
  have ht : ⟨⟨x, p⟩ₖ, y⟩ₖ ∈ D := by
    simp only [D, space_binaryProductSpace, kpair_mem_iff]
    exact ⟨⟨hx, hp⟩, hy⟩
  dsimp only [g]
  rw [binaryPairMap_value he.1 (ha.comp hd).1 ht]
  dsimp only [e]
  rw [binaryPairMap_value (ha.comp hc).1 hb.1 ht]
  rw [value_compose_eq ha.1 hc.1 ht, value_compose_eq ha.1 hd.1 ht]
  dsimp only [a, b, c, d]
  rw [binaryCoordinateMap_value true hxp hy, binaryCoordinateMap_value false hxp hy]
  simp only [if_true, Bool.false_eq_true, if_false]
  rw [binaryCoordinateMap_value true hx hp, binaryCoordinateMap_value false hx hp]
  rfl

theorem IsUniversalProjectivePi.project {R T : V} {n : ℕ}
    (hT : IsTopologicalSpace T)
    (hR : IsUniversalProjectivePi R (binaryProductSpace T (baireSpace : V)) n) :
    IsUniversalProjectiveSigma
      (universalProjection R (Topology.space T) (Topology.space (baireSpace : V))
        (Topology.space (baireSpace : V))) T (n + 1) := by
  obtain ⟨g, hg, hv⟩ := exists_continuous_witnessParameterSwap hT
    baireSpace_isTopologicalSpace baireSpace_isTopologicalSpace
  have hProd := binaryProductSpace_isTopologicalSpace hT baireSpace_isTopologicalSpace
  have hPull := hg.projectivePi_preimage
    (binaryProductSpace_isTopologicalSpace hProd baireSpace_isTopologicalSpace)
    (binaryProductSpace_isTopologicalSpace hProd baireSpace_isTopologicalSpace) hR.1
  constructor
  · apply mem_projectiveSigma_succ.mpr
    refine ⟨_, hPull, ?_⟩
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
        (projectivePi n (binaryProductSpace T (baireSpace : V))) := by
      simpa only [space_binaryProductSpace] using hR.2
    have hu := hUniv.projection
    rw [projectiveSigma_succ]
    simpa only [space_binaryProductSpace] using hu

end LO.FirstOrder.SetTheory
