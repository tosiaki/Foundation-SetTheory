module

public import Foundation.FirstOrder.SetTheory.TopologicalPowers

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The canonical map appending the second component to a finite tuple. -/
noncomputable def topologicalPowerAppendMap (T n : V) : V :=
  {q ∈ (((Topology.space T) ^ n) ×ˢ Topology.space T) ×ˢ
      ((Topology.space T) ^ succ n);
    kpair.π₂ q = functionAppend (kpair.π₁ (kpair.π₁ q)) n
      (kpair.π₂ (kpair.π₁ q))}

instance topologicalPowerAppendMap.definable :
    ℒₛₑₜ-function₂[V] topologicalPowerAppendMap := by
  have hd : ℒₛₑₜ-relation₃[V] (fun g T n ↦ ∀ q,
    q ∈ g ↔ q ∈ (((Topology.space T) ^ n) ×ˢ Topology.space T) ×ˢ
        ((Topology.space T) ^ succ n) ∧
      kpair.π₂ q = functionAppend (kpair.π₁ (kpair.π₁ q)) n
        (kpair.π₂ (kpair.π₁ q))) := by definability
  apply hd.of_iff
  intro v
  change v 0 = topologicalPowerAppendMap (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, topologicalPowerAppendMap, mem_sep_iff]

theorem topologicalPowerAppendMap_mem (T n : V) :
    topologicalPowerAppendMap T n ∈
      ((Topology.space T) ^ succ n) ^ (((Topology.space T) ^ n) ×ˢ Topology.space T) := by
  apply mem_function.intro sep_subset
  intro p hp
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hp
  refine ⟨functionAppend x n y, ?_, ?_⟩
  · simp only [mem_sep_iff, kpair_mem_iff,
      kpair.π₁_kpair, kpair.π₂_kpair]
    exact ⟨⟨⟨hx, hy⟩, functionAppend_mem_function hx hy⟩, trivial⟩
  · intro z hz
    simpa only [topologicalPowerAppendMap, mem_sep_iff,
      kpair.π₁_kpair, kpair.π₂_kpair] using (mem_sep_iff.mp hz).2

theorem topologicalPowerAppendMap_value {T n x y : V}
    (hx : x ∈ (Topology.space T) ^ n) (hy : y ∈ Topology.space T) :
    (topologicalPowerAppendMap T n) ‘ ⟨x, y⟩ₖ = functionAppend x n y := by
  apply value_eq_of_kpair_mem (topologicalPowerAppendMap_mem T n)
  simp only [topologicalPowerAppendMap, mem_sep_iff, kpair_mem_iff,
    kpair.π₁_kpair, kpair.π₂_kpair]
  exact ⟨⟨⟨hx, hy⟩, functionAppend_mem_function hx hy⟩, trivial⟩

/-- Appending a coordinate is continuous in the native function-coded
product topology, uniformly including the empty initial tuple. -/
theorem topologicalPowerAppendMap_continuous {T n : V}
    (hT : IsTopologicalSpace T) :
    IsContinuousMap (topologicalPowerAppendMap T n)
      (binaryProductSpace (topologicalPower T n) T) (topologicalPower T (succ n)) := by
  let F := constantTopologicalFamily T (succ n)
  let S := binaryProductSpace (topologicalPower T n) T
  have hS : IsTopologicalSpace S :=
    binaryProductSpace_isTopologicalSpace (topologicalPower_isTopologicalSpace T n) hT
  have hMap : topologicalPowerAppendMap T n ∈
      (Topology.space (topologicalPower T (succ n))) ^ (Topology.space S) := by
    simpa only [S, space_binaryProductSpace, space_topologicalPower hT] using
      topologicalPowerAppendMap_mem T n
  apply isContinuousMap_of_subbasis (B := productSubbasis F (succ n)) hS hMap
  · simp only [topologicalPower, topology_productTopologicalSpace,
      space_productTopologicalSpace, F, productTopology]
  · intro A hA
    simpa only [topologicalPower, space_productTopologicalSpace, F] using
      mem_power_iff.mpr (mem_productSubbasis_or_carrier_iff.mp hA).1
  · intro A hA
    obtain ⟨_, hCarrier | ⟨i, hi, U, hU, rfl⟩⟩ :=
      mem_productSubbasis_or_carrier_iff.mp hA
    · have he : filterPreimage (topologicalPowerAppendMap T n) (Topology.space S) A =
          Topology.space S := by
        ext p
        constructor
        · exact fun hp ↦ (mem_filterPreimage.mp hp).1
        · intro hp
          refine mem_filterPreimage.mpr ⟨hp, ?_⟩
          rw [hCarrier]
          have hv := range_subset_of_mem_function hMap _ (value_mem_range hMap hp)
          simpa only [topologicalPower, space_productTopologicalSpace, F] using hv
      rw [he]
      exact hS.space_mem_topology
    · have hUT : U ∈ Topology.topology T := by
        simpa only [F, constantTopologicalFamily_value hi, Topology.topology_mk] using hU
      rcases mem_succ_iff.mp hi with heq | hiOld
      · subst i
        have he : filterPreimage (topologicalPowerAppendMap T n) (Topology.space S)
            (productCylinder F (succ n) n U) =
          (Topology.space (topologicalPower T n)) ×ˢ U := by
          ext p
          constructor
          · intro hp
            obtain ⟨hpS, hpC⟩ := mem_filterPreimage.mp hp
            obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp
              (by simpa only [S, space_binaryProductSpace] using hpS)
            have hxFun : x ∈ (Topology.space T) ^ n := by
              simpa only [space_topologicalPower hT] using hx
            have hv := (mem_productCylinder_iff.mp hpC).2
            rw [topologicalPowerAppendMap_value hxFun hy,
              functionAppend_value_last hxFun hy] at hv
            exact kpair_mem_iff.mpr ⟨hx, hv⟩
          · intro hp
            obtain ⟨x, hx, y, hyU, rfl⟩ := mem_prod_iff.mp hp
            have hy := hT.member_subset_space hUT y hyU
            have hxFun : x ∈ (Topology.space T) ^ n := by
              simpa only [space_topologicalPower hT] using hx
            have hpS : ⟨x, y⟩ₖ ∈ Topology.space S := by
              simpa only [S, space_binaryProductSpace] using kpair_mem_iff.mpr ⟨hx, hy⟩
            refine mem_filterPreimage.mpr ⟨hpS, mem_productCylinder_iff.mpr ⟨?_, ?_⟩⟩
            · have hv := range_subset_of_mem_function hMap _ (value_mem_range hMap hpS)
              simpa only [topologicalPower, space_productTopologicalSpace, F] using hv
            · simpa only [topologicalPowerAppendMap_value hxFun hy,
                functionAppend_value_last hxFun hy] using hyU
        rw [he]
        simpa only [S, topology_binaryProductSpace] using
          (binaryProductBasis_isBasis (topologicalPower_isTopologicalSpace T n) hT).mem_basisTopology
            (rectangle_mem_binaryProductBasis
            (topologicalPower_isTopologicalSpace T n) hT
            (topologicalPower_isTopologicalSpace T n).space_mem_topology hUT)
      · let G := constantTopologicalFamily T n
        let W := productCylinder G n i U
        have hG : IsTopologicalFamilyOn G n := constantTopologicalFamily_isTopologicalFamily hT
        have hW : W ∈ Topology.topology (topologicalPower T n) := by
          unfold topologicalPower
          rw [topology_productTopologicalSpace]
          change W ∈ subbasisTopology (productSubbasis G n) (productSpace G n)
          exact (productSubbasis_isSubbasis_unconditional G n).mem_subbasisTopology
            (hG.productCylinder_mem_subbasis hiOld
              (by simpa only [G, constantTopologicalFamily_value hiOld,
                Topology.topology_mk] using hUT))
        have he : filterPreimage (topologicalPowerAppendMap T n) (Topology.space S)
            (productCylinder F (succ n) i U) = W ×ˢ Topology.space T := by
          ext p
          constructor
          · intro hp
            obtain ⟨hpS, hpC⟩ := mem_filterPreimage.mp hp
            obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp
              (by simpa only [S, space_binaryProductSpace] using hpS)
            have hxFun : x ∈ (Topology.space T) ^ n := by
              simpa only [space_topologicalPower hT] using hx
            have hv := (mem_productCylinder_iff.mp hpC).2
            rw [topologicalPowerAppendMap_value hxFun hy,
              functionAppend_value_old hxFun hy hiOld] at hv
            refine kpair_mem_iff.mpr ⟨mem_productCylinder_iff.mpr ⟨?_, hv⟩, hy⟩
            simpa only [topologicalPower, space_productTopologicalSpace, G] using hx
          · intro hp
            obtain ⟨x, hxW, y, hy, rfl⟩ := mem_prod_iff.mp hp
            obtain ⟨hxG, hxi⟩ := mem_productCylinder_iff.mp hxW
            have hx : x ∈ Topology.space (topologicalPower T n) := by
              simpa only [topologicalPower, space_productTopologicalSpace, G] using hxG
            have hxFun : x ∈ (Topology.space T) ^ n := by
              simpa only [space_topologicalPower hT] using hx
            have hpS : ⟨x, y⟩ₖ ∈ Topology.space S := by
              simpa only [S, space_binaryProductSpace] using kpair_mem_iff.mpr ⟨hx, hy⟩
            refine mem_filterPreimage.mpr ⟨hpS, mem_productCylinder_iff.mpr ⟨?_, ?_⟩⟩
            · have hv := range_subset_of_mem_function hMap _ (value_mem_range hMap hpS)
              simpa only [topologicalPower, space_productTopologicalSpace, F] using hv
            · simpa only [topologicalPowerAppendMap_value hxFun hy,
                functionAppend_value_old hxFun hy hiOld] using hxi
        rw [he]
        simpa only [S, topology_binaryProductSpace] using
          (binaryProductBasis_isBasis (topologicalPower_isTopologicalSpace T n) hT).mem_basisTopology
            (rectangle_mem_binaryProductBasis
            (topologicalPower_isTopologicalSpace T n) hT hW hT.space_mem_topology)

end LO.FirstOrder.SetTheory
