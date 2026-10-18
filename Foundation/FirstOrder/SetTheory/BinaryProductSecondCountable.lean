module

public import Foundation.FirstOrder.SetTheory.BinaryProductTopology

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Countable rectangle bases give second countability of binary products
in ZF: their image is countable without selecting an inverse globally. -/
theorem IsSecondCountable.binaryProduct {S T : V}
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T)
    (hSC : IsSecondCountable S) (hTC : IsSecondCountable T) :
    IsSecondCountable (binaryProductSpace S T) := by
  obtain ⟨B, hBc, hB⟩ := hSC
  obtain ⟨C, hCc, hC⟩ := hTC
  obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (B ×ˢ C) (℘ (Topology.space S ×ˢ Topology.space T))
    (fun p ↦ kpair.π₁ p ×ˢ kpair.π₂ p) (by definability) (by
      intro p hp
      obtain ⟨U, hU, W, hW, rfl⟩ := mem_prod_iff.mp hp
      simp only [kpair.π₁_kpair, kpair.π₂_kpair]
      exact mem_power_iff.mpr (prod_subset_prod_of_subset
        (hS.member_subset_space (hB.mem_topology hU))
        (hT.member_subset_space (hC.mem_topology hW))))
  have hBasis : IsBasisFor (binaryProductSpace S T) (binaryProductBasis S T) :=
    ⟨by simpa only [space_binaryProductSpace] using binaryProductBasis_isBasis hS hT,
      by simp only [topology_binaryProductSpace, space_binaryProductSpace]⟩
  refine ⟨range g, range_cardLE_omega_of_mem_function_of_cardLE_omega
    (prod_cardLE_omega_of_cardLE_omega hBc hCc) hg, hBasis.refined ?_ ?_⟩
  · intro R hR
    obtain ⟨p, hpR⟩ := mem_range_iff.mp hR
    obtain ⟨U, hU, W, hW, rfl⟩ := mem_prod_iff.mp (mem_of_mem_functions hg hpR).1
    have he : R = U ×ˢ W := by
      simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using
        (hGraph _ (kpair_mem_iff.mpr ⟨hU, hW⟩) R).mp hpR
    rw [he]
    exact hBasis.mem_topology (rectangle_mem_binaryProductBasis hS hT
      (hB.mem_topology hU) (hC.mem_topology hW))
  · intro R hR p hp
    obtain ⟨_, U, hU, W, hW, rfl⟩ := mem_sep_iff.mp hR
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hp
    obtain ⟨U', hU', hx', hsubU⟩ := hB.exists_subset_of_open hU hx
    obtain ⟨W', hW', hy', hsubW⟩ := hC.exists_subset_of_open hW hy
    refine ⟨U' ×ˢ W', ?_, kpair_mem_iff.mpr ⟨hx', hy'⟩,
      prod_subset_prod_of_subset hsubU hsubW⟩
    apply mem_range_of_kpair_mem
    exact (hGraph _ (kpair_mem_iff.mpr ⟨hU', hW'⟩) _).mpr (by
      simp only [kpair.π₁_kpair, kpair.π₂_kpair])

end LO.FirstOrder.SetTheory
