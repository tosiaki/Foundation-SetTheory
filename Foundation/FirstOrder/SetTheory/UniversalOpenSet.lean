module

public import Foundation.FirstOrder.SetTheory.UniversalOpenCodes
public import Foundation.FirstOrder.SetTheory.BinaryProductTopology

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem baireSpace_carrier_eq :
    Topology.space (baireSpace : V) = (ω : V) ^ (ω : V) := by
  rw [space_baireSpace, baireFamily, productSpace_constantDiscreteFamily_omega]

/-- Fixing one coordinate of a Baire parameter is an open condition. -/
theorem baire_coordinate_cylinder_open {n k : V} (hn : n ∈ (ω : V))
    (hk : k ∈ (ω : V)) :
    productCylinder (baireFamily : V) (ω : V) n {k} ∈
      Topology.topology (baireSpace : V) := by
  have hF := baireFamily_isTopologicalFamilyOn (V := V)
  rw [topology_baireSpace, productTopology]
  apply (hF.productSubbasis_isSubbasis (inferInstance : IsNonempty (ω : V))).mem_subbasisTopology
  apply hF.productCylinder_mem_subbasis hn
  simpa only [baireFamily, constantDiscreteFamily_value _ _ _ hn,
    topology_discreteSpace, discreteTopology, mem_power_iff, singleton_subset_iff_mem] using hk

/-- The coding relation is jointly open, not merely open in each section. -/
theorem IsBasisFor.universalOpenCodeRelation_open {T e B : V}
    (hT : IsTopologicalSpace T) (hB : IsBasisFor T B) :
    universalOpenCodeRelation (Topology.space T) e B ∈
      Topology.topology (binaryProductSpace T (baireSpace : V)) := by
  apply mem_binaryProductSpace_of_local_rectangles hT baireSpace_isTopologicalSpace
  · rw [baireSpace_carrier_eq]
    exact sep_subset
  · intro x hx y hy hxy
    obtain ⟨_, hyFun, n, hn, hxn⟩ := pair_mem_universalOpenCodeRelation.mp hxy
    have hk : y ‘ n ∈ (ω : V) :=
      range_subset_of_mem_function hyFun _ (value_mem_range hyFun hn)
    refine ⟨basisCodeValue e B (y ‘ n), hB.basisCodeValue_open hT _,
      productCylinder (baireFamily : V) (ω : V) n {y ‘ n},
      baire_coordinate_cylinder_open hn hk, hxn, ?_, ?_⟩
    · exact mem_productCylinder_iff.mpr ⟨by simpa only [space_baireSpace] using hy, by simp⟩
    · intro p hp
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hp
      obtain ⟨hbSpace, hbEq⟩ := mem_productCylinder_iff.mp hb
      have hbFun : b ∈ (ω : V) ^ (ω : V) := by
        simpa only [← space_baireSpace, baireSpace_carrier_eq] using hbSpace
      have hEq : b ‘ n = y ‘ n := by simpa only [mem_singleton_iff] using hbEq
      exact pair_mem_universalOpenCodeRelation.mpr
        ⟨hT.member_subset_space (hB.basisCodeValue_open hT _) a ha,
          hbFun, n, hn, by simpa only [hEq] using ha⟩

/-- The open universal-set theorem, with parameters in Baire space, in ZF. -/
theorem IsSecondCountable.exists_universal_open {T : V}
    (hT : IsTopologicalSpace T) (hSecond : IsSecondCountable T) :
    ∃ R ∈ Topology.topology (binaryProductSpace T (baireSpace : V)),
      ∀ U ∈ Topology.topology T, ∃ y ∈ Topology.space (baireSpace : V),
        relationSection R (Topology.space T) y = U := by
  obtain ⟨B, ⟨e, he, hi⟩, hB⟩ := hSecond.exists_countable_basis
  refine ⟨universalOpenCodeRelation (Topology.space T) e B,
    hB.universalOpenCodeRelation_open hT, ?_⟩
  intro U hU
  simpa only [baireSpace_carrier_eq] using
    hB.exists_universalOpenCode_parameter hT he hi hU

theorem baireSpace_exists_universal_open :
    ∃ R ∈ Topology.topology (binaryProductSpace (baireSpace : V) baireSpace),
      ∀ U ∈ Topology.topology (baireSpace : V), ∃ y ∈ Topology.space (baireSpace : V),
        relationSection R (Topology.space (baireSpace : V)) y = U := by
  have hSecond : IsSecondCountable (baireSpace : V) := by
    simpa only [baireMetricSpace_topologicalSpace_eq] using
      (baireMetricSpace_isPolishMetricSpace (V := V)).secondCountable
  exact hSecond.exists_universal_open baireSpace_isTopologicalSpace

end LO.FirstOrder.SetTheory
