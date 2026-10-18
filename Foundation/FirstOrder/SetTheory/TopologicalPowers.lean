module

public import Foundation.FirstOrder.SetTheory.ContinuousSubbasis
public import Foundation.FirstOrder.SetTheory.BinaryProductTopology
public import Foundation.FirstOrder.SetTheory.FunctionSuccessorExtension

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A constant family of canonical topological-space pairs. -/
noncomputable def constantTopologicalFamily (T I : V) : V :=
  I ×ˢ {Topology.mk (Topology.space T) (Topology.topology T)}

instance constantTopologicalFamily.definable :
    ℒₛₑₜ-function₂[V] constantTopologicalFamily := by
  unfold constantTopologicalFamily
  definability

omit [V ⊧ₘ* 𝗭𝗙] in
theorem constantTopologicalFamily_mem_function (T I : V) :
    constantTopologicalFamily T I ∈
      ({Topology.mk (Topology.space T) (Topology.topology T)} : V) ^ I :=
  constantSingletonFamily_mem_function _ _

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem constantTopologicalFamily_value {T I i : V} (hi : i ∈ I) :
    (constantTopologicalFamily T I) ‘ i =
      Topology.mk (Topology.space T) (Topology.topology T) :=
  constantSingletonFamily_value _ _ _ hi

omit [V ⊧ₘ* 𝗭𝗙] in
theorem constantTopologicalFamily_isTopologicalFamily {T I : V}
    (hT : IsTopologicalSpace T) :
    IsTopologicalFamilyOn (constantTopologicalFamily T I) I := by
  have hf := constantTopologicalFamily_mem_function T I
  refine ⟨IsFunction.of_mem hf, domain_eq_of_mem_function hf, ?_⟩
  intro i hi
  rw [constantTopologicalFamily_value hi]
  refine ⟨by simp, ?_⟩
  simpa only [IsTopologicalSpace, Topology.space_mk, Topology.topology_mk] using hT

/-- Function-coded Cartesian powers, with the product topology. The empty
power has its usual singleton carrier and topology. -/
noncomputable def topologicalPower (T I : V) : V :=
  productTopologicalSpace (constantTopologicalFamily T I) I

instance topologicalPower.definable : ℒₛₑₜ-function₂[V] topologicalPower := by
  unfold topologicalPower
  definability

omit [V ⊧ₘ* 𝗭𝗙] in
theorem space_topologicalPower {T I : V} (hT : IsTopologicalSpace T) :
    Topology.space (topologicalPower T I) = (Topology.space T) ^ I := by
  let F := constantTopologicalFamily T I
  have hF : IsTopologicalFamilyOn F I := constantTopologicalFamily_isTopologicalFamily hT
  unfold topologicalPower
  rw [space_productTopologicalSpace]
  change productSpace F I = (Topology.space T) ^ I
  ext f
  constructor
  · intro hf
    obtain ⟨hf, hValues⟩ := mem_productSpace_iff.mp hf
    refine mem_function.intro ?_ (exists_unique_of_mem_function hf)
    intro p hp
    obtain ⟨i, hi, y, _, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hf p hp)
    have hy := hValues i hi
    have he : f ‘ i = y := value_eq_of_kpair_mem hf hp
    simpa only [F, constantTopologicalFamily_value hi, Topology.space_mk, he]
      using kpair_mem_iff.mpr ⟨hi, hy⟩
  · intro hf
    refine mem_productSpace_iff.mpr ⟨?_, ?_⟩
    · refine mem_function.intro ?_ (exists_unique_of_mem_function hf)
      intro p hp
      obtain ⟨i, hi, y, hy, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hf p hp)
      refine kpair_mem_iff.mpr ⟨hi, hF.mem_indexedSpaceUnion hi ?_⟩
      simpa only [F, constantTopologicalFamily_value hi, Topology.space_mk] using hy
    · intro i hi
      have hy := range_subset_of_mem_function hf _ (value_mem_range hf hi)
      simpa only [F, constantTopologicalFamily_value hi, Topology.space_mk] using hy

theorem topologicalPower_isTopologicalSpace (T I : V) :
    IsTopologicalSpace (topologicalPower T I) :=
  productTopologicalSpace_isTopologicalSpace_unconditional _ _

end LO.FirstOrder.SetTheory
