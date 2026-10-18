module

public import Foundation.FirstOrder.SetTheory.UniversalOpenSet

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A finite-prefix neighborhood in Baire space. -/
noncomputable def bairePrefixNeighborhood (c n : V) : V :=
  {b ∈ (ω : V) ^ (ω : V); ∀ i ∈ n, b ‘ i = c ‘ i}

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem mem_bairePrefixNeighborhood {b c n : V} :
    b ∈ bairePrefixNeighborhood c n ↔
      b ∈ (ω : V) ^ (ω : V) ∧ ∀ i ∈ n, b ‘ i = c ‘ i := mem_sep_iff

instance bairePrefixNeighborhood.definable : ℒₛₑₜ-function₂[V] bairePrefixNeighborhood := by
  have hd : ℒₛₑₜ-relation₃[V] (fun U c n ↦
      ∀ b, b ∈ U ↔ b ∈ (ω : V) ^ (ω : V) ∧ ∀ i ∈ n, b ‘ i = c ‘ i) := by definability
  apply hd.of_iff
  intro v
  change v 0 = bairePrefixNeighborhood (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, bairePrefixNeighborhood, mem_sep_iff]

theorem bairePrefixNeighborhood_open {c n : V}
    (hc : c ∈ (ω : V) ^ (ω : V)) (hn : n ∈ (ω : V)) :
    bairePrefixNeighborhood c n ∈ Topology.topology (baireSpace : V) := by
  let P : V → Prop := fun n ↦ bairePrefixNeighborhood c n ∈ Topology.topology (baireSpace : V)
  have hP : ℒₛₑₜ-predicate[V] P := by dsimp [P]; definability
  apply naturalNumber_induction (P := P) hP ?_ ?_ n hn
  · have heq : bairePrefixNeighborhood c (∅ : V) = Topology.space (baireSpace : V) := by
      rw [baireSpace_carrier_eq]
      ext b
      simp only [mem_bairePrefixNeighborhood]
      simp
    simpa only [P, zero_def, heq] using baireSpace_isTopologicalSpace.space_mem_topology (V := V)
  · intro m hm ih
    have hcm := range_subset_of_mem_function hc _ (value_mem_range hc hm)
    have heq : bairePrefixNeighborhood c (succ m) = bairePrefixNeighborhood c m ∩
        productCylinder (baireFamily : V) (ω : V) m {c ‘ m} := by
      ext b
      simp only [mem_bairePrefixNeighborhood, mem_inter_iff, mem_productCylinder_iff,
        ← space_baireSpace, baireSpace_carrier_eq, mem_singleton_iff]
      constructor
      · rintro ⟨hb, h⟩
        exact ⟨⟨hb, fun i hi ↦ h i (mem_succ_iff.mpr (Or.inr hi))⟩,
          hb, h m (mem_succ_self m)⟩
      · rintro ⟨⟨hb, h⟩, _, hbm⟩
        refine ⟨hb, fun i hi ↦ ?_⟩
        rcases mem_succ_iff.mp hi with rfl | hi
        · exact hbm
        · exact h i hi
    change bairePrefixNeighborhood c (succ m) ∈ Topology.topology (baireSpace : V)
    rw [heq]
    exact baireSpace_isTopologicalSpace.inter_mem ih (baire_coordinate_cylinder_open hm hcm)

end LO.FirstOrder.SetTheory
