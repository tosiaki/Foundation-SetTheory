module

public import Foundation.FirstOrder.SetTheory.CoordinateSubsetProducts
public import Foundation.FirstOrder.SetTheory.TopologicalPowers
public import Foundation.FirstOrder.SetTheory.FiniteDefinableChoice

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Products of members of a fixed coordinate family. -/
noncomputable def coordinateProductBasis (X I B : V) : V :=
  {U ∈ ℘ (X ^ I); ∃ K ∈ B ^ I, U = coordinateSubsetProduct X I K}

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem mem_coordinateProductBasis {X I B U : V} :
    U ∈ coordinateProductBasis X I B ↔
      ∃ K ∈ B ^ I, U = coordinateSubsetProduct X I K := by
  simp only [coordinateProductBasis, mem_sep_iff, mem_power_iff]
  exact ⟨fun h ↦ h.2, fun ⟨K, hK, he⟩ ↦
    ⟨he ▸ coordinateSubsetProduct_subset X I K, K, hK, he⟩⟩

instance coordinateProductBasis.definable : ℒₛₑₜ-function₃[V] coordinateProductBasis := by
  have hd : ℒₛₑₜ-relation₄[V] (fun U X I B ↦ ∀ Z,
    Z ∈ U ↔ ∃ K ∈ B ^ I, Z = coordinateSubsetProduct X I K) := by definability
  apply hd.of_iff
  intro v
  change v 0 = coordinateProductBasis (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_coordinateProductBasis]

/-- Finite products of bases are bases, using only finite witness selection. -/
theorem IsBasisOn.coordinateProduct {X I B : V}
    (hB : IsBasisOn B X) (hI : IsFinite I) :
    IsBasisOn (coordinateProductBasis X I B) (X ^ I) := by
  refine ⟨?_, ?_, ?_⟩
  · intro U hU
    obtain ⟨K, _, rfl⟩ := mem_coordinateProductBasis.mp hU
    exact mem_power_iff.mpr (coordinateSubsetProduct_subset X I K)
  · intro x hx
    obtain ⟨K, hK, hValues⟩ := exists_function_on_finite_of_definableRelation hI
      (P := fun i U ↦ x ‘ i ∈ U) (by definability) (by
        intro i hi
        exact hB.cover _ (range_subset_of_mem_function hx _ (value_mem_range hx hi)))
    exact ⟨coordinateSubsetProduct X I K,
      mem_coordinateProductBasis.mpr ⟨K, hK, rfl⟩,
      mem_coordinateSubsetProduct.mpr ⟨hx, hValues⟩⟩
  · intro U hU W hW x hx
    obtain ⟨K, hK, rfl⟩ := mem_coordinateProductBasis.mp hU
    obtain ⟨L, hL, rfl⟩ := mem_coordinateProductBasis.mp hW
    obtain ⟨hxK, hxL⟩ := mem_inter_iff.mp hx
    obtain ⟨M, hM, hValues⟩ := exists_function_on_finite_of_definableRelation hI
      (P := fun i Z ↦ x ‘ i ∈ Z ∧ Z ⊆ (K ‘ i) ∩ (L ‘ i)) (by definability) (by
        intro i hi
        exact hB.inter_refine
          (range_subset_of_mem_function hK _ (value_mem_range hK hi))
          (range_subset_of_mem_function hL _ (value_mem_range hL hi))
          (mem_inter_iff.mpr ⟨(mem_coordinateSubsetProduct.mp hxK).2 i hi,
            (mem_coordinateSubsetProduct.mp hxL).2 i hi⟩))
    refine ⟨coordinateSubsetProduct X I M,
      mem_coordinateProductBasis.mpr ⟨M, hM, rfl⟩,
      mem_coordinateSubsetProduct.mpr ⟨(mem_coordinateSubsetProduct.mp hxK).1,
        fun i hi ↦ (hValues i hi).1⟩, ?_⟩
    intro y hy
    obtain ⟨hySpace, hyValues⟩ := mem_coordinateSubsetProduct.mp hy
    exact mem_inter_iff.mpr
      ⟨mem_coordinateSubsetProduct.mpr ⟨hySpace, fun i hi ↦
          (mem_inter_iff.mp ((hValues i hi).2 _ (hyValues i hi))).1⟩,
        mem_coordinateSubsetProduct.mpr ⟨hySpace, fun i hi ↦
          (mem_inter_iff.mp ((hValues i hi).2 _ (hyValues i hi))).2⟩⟩

theorem coordinateProductBasis_cardLE_omega {X B n : V}
    (hB : B ≤# (ω : V)) (hn : n ∈ (ω : V)) :
    coordinateProductBasis X n B ≤# (ω : V) := by
  obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (B ^ n) (℘ (X ^ n)) (fun K ↦ coordinateSubsetProduct X n K) (by definability)
    (fun K _ ↦ mem_power_iff.mpr (coordinateSubsetProduct_subset X n K))
  have he : range g = coordinateProductBasis X n B := by
    ext U
    constructor
    · intro hU
      obtain ⟨K, hKU⟩ := mem_range_iff.mp hU
      have hK := (mem_of_mem_functions hg hKU).1
      exact mem_coordinateProductBasis.mpr ⟨K, hK, (hGraph K hK U).mp hKU⟩
    · intro hU
      obtain ⟨K, hK, rfl⟩ := mem_coordinateProductBasis.mp hU
      exact mem_range_iff.mpr ⟨K, (hGraph K hK _).mpr rfl⟩
  rw [← he]
  exact range_cardLE_omega_of_mem_function_of_cardLE_omega
    ((hB.function_base n).trans (finiteSequenceFunctions_cardLE_omega hn)) hg

/-- A scalar network which is a basis for some finer topology induces a
network on every finite native Cartesian power. It need not consist of
open sets in the original topology (half-open intervals are an example). -/
theorem topologicalPower_topology_subset_coordinateBasis {T I B : V}
    (hT : IsTopologicalSpace T) (hI : IsFinite I)
    (hB : IsBasisOn B (Topology.space T))
    (hRefine : ∀ U ∈ Topology.topology T, ∀ x ∈ U,
      ∃ Z ∈ B, x ∈ Z ∧ Z ⊆ U) :
    Topology.topology (topologicalPower T I) ⊆
      basisTopology (coordinateProductBasis (Topology.space T) I B)
        ((Topology.space T) ^ I) := by
  let F := constantTopologicalFamily T I
  let X := productSpace F I
  have hXEq : X = (Topology.space T) ^ I := by
    simpa only [topologicalPower, space_productTopologicalSpace, F, X] using
      space_topologicalPower (I := I) hT
  have hBasis := hB.coordinateProduct hI
  have hTop := hBasis.basisTopology_isTopology
  have hSub : productSubbasis F I ⊆
      basisTopology (coordinateProductBasis (Topology.space T) I B) X := by
    intro W hW
    obtain ⟨hWX, hSide⟩ := mem_productSubbasis_or_carrier_iff.mp hW
    apply mem_basisTopology_iff.mpr
    refine ⟨hWX, ?_⟩
    intro x hxW
    have hx : x ∈ (Topology.space T) ^ I := hXEq ▸ hWX x hxW
    rcases hSide with rfl | ⟨i, hi, U, hU, hWEq⟩
    · obtain ⟨Z, hZ, hxZ⟩ := hBasis.cover x hx
      refine ⟨Z, hZ, hxZ, ?_⟩
      intro y hy
      have hyX : y ∈ (Topology.space T) ^ I := hBasis.member_subset_space hZ y hy
      exact show y ∈ X from hXEq.symm ▸ hyX
    · have hUT : U ∈ Topology.topology T := by
        simpa only [F, constantTopologicalFamily_value hi, Topology.topology_mk] using hU
      have hxiU : x ‘ i ∈ U := (mem_productCylinder_iff.mp (hWEq ▸ hxW)).2
      obtain ⟨K, hK, hValues⟩ := exists_function_on_finite_of_definableRelation hI
        (Y := B) (P := fun j Z ↦ x ‘ j ∈ Z ∧ (j = i → Z ⊆ U)) (by definability) (by
          intro j hj
          by_cases he : j = i
          · subst j
            obtain ⟨Z, hZ, hxZ, hZU⟩ := hRefine U hUT (x ‘ i) hxiU
            exact ⟨Z, hZ, hxZ, fun _ ↦ hZU⟩
          · obtain ⟨Z, hZ, hxZ⟩ := hB.cover _
              (range_subset_of_mem_function hx _ (value_mem_range hx hj))
            exact ⟨Z, hZ, hxZ, fun h ↦ False.elim (he h)⟩)
      refine ⟨coordinateSubsetProduct (Topology.space T) I K,
        mem_coordinateProductBasis.mpr ⟨K, hK, rfl⟩,
        mem_coordinateSubsetProduct.mpr ⟨hx, fun j hj ↦ (hValues j hj).1⟩, ?_⟩
      intro y hy
      rw [hWEq]
      obtain ⟨hyFun, hyValues⟩ := mem_coordinateSubsetProduct.mp hy
      exact mem_productCylinder_iff.mpr
        ⟨(show y ∈ X from hXEq.symm ▸ hyFun), (hValues i hi).2 rfl _ (hyValues i hi)⟩
  have hTopX : IsTopologyOn
      (basisTopology (coordinateProductBasis (Topology.space T) I B) X) X := by
    simpa only [hXEq] using hTop
  have hResult := hTopX.subbasisTopology_subset_of_subset hSub
  simpa only [topologicalPower, topology_productTopologicalSpace, productTopology,
    F, X, hXEq] using hResult

omit [V ⊧ₘ* 𝗭𝗙] in
/-- A countable basis/network yields a countable family decomposition by
taking all its members contained in the open set, with no witness selection. -/
theorem mem_basisTopology_exists_countable_cover {B X U : V}
    (hB : B ≤# (ω : V)) (hU : U ∈ basisTopology B X) :
    ∃ H, H ⊆ B ∧ H ≤# (ω : V) ∧ ⋃ˢ H = U := by
  let H := {Z ∈ B; Z ⊆ U}
  have hHB : H ⊆ B := fun _ hZ ↦ (mem_sep_iff.mp hZ).1
  refine ⟨H, hHB, (cardLE_of_subset hHB).trans hB, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨Z, hZ, hxZ⟩ := mem_sUnion_iff.mp hx
    exact (mem_sep_iff.mp hZ).2 x hxZ
  · intro hx
    obtain ⟨Z, hZ, hxZ, hZU⟩ := (mem_basisTopology_iff.mp hU).2 x hx
    exact mem_sUnion_iff.mpr ⟨Z, mem_sep_iff.mpr ⟨hZ, hZU⟩, hxZ⟩

end LO.FirstOrder.SetTheory
