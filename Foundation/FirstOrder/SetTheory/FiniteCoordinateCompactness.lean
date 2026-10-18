module

public import Foundation.FirstOrder.SetTheory.CoordinateSubsetProducts
public import Foundation.FirstOrder.SetTheory.TopologicalPowerAppend
public import Foundation.FirstOrder.SetTheory.BinaryProductCompactness
public import Foundation.FirstOrder.SetTheory.CompactContinuousMaps

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A finite function-coded product of compact coordinate subsets is compact
in the ambient Cartesian-power topology. The successor step is a continuous
append image of a compact binary product; dimension zero is a singleton.
No internal choice principle is used. -/
theorem coordinateSubsetProduct_isCompactSubset {T n K : V}
    (hT : IsTopologicalSpace T) (hn : n ∈ (ω : V))
    (hK : K ∈ (℘ (Topology.space T)) ^ n)
    (hEach : ∀ i ∈ n, IsCompactSubset T (K ‘ i)) :
    IsCompactSubset (topologicalPower T n) (coordinateSubsetProduct (Topology.space T) n K) := by
  have hall : ∀ m ∈ (ω : V), ∀ L : V, L ∈ (℘ (Topology.space T)) ^ m →
      (∀ i ∈ m, IsCompactSubset T (L ‘ i)) →
      IsCompactSubset (topologicalPower T m)
        (coordinateSubsetProduct (Topology.space T) m L) := by
    apply naturalNumber_induction
      (P := fun m : V ↦ ∀ L : V, L ∈ (℘ (Topology.space T)) ^ m →
        (∀ i ∈ m, IsCompactSubset T (L ‘ i)) →
        IsCompactSubset (topologicalPower T m)
          (coordinateSubsetProduct (Topology.space T) m L)) (by definability)
    · intro L _ _
      have hEmpty : (∅ : V) ∈ coordinateSubsetProduct (Topology.space T) (0 : V) L := by
        rw [coordinateSubsetProduct_zero]
        exact mem_singleton_iff.mpr rfl
      rw [coordinateSubsetProduct_zero]
      apply IsCompactSubset.singleton
      rw [space_topologicalPower hT]
      exact (mem_coordinateSubsetProduct.mp hEmpty).1
    · intro m _ ih L hL hEachL
      have hSub : m ⊆ succ m := fun i hi ↦ mem_succ_iff.mpr (Or.inr hi)
      have hLr : L ↾ m ∈ (℘ (Topology.space T)) ^ m :=
        coordinateSubsetFamily_restrict_mem hL hSub
      have hOld : IsCompactSubset (topologicalPower T m)
          (coordinateSubsetProduct (Topology.space T) m (L ↾ m)) := by
        apply ih (L ↾ m) hLr
        intro i hi
        rw [restrict_value_eq_on_domain hL hLr hi]
        exact hEachL i (hSub i hi)
      have hLast : IsCompactSubset T (L ‘ m) := hEachL m (mem_succ_self m)
      have hBinary := IsCompactSubset.binaryProduct
        (topologicalPower_isTopologicalSpace T m) hT hOld hLast
      have hImage := (topologicalPowerAppendMap_continuous (n := m) hT).image_compact hBinary
      have hEq := coordinateSubsetProduct_append_image hL (topologicalPowerAppendMap_mem T m)
        (fun f hf y hy ↦ topologicalPowerAppendMap_value hf hy)
      rw [hEq] at hImage
      exact hImage
  exact hall n hn K hK hEach

end LO.FirstOrder.SetTheory
