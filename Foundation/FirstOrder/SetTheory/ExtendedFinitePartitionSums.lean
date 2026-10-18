module

public import Foundation.FirstOrder.SetTheory.ExtendedFiniteSingletonSums
public import Foundation.FirstOrder.SetTheory.ExtendedFiniteUnionSums
public import Foundation.FirstOrder.SetTheory.BooleanSubalgebra

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem hasIndexedExtendedSum_restrict_singleton {μ B C : V}
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B) (hC : C ∈ B) :
    HasIndexedExtendedSum (μ ↾ ({C} : V)) {C} (μ ‘ C) := by
  have hCB : ({C} : V) ⊆ B := fun D hD ↦ (mem_singleton_iff.mp hD).symm ▸ hC
  have hν := restrict_mem_function_of_mapsTo hμ hCB (fun D hD ↦
    range_subset_of_mem_function hμ _ (value_mem_range hμ (hCB D hD)))
  have hSum := hasIndexedExtendedSum_singleton hν
  rwa [restrict_value_eq_on_domain hμ hν (mem_singleton_iff.mpr rfl)] at hSum

/-- A disjoint pair has the sum of its two weights, including a pair of
repeated empty cells when the empty cell has weight zero. -/
theorem hasIndexedExtendedSum_disjoint_pair {μ B L U : V}
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B) (hL : L ∈ B) (hU : U ∈ B)
    (hDisjoint : L ∩ U = ∅) (hEmpty : μ ‘ (∅ : V) = realZero) :
    HasIndexedExtendedSum (μ ↾ (({L} : V) ∪ {U})) (({L} : V) ∪ {U})
      (extendedNonnegativeRealAdd (μ ‘ L) (μ ‘ U)) := by
  have hJB : (({L} : V) ∪ {U}) ⊆ B := by
    intro D hD
    exact (mem_union_iff.mp hD).elim
      (fun hD ↦ (mem_singleton_iff.mp hD).symm ▸ hL)
      (fun hD ↦ (mem_singleton_iff.mp hD).symm ▸ hU)
  have hν := restrict_mem_function_of_mapsTo hμ hJB (fun D hD ↦
    range_subset_of_mem_function hμ _ (value_mem_range hμ (hJB D hD)))
  have hs := hasIndexedExtendedSum_restrict_singleton hμ hL
  have ht := hasIndexedExtendedSum_restrict_singleton hμ hU
  refine finite_union_indexedExtendedSum hs ht (IsFinite.singleton L) (IsFinite.singleton U)
    hν ?_ ?_ ?_
  · intro D hD
    rw [restrict_value_eq_on_domain hμ hs.1 hD,
      restrict_value_eq_on_domain hμ hν (mem_union_iff.mpr (Or.inl hD))]
  · intro D hD
    rw [restrict_value_eq_on_domain hμ ht.1 hD,
      restrict_value_eq_on_domain hμ hν (mem_union_iff.mpr (Or.inr hD))]
  · intro D hDL hDU
    have hDL' := mem_singleton_iff.mp hDL
    have hDU' := mem_singleton_iff.mp hDU
    have hLU : L = U := hDL'.symm.trans hDU'
    have hLEmpty : L = ∅ := by simpa only [← hLU, inter_self] using hDisjoint
    rw [restrict_value_eq_on_domain hμ hν (mem_union_iff.mpr (Or.inl hDL)), hDL', hLEmpty, hEmpty]

end LO.FirstOrder.SetTheory
