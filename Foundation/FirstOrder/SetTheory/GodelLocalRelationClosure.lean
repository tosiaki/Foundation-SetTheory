module

public import Foundation.FirstOrder.SetTheory.InternalGodelHullCharacterization
public import Foundation.FirstOrder.SetTheory.GodelFiniteSupport

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Every internally definable subset of a carrier belongs to any actual
Gödel-closed set containing both the carrier and its elements. -/
theorem definablePowerSet_subset_of_godelClosure_support {M U : V}
    (hU : IsClosedUnderGodelOperations (fun x ↦ x ∈ U))
    (hM : M ∈ U) (hMembers : M ⊆ U) : definablePowerSet M ⊆ U := by
  apply subset_trans (definablePowerSet_subset_godelClosure M)
  apply godelClosure_minimal _ hU
  intro x hx
  rcases mem_union_iff.mp hx with h | h
  · exact hMembers x h
  · exact (mem_singleton_iff.mp h) ▸ hM

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Adjoining one subset of a transitive set leaves the carrier transitive. -/
theorem IsTransitive.insert_of_subset {B T : V} (hB : IsTransitive B) (hT : T ⊆ B) :
    IsTransitive (insert T B) := by
  constructor
  intro x hx y hy
  apply mem_insert.mpr
  right
  rcases mem_insert.mp hx with rfl | hx
  · exact hT y hy
  · exact hB.transitive x hx y hy

/-- Uniform definability under a change of carrier: adjoining a subset
already definable over B can introduce no new definable subsets of B.
This works for native formula codes and need not inline a definition of T
or bound the complexity of the formula defining the output. -/
theorem mem_definablePowerSet_of_mem_adjoined_definableSubset {B T Y : V}
    (hB : IsTransitive B) (hT : T ∈ definablePowerSet B)
    (hY : Y ∈ definablePowerSet (insert T B)) (hRows : Y ⊆ B) :
    Y ∈ definablePowerSet B := by
  let U := godelClosure (B ∪ ({B} : V))
  have hU : IsClosedUnderGodelOperations (fun x ↦ x ∈ U) := godelClosure_closed _
  have hTB : T ∈ U := (mem_definablePowerSet_iff_godelClosure hB).mp hT |>.1
  have hBU : B ∈ U := subset_godelClosure _ B (mem_union_iff.mpr (Or.inr (mem_singleton_iff.mpr rfl)))
  have hMembers : insert T B ⊆ U := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hTB
    · exact subset_godelClosure _ x (mem_union_iff.mpr (Or.inl hx))
  exact (mem_definablePowerSet_iff_godelClosure hB).mpr
    ⟨definablePowerSet_subset_of_godelClosure_support hU (hU.insert hTB hBU) hMembers Y hY,hRows⟩

end LO.FirstOrder.SetTheory
