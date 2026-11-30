module

public import Foundation.FirstOrder.SetTheory.InternalGodelGenerationClosure
public import Foundation.FirstOrder.SetTheory.InternalGodelDefinability
public import Foundation.FirstOrder.SetTheory.LevyGodelClosure

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The iterated ten-operation hull agrees exactly with native finite
expression generation, even in nonstandard models of ZF. The reverse
direction uses native natural induction into the definable generated
class, not an external finite decoding of the hull stages. -/
theorem mem_godelClosure_iff_internallyGodelGenerated {A B : V} :
    B ∈ godelClosure (A ∪ ({A} : V)) ↔ IsInternalGodelGenerated A B := by
  constructor
  · apply godelClosure_mem_definableClosedClass
      (by definability) (internallyGodelGenerated_closed A)
    intro x hx
    rcases mem_union_iff.mp hx with hx | hx
    · exact internallyGodelGenerated_of_mem hx
    · exact (mem_singleton_iff.mp hx) ▸ internallyGodelGenerated_self A
  · exact IsInternalGodelGenerated.mem_godelClosure

theorem internallyGodelGenerated_of_mem_godelClosure {A B : V}
    (hB : B ∈ godelClosure (A ∪ ({A} : V))) : IsInternalGodelGenerated A B :=
  mem_godelClosure_iff_internallyGodelGenerated.mp hB

/-- For a transitive carrier, its native definable subsets are precisely
the subsets of it lying in its ten-operation hull. No axiom of choice or
external standardness of formulas or parameter contexts is assumed. -/
theorem mem_definablePowerSet_iff_godelClosure {A B : V} (hA : IsTransitive A) :
    B ∈ definablePowerSet A ↔ B ∈ godelClosure (A ∪ ({A} : V)) ∧ B ⊆ A := by
  rw [mem_definablePowerSet_iff_internallyGodelGenerated hA,
    mem_godelClosure_iff_internallyGodelGenerated,and_comm]

theorem setDefinableSubset_iff_godelClosure {A B : V} (hA : IsTransitive A) :
    IsSetDefinableSubset A B ↔ B ∈ godelClosure (A ∪ ({A} : V)) ∧ B ⊆ A := by
  rw [← mem_definablePowerSet,mem_definablePowerSet_iff_godelClosure hA]

/-- Exact set equality used to construct the definable power set from
a hull followed by bounded separation. -/
theorem definablePowerSet_eq_godelClosure {A : V} (hA : IsTransitive A) :
    definablePowerSet A = {B ∈ godelClosure (A ∪ ({A} : V)) ; B ⊆ A} := by
  apply mem_ext
  intro B
  rw [mem_definablePowerSet_iff_godelClosure hA,mem_sep_iff]

end LO.FirstOrder.SetTheory

