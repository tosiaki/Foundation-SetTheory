import Foundation.FirstOrder.SetTheory.RationalLevelRecursion

open LO FirstOrder SetTheory

#print axioms IsRationalLevelSystem.union_node
#print axioms IsRationalLevelSystem.union_countable
#print axioms IsRationalLevelSystem.union_restrict
#print axioms IsRationalLevelSystem.union_extends
#print axioms IsRationalLevelSystem.exists_limit_level
#print axioms empty_boundedRationalLevel
#print axioms IsBoundedRationalLevel.successor
#print axioms IsRationalLevelSystem.exists_successor_level
#print axioms IsRationalLevelSystem.exists_next_level
#print axioms exists_rationalLevelSystem_of_step
#print axioms exists_rationalLevelSystem
#print axioms exists_omegaOne_rationalLevelSystem

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

example : ℒₛₑₜ-relation[V] IsBoundedRationalLevel := inferInstance
example : ℒₛₑₜ-relation[V] IsRationalLevelSystem := inferInstance
example : ℒₛₑₜ-relation₃[V] IsNextRationalLevel := inferInstance

example (hAC : HasChoice V) : ∃ F : V, IsRationalLevelSystem F (hartogs (ω : V)) :=
  exists_omegaOne_rationalLevelSystem hAC
