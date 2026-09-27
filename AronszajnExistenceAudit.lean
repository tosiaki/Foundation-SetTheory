import Foundation.FirstOrder.SetTheory.AronszajnExistence

open LO FirstOrder SetTheory

#print axioms exists_omegaOne_rationalLevelSystem
#print axioms increasingRationalSequence_sUnion
#print axioms IsIncreasingRationalSequence.domain_countable
#print axioms domain_subset_of_relation_subset
#print axioms IsIncreasingRationalSequence.eq_restrict_of_subset
#print axioms IsIncreasingRationalSequence.restrict_domain
#print axioms IsRationalLevelSystem.predecessor_iff
#print axioms IsRationalLevelSystem.predecessor_orderIso
#print axioms IsRationalLevelSystem.isSetTree
#print axioms IsRationalLevelSystem.nodeHeight_eq
#print axioms IsRationalLevelSystem.chains_countable
#print axioms IsRationalLevelSystem.treeLevel_eq
#print axioms IsRationalLevelSystem.countable_treeLevels
#print axioms IsRationalLevelSystem.heightSpectrum_eq
#print axioms IsRationalLevelSystem.heightSup_eq
#print axioms IsRationalLevelSystem.isAronszajnTree
#print axioms exists_aronszajnTree

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

example : ℒₛₑₜ-relation[V] IsAronszajnTree := inferInstance
example (hAC : HasChoice V) : ∃ R T : V, IsAronszajnTree R T := exists_aronszajnTree hAC
example (hAC : HasChoice V) :
    ∃ R T : V, IsSetTree R T ∧ treePredecessorHeightSup R T = hartogs (ω : V) ∧
      HasCountableTreeLevels R T ∧ ∀ C, IsChainOn R T C → C ≤# (ω : V) :=
  exists_aronszajnTree hAC
