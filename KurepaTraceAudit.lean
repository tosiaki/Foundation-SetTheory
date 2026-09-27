import Foundation.FirstOrder.SetTheory.KurepaTraceBounds
import Foundation.FirstOrder.SetTheory.KurepaFamilyToTree
import Foundation.FirstOrder.SetTheory.UncountableTreeBranches
import Foundation.FirstOrder.SetTheory.KurepaEquivalence

open LO FirstOrder SetTheory

#print axioms ordinalTraceOrder_isPartialOrderOn
#print axioms ordinalTraceBranch_cardEQ
#print axioms ordinalTraceBranch_isChain
#print axioms ordinalTraceBranch_isMaximalChain
#print axioms ordinalTraceBranch_injective
#print axioms ordinalTraceSlice_cardEQ
#print axioms IsKurepaFamily.traceSlices_countable
#print axioms IsKurepaFamily.many_traceBranches
#print axioms ordinalTrace_predecessor_iff
#print axioms ordinalTrace_predecessor_orderIso
#print axioms ordinalTrace_isSetTree
#print axioms ordinalTrace_nodeHeight
#print axioms ordinalTrace_treeLevel_eq
#print axioms ordinalTrace_heightSpectrum
#print axioms IsKurepaFamily.isKurepaTree
#print axioms exists_kurepaTree_of_exists_kurepaFamily
#print axioms IsMaximalChainOn.meets_countable_height
#print axioms IsMaximalChainOn.trace_below_node
#print axioms IsKurepaTree.nodeHeight_subset
#print axioms IsKurepaTree.carrier_cardLE
#print axioms IsSetTree.countable_strict_height_bound
#print axioms IsKurepaTree.branch_eq_closedPredecessors
#print axioms IsKurepaTree.branch_trace_candidate
#print axioms IsKurepaTree.branchTraces_countable
#print axioms injection_image_eq_iff
#print axioms injection_preimage_cardLE
#print axioms image_inter_preimage
#print axioms IsKurepaTree.exists_kurepaFamily
#print axioms exists_kurepaTree_iff_exists_kurepaFamily
#print axioms exists_strict_kurepaTree_iff_exists_kurepaFamily

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

example : ℒₛₑₜ-predicate[V] IsKurepaFamily := inferInstance
example : ℒₛₑₜ-relation[V] IsKurepaTree := inferInstance
example : ℒₛₑₜ-function₃[V] ordinalTraceBranch := inferInstance
example : ℒₛₑₜ-function₃[V] treeBranchTraces := inferInstance

example (h : ∃ F : V, IsKurepaFamily F) : ∃ R T : V, IsKurepaTree R T :=
  exists_kurepaTree_of_exists_kurepaFamily h

example (hAC : HasChoice V) :
    (∃ R T : V, IsKurepaTree R T) ↔
      ∃ F : V, F ⊆ ℘ (hartogs (ω : V)) ∧
        hartogs (hartogs (ω : V)) ≤# F ∧
        ∀ α ∈ hartogs (ω : V), ordinalTraces F α ≤# (ω : V) :=
  exists_kurepaTree_iff_exists_kurepaFamily hAC
