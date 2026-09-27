import Foundation.FirstOrder.SetTheory.PairColorTree
import Foundation.FirstOrder.SetTheory.InaccessibleTreePartitions

open LO FirstOrder SetTheory

#print axioms IsStrongLimitCardinal.small_power
#print axioms IsStrongLimitCardinal.small_power_ordinal
#print axioms pairColorLevel_nonempty
#print axioms pairColorLevel_restrict
#print axioms pairColorLevel_small
#print axioms pairColorNode_spec
#print axioms pairColorNode_restrict
#print axioms IsPrefixClosedFunctionFamily.predecessor_iff
#print axioms IsPrefixClosedFunctionFamily.predecessor_orderIso
#print axioms IsPrefixClosedFunctionFamily.isSetTree
#print axioms IsPrefixClosedFunctionFamily.nodeHeight_eq
#print axioms pairColorNodes_prefixClosed
#print axioms pairColorNodes_treeLevel
#print axioms pairColorNodes_heightSpectrum
#print axioms pairColorNodes_isCardinalTree
#print axioms HasTreeProperty.pairColor_chain
#print axioms pairColorChain_unbounded
#print axioms pairColorChain_union_function
#print axioms pairColorChain_union_realized
#print axioms HasTreeProperty.exists_realized_pairProfile
#print axioms realized_pairProfile_extension
#print axioms realized_pairProfile_sequence
#print axioms realized_pairProfile_homogeneous
#print axioms IsInaccessible.omega_mem
#print axioms IsInaccessible.homogeneous_pairs_of_treeProperty
#print axioms IsInaccessible.partitionRelation_pairs_of_treeProperty
#print axioms IsInaccessible.homogeneous_pair_block_of_treeProperty
#print axioms HasPartitionRelation.symmetric_pairs
#print axioms IsInaccessible.isWeaklyCompact_of_treeProperty
#print axioms isWeaklyCompact_iff_inaccessible_treeProperty

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

example : ℒₛₑₜ-function₄[V] pairColorLevel := inferInstance
example : ℒₛₑₜ-function₃[V] pairColorNodes := inferInstance
example : ℒₛₑₜ-relation[V] IsPrefixClosedFunctionFamily := inferInstance

example (hAC : HasChoice V) {κ ν : V} (h : IsInaccessible κ)
    (ht : HasTreeProperty κ) (hn : ν <# κ) : HasPartitionRelation κ κ 2 ν :=
  h.partitionRelation_pairs_of_treeProperty hAC ht hn

example (hAC : HasChoice V) {κ : V} :
    IsWeaklyCompact κ ↔ IsInaccessible κ ∧ HasTreeProperty κ :=
  isWeaklyCompact_iff_inaccessible_treeProperty hAC
