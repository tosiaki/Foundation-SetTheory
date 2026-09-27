import Foundation.FirstOrder.SetTheory.WeaklyCompactTreeReduction
import Foundation.FirstOrder.SetTheory.WeaklyCompactTreeProperty

open LO FirstOrder SetTheory

#print axioms IsCardinalTree.height_mem
#print axioms IsCardinalTree.level_nonempty
#print axioms IsCardinalTree.carrier_cardEQ
#print axioms IsCardinalTree.belowHeight_small
#print axioms IsWeaklyCompact.tree_partition_relation
#print axioms IsCardinalTree.largeCone_at_level
#print axioms IsCardinalTree.largeCones_cardEQ
#print axioms IsCardinalTree.chain_of_largeCones_comparable
#print axioms IsWeaklyCompact.tree_chain_of_largeCones_comparable
#print axioms IsSetTree.samePredecessors_incomparable
#print axioms IsSetTree.incomparable_split
#print axioms IsSetTree.split_unique
#print axioms TreeConeLT.extend
#print axioms TreeConeLT.asymm
#print axioms IsSetTree.coneLT_or_coneLT
#print axioms exists_largeCone_above_code
#print axioms pair_mem_treeConeAgreementPairs
#print axioms treeConeAgreementPairs_splits
#print axioms IsWeaklyCompact.hasTreeProperty
#print axioms IsWeaklyCompact.exists_large_tree_chain

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

example : ℒₛₑₜ-relation₃[V] IsCardinalTree := inferInstance
example : ℒₛₑₜ-function₃[V] treeBelowHeight := inferInstance
example : ℒₛₑₜ-function₃[V] treeConeWithin := inferInstance
example : ℒₛₑₜ-function₄[V] largeTreeCones := inferInstance
example : ℒₛₑₜ-predicate[V] HasTreeProperty := inferInstance
example : ℒₛₑₜ-relation₅[V] TreeConeLT := inferInstance
example : ℒₛₑₜ-function₃[V] treeConeAgreementPairs := inferInstance

example (hAC : HasChoice V) {κ R T : V} (hw : IsWeaklyCompact κ)
    (hT : IsCardinalTree R T κ) : ∃ C, C ⊆ T ∧
      (∀ x ∈ C, ∀ y ∈ C, ⟨x,y⟩ₖ ∈ R ∨ ⟨y,x⟩ₖ ∈ R) ∧ C ≋ κ := by
  obtain ⟨C, hC, hs⟩ := hw.exists_large_tree_chain hAC hT
  exact ⟨C, hC.1, hC.2, hs⟩
