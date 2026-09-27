module

public import Foundation.FirstOrder.SetTheory.TreeConeColoring
public import Foundation.FirstOrder.SetTheory.WeaklyCompactTreeReduction

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- In ZF plus AC, every weakly compact cardinal has the tree property. -/
theorem IsWeaklyCompact.hasTreeProperty {κ : V} (hw : IsWeaklyCompact κ)
    (hAC : HasChoice V) : HasTreeProperty κ := by
  intro R T hT
  have hω := hw.1.1.transitive _ hw.2.1
  obtain ⟨e, he, hi⟩ := (hT.carrier_cardEQ hAC hω).le
  let A := treeConeAgreementPairs R T e
  let B := subsetsOfCardinality T 2 \ A
  have hA : A ⊆ subsetsOfCardinality T 2 := sep_subset
  have hp : IsTwoColorPairPartition T A B := by
    constructor
    · apply mem_ext_iff.mpr
      intro p
      change p ∈ A ∪ B ↔ p ∈ subsetsOfCardinality T 2
      constructor
      · intro hh
        rcases mem_union_iff.mp hh with hh | hh
        · exact hA p hh
        · exact (mem_sdiff_iff.mp hh).1
      · intro hh
        by_cases ha : p ∈ A
        · exact mem_union_iff.mpr (Or.inl ha)
        · exact mem_union_iff.mpr (Or.inr (mem_sdiff_iff.mpr ⟨hh, ha⟩))
    · apply subset_antisymm _ (empty_subset _)
      intro p hh
      obtain ⟨ha, hb⟩ := mem_inter_iff.mp hh
      exact ((mem_sdiff_iff.mp hb).2 ha).elim
  have hFinish : ∀ H, H ⊆ T → H ≋ κ →
      (subsetsOfCardinality H 2 ⊆ A ∨ subsetsOfCardinality H 2 ⊆ B) →
      ∃ C, IsChainOn R T C ∧ C ≋ κ := by
    intro H hH hSize hHom
    apply hw.tree_chain_of_largeCones_comparable hAC hT hH hSize
    intro x hx y hy
    by_cases hxy : ⟨x,y⟩ₖ ∈ R
    · exact Or.inl hxy
    right
    by_contra hyx
    obtain ⟨⟨p, hpH, hpA⟩, ⟨q, hqH, hqA⟩⟩ :=
      treeConeAgreementPairs_splits hT.2.1 hAC hw.1 hω he hi hH hx hy hxy hyx
    rcases hHom with hh | hh
    · exact hqA (hh q hqH)
    · exact (mem_sdiff_iff.mp (hh p hpH)).2 hpA
  rcases hw.tree_partition_relation hT hAC A B hp with ⟨H, hH, hs, hh⟩ | ⟨H, hH, hs, hh⟩
  · exact hFinish H hH hs (Or.inl hh)
  · exact hFinish H hH hs (Or.inr hh)

theorem IsWeaklyCompact.exists_large_tree_chain {κ R T : V} (hw : IsWeaklyCompact κ)
    (hAC : HasChoice V) (hT : IsCardinalTree R T κ) :
    ∃ C, IsChainOn R T C ∧ C ≋ κ := hw.hasTreeProperty hAC R T hT

end LO.FirstOrder.SetTheory
