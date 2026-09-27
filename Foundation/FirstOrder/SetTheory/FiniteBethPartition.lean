module

public import Foundation.FirstOrder.SetTheory.FinitePartitionTransfer

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The finite beth partition theorem (Erdos--Rado), with explicit AC:
beth_n^+ -> (aleph_1)^(n+1)_omega, for every internal natural number n. -/
theorem HasChoice.finite_beth_partition (hAC : HasChoice V) {n : V} (hn : n ∈ (ω : V)) :
    HasPartitionRelation (hartogs (bethValue n)) (hartogs (ω : V)) (succ n) ω := by
  apply naturalNumber_induction
    (P := fun n ↦ HasPartitionRelation (hartogs (bethValue n)) (hartogs (ω : V)) (succ n) ω)
    (by definability) ?_ ?_ n hn
  · simpa [succ,one_def,zero_def] using hAC.beth_partitionRelation_zero
  · intro k hk ih
    have hκ := hAC.bethValue_isCardinal (IsOrdinal.nat hk)
    have hωκ := hAC.omega_subset_bethValue (IsOrdinal.nat hk)
    simpa only [bethValue_succ (IsOrdinal.nat hk)] using
      ih.power_successor hAC hκ hωκ (ω_succ_closed hk) (cardLE_of_subset hωκ)

/-- The literal partition formulation. At most countably many blocks suffice;
in particular this applies to partitions with exactly omega many blocks. -/
theorem HasChoice.finite_beth_partition_blocks (hAC : HasChoice V) {n P : V}
    (hn : n ∈ (ω : V))
    (hP : IsPartitionOn P (subsetsOfCardinality (hartogs (bethValue n)) (succ n)))
    (hCount : P ≤# (ω : V)) :
    ∃ H, H ⊆ hartogs (bethValue n) ∧ H ≋ hartogs (ω : V) ∧
      ∃ B ∈ P, subsetsOfCardinality H (succ n) ⊆ B := by
  have hh := hartogs_least_cardinal_above_of_isCardinal (isCardinal_ω (V := V))
  have hSmall : succ n ⊆ hartogs (ω : V) := subset_trans
    (isCardinal_ω.1.transitive _ (ω_succ_closed hn)) (hh.1.1.transitive _ hh.2.1)
  exact (hAC.finite_beth_partition hn).homogeneous_block hP hCount (cardLE_of_subset hSmall)

end LO.FirstOrder.SetTheory
