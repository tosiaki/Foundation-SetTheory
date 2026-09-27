module

public import Foundation.FirstOrder.SetTheory.SingularPairPartition

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The Erdős--Dushnik--Miller theorem, with explicit object-level choice:
every infinite cardinal satisfies κ -> (κ,ω)^2. -/
theorem HasChoice.asymmetric_pair_partition (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ) :
    HasAsymmetricPairPartitionRelation κ κ (ω : V) := by
  by_cases hr : IsRegular κ
  · exact hAC.asymmetric_pair_partition_of_regular hκ hr hω
  · have hlim : IsLimitCardinal κ := by
      by_contra hn
      exact hr (hAC.regular_of_not_limitCardinal hκ hω hn)
    have hl := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hω
    have hSing : cofinality κ ∈ κ := by
      letI := hκ.1
      letI := (cofinality_isCardinal_of_isLimitOrdinal hl).1
      rcases IsOrdinal.subset_iff.mp (cofinality_subset_of_isLimitOrdinal hl) with he | hm
      · exact False.elim (hr he)
      · exact hm
    exact hAC.asymmetric_pair_partition_of_singular hlim hSing

/-- Set formulation: an infinite set has either a first-color homogeneous
subset equinumerous with itself or a countably infinite second-color subset. -/
theorem HasChoice.asymmetric_pair_partition_of_infinite (hAC : HasChoice V) {X : V}
    (hX : ¬ IsFinite X) : HasAsymmetricPairPartitionRelation X X (ω : V) := by
  have hp := hAC.card_spec X
  have hh := (hAC.asymmetric_pair_partition hp.1 (hAC.omega_subset_card_of_infinite hX)).of_cardLE hp.2.le
  intro R B hPart
  rcases hh R B hPart with ⟨H,hH,hSize,hHom⟩ | hBlue
  · exact Or.inl ⟨H,hH,hSize.trans hp.2,hHom⟩
  · exact Or.inr hBlue

end LO.FirstOrder.SetTheory
