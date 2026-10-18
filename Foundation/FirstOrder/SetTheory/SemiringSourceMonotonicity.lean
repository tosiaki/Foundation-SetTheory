module

public import Foundation.FirstOrder.SetTheory.SemiringSourceSplitting
public import Foundation.FirstOrder.SetTheory.ExtendedFinitePartitionSums

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Every term is bounded by its indexed nonnegative sum, with no
finiteness assumption on the index set. Infinite values are allowed. -/
theorem HasIndexedExtendedSum.term_le {a H s i : V}
    (hs : HasIndexedExtendedSum a H s) (hi : i ∈ H) :
    extendedNonnegativeRealLE (a ‘ i) s := by
  have hSingleton : HasIndexedExtendedSum (a ↾ ({i} : V)) {i} (a ‘ i) :=
    hasIndexedExtendedSum_restrict_singleton (μ := a) (B := H) (C := i) hs.1 hi
  have hSub : ({i} : V) ⊆ H := fun j hj ↦ (mem_singleton_iff.mp hj).symm ▸ hi
  have he : identity ({i} : V) ∈ H ^ ({i} : V) :=
    mem_function_of_mem_function_of_subset (identity_mem_function ({i} : V)) hSub
  have hTerms : ∀ j ∈ ({i} : V), (a ↾ ({i} : V)) ‘ j = a ‘ ((identity ({i} : V)) ‘ j) := by
    intro j hj
    have hIdentity : (identity ({i} : V)) ‘ j = j := value_eq_of_kpair_mem
      (identity_mem_function ({i} : V)) (kpair_mem_identity_iff.mpr ⟨hj, rfl⟩)
    exact (restrict_value_eq_on_domain hs.1 hSingleton.1 hj).trans
      (congrArg (fun z ↦ a ‘ z) hIdentity).symm
  exact hSingleton.le_of_injective_relabelling
    (a := a ↾ ({i} : V)) (b := a) (I := ({i} : V)) (Y := H)
    (e := identity ({i} : V)) (s := a ‘ i) (t := s)
    hs he (identity_injective ({i} : V)) hTerms

/-- Finite-partition additivity on a semiring implies monotonicity
between source members. No intermediate union needs to belong to the
semiring, and no cancellation or finiteness of the values is needed. -/
theorem IsExtendedFinitePartitionAdditiveOn.source_mono {μ B X C A : V}
    (hAdd : IsExtendedFinitePartitionAdditiveOn μ B)
    (hB : IsSemiringOfSubsetsOn B X)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B)
    (hC : C ∈ B) (hA : A ∈ B) (hCA : C ⊆ A) :
    extendedNonnegativeRealLE (μ ‘ C) (μ ‘ A) := by
  obtain ⟨H, hHB, hHF, hUnion, hIntersection, _, hDisjoint⟩ :=
    hB.exists_split_partition hA hC
  have hInter : A ∩ C = C := by
    ext x
    constructor
    · intro hx
      exact (mem_inter_iff.mp hx).2
    · intro hx
      exact mem_inter_iff.mpr ⟨hCA x hx, hx⟩
  have hCH : C ∈ H := hInter ▸ hIntersection
  have hSum : HasIndexedExtendedSum (μ ↾ H) H (μ ‘ A) :=
    hAdd.2 A hA H hHB hHF hUnion hDisjoint
  have hBound := hSum.term_le hCH
  rwa [restrict_value_eq_on_domain hμ hSum.1 hCH] at hBound

end LO.FirstOrder.SetTheory
