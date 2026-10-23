module

public import Foundation.FirstOrder.SetTheory.RankStageClosure

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Total intersection is a subset of the union, also on the empty input. -/
theorem IsOrdinal.sInter_mem_cumulativeHierarchy {κ a : V}
    (hκ : IsOrdinal κ) (ha : a ∈ cumulativeHierarchy κ) :
    ⋂ˢ a ∈ cumulativeHierarchy κ := by
  unfold sInter
  exact hκ.mem_cumulativeHierarchy_of_subset (hκ.sUnion_mem_cumulativeHierarchy ha) sep_subset

/-- These bounds apply to raw sets, not only grammatical relations. -/
theorem IsOrdinal.domain_mem_cumulativeHierarchy {κ R : V}
    (hκ : IsOrdinal κ) (hR : R ∈ cumulativeHierarchy κ) :
    domain R ∈ cumulativeHierarchy κ := by
  unfold domain
  exact hκ.mem_cumulativeHierarchy_of_subset
    (hκ.sUnion_mem_cumulativeHierarchy (hκ.sUnion_mem_cumulativeHierarchy hR)) sep_subset

theorem IsOrdinal.range_mem_cumulativeHierarchy {κ R : V}
    (hκ : IsOrdinal κ) (hR : R ∈ cumulativeHierarchy κ) :
    range R ∈ cumulativeHierarchy κ := by
  unfold range
  exact hκ.mem_cumulativeHierarchy_of_subset
    (hκ.sUnion_mem_cumulativeHierarchy (hκ.sUnion_mem_cumulativeHierarchy hR)) sep_subset

/-- A raw lookup is bounded by the union of the range even when the graph
is malformed or the index is not in its domain. No index bound is needed. -/
theorem IsOrdinal.value_mem_cumulativeHierarchy {κ f : V}
    (hκ : IsOrdinal κ) (hf : f ∈ cumulativeHierarchy κ) (x : V) :
    f ‘ x ∈ cumulativeHierarchy κ := by
  unfold value
  exact hκ.mem_cumulativeHierarchy_of_subset
    (hκ.sUnion_mem_cumulativeHierarchy (hκ.range_mem_cumulativeHierarchy hf)) sep_subset

theorem IsOrdinal.kpair_fst_mem_cumulativeHierarchy {κ p : V}
    (hκ : IsOrdinal κ) (hp : p ∈ cumulativeHierarchy κ) :
    kpair.π₁ p ∈ cumulativeHierarchy κ := by
  unfold kpair.π₁
  exact hκ.sUnion_mem_cumulativeHierarchy (hκ.sInter_mem_cumulativeHierarchy hp)

theorem IsOrdinal.kpair_snd_mem_cumulativeHierarchy {κ p : V}
    (hκ : IsOrdinal κ) (hp : p ∈ cumulativeHierarchy κ) :
    kpair.π₂ p ∈ cumulativeHierarchy κ := by
  unfold kpair.π₂
  apply hκ.sUnion_mem_cumulativeHierarchy
  exact hκ.mem_cumulativeHierarchy_of_subset (hκ.sUnion_mem_cumulativeHierarchy hp) sep_subset

end LO.FirstOrder.SetTheory

