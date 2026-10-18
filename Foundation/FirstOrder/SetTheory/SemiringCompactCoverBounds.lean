module

public import Foundation.FirstOrder.SetTheory.SemiringFiniteSourceBounds
public import Foundation.FirstOrder.SetTheory.CompactCountableCovers

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A source set lying inside a compact set is bounded by a countable cover's
cost, provided open sets inside the source cover members cover the compact set.
The compact set and the intermediate open sets need not lie in the semiring. -/
theorem IsExtendedFinitePartitionAdditiveOn.compact_cover_le
    {μ B X E T K f g a s : V} (hAdd : IsExtendedFinitePartitionAdditiveOn μ B)
    (hB : IsSemiringOfSubsetsOn B X)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B) (hE : E ∈ B)
    (hK : IsCompactSubset T K) (hInside : E ⊆ K)
    (hf : f ∈ B ^ (ω : V)) (hg : g ∈ (Topology.topology T) ^ (ω : V))
    (hContain : ∀ i ∈ (ω : V), g ‘ i ⊆ f ‘ i)
    (hCover : K ⊆ ⋃ˢ (range g)) (hs : HasExtendedNonnegativeSum a s)
    (hTerms : ∀ i ∈ (ω : V), a ‘ i = μ ‘ (f ‘ i)) :
    extendedNonnegativeRealLE (μ ‘ E) s := by
  obtain ⟨N, hN, hKN⟩ := hK.exists_finite_prefix_subcover hg hCover
  have hNω : N ⊆ (ω : V) := IsOrdinal.ω.transitive _ hN
  have hEN : E ⊆ ⋃ˢ (f “ N) := by
    intro x hx
    obtain ⟨U, hU, hxU⟩ := mem_sUnion_iff.mp (hKN x (hInside x hx))
    obtain ⟨i, hi, hiU⟩ := mem_image_iff.mp hU
    have hxgi : x ∈ g ‘ i := (value_eq_of_kpair_mem hg hiU).symm ▸ hxU
    have hxfi := hContain i (hNω i hi) x hxgi
    obtain ⟨F, _, hiF⟩ := exists_of_mem_function hf i (hNω i hi)
    exact mem_sUnion_iff.mpr ⟨F, mem_image_iff.mpr ⟨i, hi, hiF⟩,
      (value_eq_of_kpair_mem hf hiF) ▸ hxfi⟩
  obtain ⟨p, hp, hSup⟩ := hs
  exact extendedNonnegativeRealLE_trans
    (hAdd.finite_cover_le_partialSum hB hμ hE hf hp hN
      (fun i hi ↦ hTerms i (hNω i hi)) hEN)
    (hSup.1.2 _ (value_mem_range hp.2.1 hN))

end LO.FirstOrder.SetTheory
