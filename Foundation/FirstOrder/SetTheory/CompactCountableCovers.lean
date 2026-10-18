module

public import Foundation.FirstOrder.SetTheory.CompactTopology
public import Foundation.FirstOrder.SetTheory.FiniteDefinableChoice

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A sequence of ambient open sets covering a compact subset already
covers it through some internally finite initial segment. Only finitely
many indices are selected, so no countable choice is needed. -/
theorem IsCompactSubset.exists_finite_prefix_subcover {T K f : V}
    (hK : IsCompactSubset T K) (hf : f ∈ (Topology.topology T) ^ (ω : V))
    (hCover : K ⊆ ⋃ˢ range f) :
    ∃ N ∈ (ω : V), K ⊆ ⋃ˢ (f “ N) := by
  obtain ⟨D, hDr, hD, hCoverD⟩ := hK.finite_subcover
    (range_subset_of_mem_function hf) hCover
  have hTotal : ∀ U ∈ D, ∃ n ∈ (ω : V), f ‘ n = U := by
    intro U hU
    obtain ⟨n, hnU⟩ := mem_range_iff.mp (hDr U hU)
    exact ⟨n, (mem_of_mem_functions hf hnU).1, value_eq_of_kpair_mem hf hnU⟩
  obtain ⟨e, he, hSelected⟩ := exists_function_on_finite_of_definableRelation
    (X := D) (Y := (ω : V)) (P := fun U n : V ↦ f ‘ n = U)
    hD (by definability) hTotal
  have hIndices : IsFinite (e “ D) := hD.image_of_mem_function he (subset_refl D)
  have hIndicesω : (e “ D) ⊆ (ω : V) := image_subset_of_mem_function he
  obtain ⟨N, hN, hBound⟩ := hIndices.bounded_in_omega hIndicesω
  refine ⟨N, hN, ?_⟩
  intro x hx
  obtain ⟨U, hU, hxU⟩ := mem_sUnion_iff.mp (hCoverD x hx)
  obtain ⟨n, hnω, hUn⟩ := exists_of_mem_function he U hU
  have hnN : n ∈ N := hBound n (mem_image_of_kpair_mem hU hUn)
  have hfn : f ‘ n = U := by
    have hh := hSelected U hU
    rw [value_eq_of_kpair_mem he hUn] at hh
    exact hh
  obtain ⟨W, _, hnW⟩ := exists_of_mem_function hf n hnω
  have hWU : W = U := (value_eq_of_kpair_mem hf hnW).symm.trans hfn
  have hnU : ⟨n, U⟩ₖ ∈ f := hWU ▸ hnW
  exact mem_sUnion_iff.mpr ⟨U, mem_image_of_kpair_mem hnN hnU, hxU⟩

end LO.FirstOrder.SetTheory
