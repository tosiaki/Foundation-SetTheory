module

public import Foundation.FirstOrder.SetTheory.DominatingScale
public import Foundation.FirstOrder.SetTheory.Pseudointersection
public import Foundation.FirstOrder.SetTheory.StationaryCofinalMatrix

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Diagonal strict eventual domination of an at-most-countable family.
The injection indexing the family also handles finite and empty families. -/
theorem exists_nat_eventual_strict_bound (hAC : HasChoice V) {H : V}
    (hH : H ⊆ (ω : V) ^ (ω : V)) (hc : H ≤# (ω : V)) :
    ∃ g ∈ (ω : V) ^ (ω : V), ∀ f ∈ H, NatEventuallyLT f g := by
  obtain ⟨e, he, hi⟩ := hc
  have hBound : ∀ n ∈ (ω : V), ∃ k ∈ (ω : V),
      ∀ f ∈ H, e ‘ f ∈ n → f ‘ n ∈ k := by
    intro n hn
    obtain ⟨v, hv, hvg⟩ := graph_exists_mem_function_of_definableFunction H ω
      (fun f ↦ f ‘ n) (by definability) (fun f hf ↦
        range_subset_of_mem_function (hH f hf) _ (value_mem_range (hH f hf) hn))
    have hFin := (codedInitialFamily_finite he hi hn).image_of_mem_function hv
      (show codedInitialFamily e H n ⊆ H from sep_subset)
    obtain ⟨k, hk, hVk⟩ := hFin.bounded_in_omega (image_subset_of_mem_function hv)
    refine ⟨k, hk, ?_⟩
    intro f hf hef
    exact hVk _ (mem_image_iff.mpr ⟨f, mem_codedInitialFamily.mpr ⟨hf, hef⟩,
      (hvg f hf _).mpr rfl⟩)
  obtain ⟨g, hg, hgs⟩ := hAC.select_definable_relation ω ω
    (fun n k ↦ ∀ f ∈ H, e ‘ f ∈ n → f ‘ n ∈ k) (by definability) hBound
  refine ⟨g, hg, ?_⟩
  intro f hf
  have hef := range_subset_of_mem_function he _ (value_mem_range he hf)
  exact ⟨succ (e ‘ f), ω_succ_closed hef, fun n hn hmn ↦
    hgs n hn f hf (hmn _ (mem_succ_self _))⟩

end LO.FirstOrder.SetTheory
