module

public import Foundation.FirstOrder.SetTheory.OuterMeasureCoverFlattening
public import Foundation.FirstOrder.SetTheory.ExtendedFiniteRowBounds

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Flatten explicit countable covers with explicit term sequences.
The resulting union cover costs no more than the sum of the row costs.
All selection has already occurred in the supplied data, so this is ZF. -/
theorem exists_boundedFlattenedCountableCover {μ B t F T a c u : V}
    (ht : t ∈ T ^ (ω : V)) (hF : F ∈ (B ^ (ω : V)) ^ (ω : V))
    (ha : a ∈ ((extendedNonnegativeReals : V) ^ (ω : V)) ^ (ω : V))
    (hCover : ∀ n ∈ (ω : V), (t ‘ n) ⊆ ⋃ˢ (range (F ‘ n)))
    (hTerms : ∀ n ∈ (ω : V), ∀ k ∈ (ω : V), (a ‘ n) ‘ k = μ ‘ ((F ‘ n) ‘ k))
    (hCosts : ∀ n ∈ (ω : V), HasExtendedNonnegativeSum (a ‘ n) (c ‘ n))
    (hTotal : HasExtendedNonnegativeSum c u) :
    ∃ s, IsCountableCoverCost μ B (⋃ˢ (range t)) s ∧ extendedNonnegativeRealLE s u := by
  obtain ⟨e, he⟩ := (prod_cardEQ_self_of_isCardinal_of_ω_subset
    (V := V) isCardinal_ω (subset_refl (ω : V))).symm.exists_bijective
  obtain ⟨f, hf, hFVal⟩ := exists_flattenedSequence hF he
  obtain ⟨b, hb, hBVal⟩ := exists_flattenedSequence ha he
  have hVal : ∀ j ∈ (ω : V), b ‘ j = μ ‘ (f ‘ j) := by
    intro j hj
    obtain ⟨n, hn, k, hk, hPair⟩ := mem_prod_iff.mp
      (range_subset_of_mem_function he.mem_function _ (value_mem_range he.mem_function hj))
    rw [hBVal j hj, hFVal j hj, hPair, kpair.π₁_kpair, kpair.π₂_kpair]
    exact hTerms n hn k hk
  obtain ⟨s, hs⟩ := exists_extendedNonnegativeSum hb
  exact ⟨s, ⟨f, hf, flattenedSequence_covers_union hF hCover ht he hf hFVal,
    b, hb, hVal, hs⟩, hs.flatten_le hTotal he.mem_function he.injective hBVal hCosts⟩

theorem coverOuterMeasureValue_union_le_coverCosts {μ B t F T a c u : V}
    (ht : t ∈ T ^ (ω : V)) (hF : F ∈ (B ^ (ω : V)) ^ (ω : V))
    (ha : a ∈ ((extendedNonnegativeReals : V) ^ (ω : V)) ^ (ω : V))
    (hCover : ∀ n ∈ (ω : V), (t ‘ n) ⊆ ⋃ˢ (range (F ‘ n)))
    (hTerms : ∀ n ∈ (ω : V), ∀ k ∈ (ω : V), (a ‘ n) ‘ k = μ ‘ ((F ‘ n) ‘ k))
    (hCosts : ∀ n ∈ (ω : V), HasExtendedNonnegativeSum (a ‘ n) (c ‘ n))
    (hTotal : HasExtendedNonnegativeSum c u) :
    extendedNonnegativeRealLE (coverOuterMeasureValue μ B (⋃ˢ (range t))) u := by
  obtain ⟨s, hs, hsu⟩ := exists_boundedFlattenedCountableCover ht hF ha hCover hTerms hCosts hTotal
  exact extendedNonnegativeRealLE_trans (coverOuterMeasureValue_le_cost hs) hsu

end LO.FirstOrder.SetTheory
