module

public import Foundation.FirstOrder.SetTheory.SemiringCompactCoverBounds
public import Foundation.FirstOrder.SetTheory.OuterMeasureCountableSubadditivity
public import Foundation.FirstOrder.SetTheory.CountableChoiceSelection

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Source mass can be approximated from inside by a source set contained
in a compact subset of the original source. Compact sets need not be source
members, and the source masses may be extended-valued. -/
def HasCompactInnerApproximations (μ B T : V) : Prop :=
  ∀ A ∈ B, ∀ ε, realLT realZero ε → ∃ E ∈ B, ∃ K,
    IsCompactSubset T K ∧ E ⊆ K ∧ K ⊆ A ∧
      extendedNonnegativeRealLE (μ ‘ A) (extendedNonnegativeRealAdd (μ ‘ E) ε)

instance HasCompactInnerApproximations.definable :
    ℒₛₑₜ-relation₃[V] HasCompactInnerApproximations := by
  unfold HasCompactInnerApproximations realZero
  definability

/-- Every source member has an open enlargement contained in a source
member of arbitrarily close mass. Open sets need not be source members. -/
def HasOpenOuterApproximations (μ B T : V) : Prop :=
  ∀ A ∈ B, ∀ ε, realLT realZero ε →
    ∃ F ∈ B, ∃ U ∈ Topology.topology T, A ⊆ U ∧ U ⊆ F ∧
      extendedNonnegativeRealLE (μ ‘ F) (extendedNonnegativeRealAdd (μ ‘ A) ε)

instance HasOpenOuterApproximations.definable :
    ℒₛₑₜ-relation₃[V] HasOpenOuterApproximations := by
  unfold HasOpenOuterApproximations realZero
  definability

/-- Countable choice selects outer approximations together with their open
intermediaries. Summable termwise errors bound the enlarged cover's total
cost, without requiring any term or total to be finite. -/
theorem HasOpenOuterApproximations.exists_summable_open_cover_perturbation
    {μ B T f a s ε δ : V} (hOuter : HasOpenOuterApproximations μ B T)
    (hCC : HasCountableChoice V) (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B)
    (hf : f ∈ B ^ (ω : V)) (hs : HasExtendedNonnegativeSum a s)
    (hTerms : ∀ i ∈ (ω : V), a ‘ i = μ ‘ (f ‘ i))
    (hError : HasExtendedNonnegativeSum ε δ)
    (hPositive : ∀ i ∈ (ω : V), realLT realZero (ε ‘ i)) :
    ∃ F ∈ B ^ (ω : V), ∃ g ∈ (Topology.topology T) ^ (ω : V), ∃ c t,
      HasExtendedNonnegativeSum c t ∧
      (∀ i ∈ (ω : V), f ‘ i ⊆ g ‘ i ∧ g ‘ i ⊆ F ‘ i) ∧
      (∀ i ∈ (ω : V), c ‘ i = μ ‘ (F ‘ i)) ∧
      extendedNonnegativeRealLE t (extendedNonnegativeRealAdd s δ) := by
  let R : V → V → Prop := fun i p ↦
    f ‘ i ⊆ kpair.π₂ p ∧ kpair.π₂ p ⊆ kpair.π₁ p ∧
      extendedNonnegativeRealLE (μ ‘ (kpair.π₁ p))
        (extendedNonnegativeRealAdd (a ‘ i) (ε ‘ i))
  have hR : ℒₛₑₜ-relation[V] R := by dsimp [R]; definability
  obtain ⟨d, hd, hSelected⟩ := hCC.select_definable_relation
    (CardLE.refl (ω : V)) R hR (Y := B ×ˢ Topology.topology T) (by
      intro i hi
      have hfi := range_subset_of_mem_function hf _ (value_mem_range hf hi)
      obtain ⟨F, hFB, U, hUT, hIn, hOut, hMass⟩ := hOuter (f ‘ i) hfi (ε ‘ i) (hPositive i hi)
      refine ⟨⟨F, U⟩ₖ, kpair_mem_iff.mpr ⟨hFB, hUT⟩, ?_⟩
      dsimp [R]
      simp only [kpair.π₁_kpair, kpair.π₂_kpair]
      exact ⟨hIn, hOut, (hTerms i hi).symm ▸ hMass⟩)
  have hFirst : ∀ i ∈ (ω : V), kpair.π₁ (d ‘ i) ∈ B := by
    intro i hi
    obtain ⟨F, hF, U, _, hPair⟩ := mem_prod_iff.mp
      (range_subset_of_mem_function hd _ (value_mem_range hd hi))
    simpa only [hPair, kpair.π₁_kpair] using hF
  have hSecond : ∀ i ∈ (ω : V), kpair.π₂ (d ‘ i) ∈ Topology.topology T := by
    intro i hi
    obtain ⟨F, _, U, hU, hPair⟩ := mem_prod_iff.mp
      (range_subset_of_mem_function hd _ (value_mem_range hd hi))
    simpa only [hPair, kpair.π₂_kpair] using hU
  obtain ⟨F, hF, hFG⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) B (fun i ↦ kpair.π₁ (d ‘ i)) (by definability) hFirst
  obtain ⟨g, hg, hgG⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) (Topology.topology T) (fun i ↦ kpair.π₂ (d ‘ i)) (by definability) hSecond
  have hFv : ∀ i ∈ (ω : V), F ‘ i = kpair.π₁ (d ‘ i) :=
    fun i hi ↦ value_eq_of_kpair_mem hF ((hFG i hi _).mpr rfl)
  have hgv : ∀ i ∈ (ω : V), g ‘ i = kpair.π₂ (d ‘ i) :=
    fun i hi ↦ value_eq_of_kpair_mem hg ((hgG i hi _).mpr rfl)
  obtain ⟨c, hc, hcG⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) extendedNonnegativeReals (fun i ↦ μ ‘ (F ‘ i)) (by definability) (by
      intro i hi
      exact range_subset_of_mem_function hμ _ (value_mem_range hμ
        (range_subset_of_mem_function hF _ (value_mem_range hF hi))))
  have hcv : ∀ i ∈ (ω : V), c ‘ i = μ ‘ (F ‘ i) :=
    fun i hi ↦ value_eq_of_kpair_mem hc ((hcG i hi _).mpr rfl)
  obtain ⟨t, ht⟩ := exists_extendedNonnegativeSum hc
  refine ⟨F, hF, g, hg, c, t, ht, ?_, hcv, ?_⟩
  · intro i hi
    rw [hFv i hi, hgv i hi]
    exact ⟨(hSelected i hi).1, (hSelected i hi).2.1⟩
  · apply hs.le_add_of_terms_le hError ht
    intro i hi
    rw [hcv i hi, hFv i hi]
    exact (hSelected i hi).2.2

/-- Finite-partition additivity, compact inner approximation, and open
outer approximation imply source countable-cover subadditivity. Countable
choice is used only to select the countable outer approximations; no source
mass finiteness, sigma-finiteness, or full choice is assumed. -/
theorem IsExtendedFinitePartitionAdditiveOn.cover_subadditive_of_compact_approximations
    {μ B X T : V} (hAdd : IsExtendedFinitePartitionAdditiveOn μ B)
    (hCC : HasCountableChoice V) (hB : IsSemiringOfSubsetsOn B X)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B)
    (hInner : HasCompactInnerApproximations μ B T)
    (hOuter : HasOpenOuterApproximations μ B T) :
    IsExtendedCoverSubadditiveOn μ B := by
  intro A hA s hCost
  obtain ⟨f, hf, hCover, a, _, hTerms, hSum⟩ := hCost
  have hMassA := range_subset_of_mem_function hμ _ (value_mem_range hμ hA)
  rcases mem_extendedNonnegativeReals.mp hSum.mem_extendedNonnegativeReals with hInf | hs
  · rw [hInf]
    exact extendedNonnegativeRealLE_infinity hMassA
  · apply extendedNonnegativeRealLE_of_arbitrarily_small_errors hs.2.1
    intro b hb
    let η : V := realMul b (realHalf : V)
    have hη : realLT realZero η := realMul_pos hb realHalf_pos
    have hηE := mem_extendedNonnegativeReals.mpr (Or.inr (realLE_of_realLT hη))
    obtain ⟨E, hE, K, hK, hEK, hKA, hInnerMass⟩ := hInner A hA η hη
    obtain ⟨ε, _, δ, hError, hδ, hPositive⟩ := exists_positive_extendedSummable_budget_zf hη
    obtain ⟨F, hF, g, hg, c, t, ht, hSides, hMass, hBound⟩ :=
      hOuter.exists_summable_open_cover_perturbation hCC hμ hf hSum hTerms hError hPositive
    have hKCover : K ⊆ ⋃ˢ (range g) := by
      intro x hx
      obtain ⟨U, hU, hxU⟩ := mem_sUnion_iff.mp (hCover x (hKA x hx))
      obtain ⟨i, hiU⟩ := mem_range_iff.mp hU
      have hi := (mem_of_mem_functions hf hiU).1
      have hxi : x ∈ f ‘ i := (value_eq_of_kpair_mem hf hiU).symm ▸ hxU
      exact mem_sUnion_iff.mpr ⟨g ‘ i, value_mem_range hg hi, (hSides i hi).1 x hxi⟩
    have hCompact := hAdd.compact_cover_le hB hμ hE hK hEK hF hg
      (fun i hi ↦ (hSides i hi).2) hKCover ht hMass
    have hEUpper := extendedNonnegativeRealLE_trans hCompact hBound
    have hAUpper := extendedNonnegativeRealLE_trans hInnerMass
      (extendedNonnegativeRealLE_add_right hEUpper hηE)
    have hDouble : realAdd η η = b := realMul_half_add_self hb.2.1
    have hSmall := realLT_add_right hδ hη.2.1
    rw [hDouble] at hSmall
    refine ⟨realAdd δ η, hSmall, ?_⟩
    simpa only [extendedNonnegativeRealAdd_assoc hSum.mem_extendedNonnegativeReals
      hError.mem_extendedNonnegativeReals hηE,
      extendedNonnegativeRealAdd_eq_realAdd hδ.1 hη.2.1] using hAUpper

end LO.FirstOrder.SetTheory
