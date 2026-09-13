module

public import Foundation.FirstOrder.SetTheory.BooleanAntichainRefinement
public import Foundation.FirstOrder.SetTheory.CardinalPowerReduction
public import Foundation.FirstOrder.SetTheory.SingularPowerPlateau

@[expose] public section

namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem HasChoice.cardinalFamilySup_cardLE (hAC : HasChoice V) {F I A : V}
    (hF : IsCardinalFamilyOn F I) (hBound : ∀ i ∈ I, F ‘ i ≤# A) :
    indexedCardinalSup F ≤# A := by
  have hA := hAC.card_spec A
  have hSub := hF.sup_subset (fun i hi ↦
    (cardLE_iff_subset_of_isCardinal (hF.2.2 i hi) hA.1).mp ((hBound i hi).trans hA.2.ge))
  exact (cardLE_of_subset hSub).trans hA.2.le

namespace IsCompleteBooleanAlgebraOn
variable {B j m c z o p : V} (h : IsCompleteBooleanAlgebraOn B j m c z o)
include h

/-- Finite requested sizes are handled by an omega-sized partition. This
avoids imposing infinite values on a cofinal cardinal family. -/
theorem interval_antichain_at_least {μ : V} (hp : p ∈ B) (hpz : p ≠ z)
    (hμ : IsCardinal μ) (hμs : μ ∈ booleanIntervalSaturation B m c z p)
    (hωs : (ω : V) ∈ booleanIntervalSaturation B m c z p) :
    ∃ A : V, IsBooleanAntichainOn A B m z ∧ A ⊆ booleanInterval B m p ∧ μ ≤# A := by
  have hInf : ∀ ν : V, IsCardinal ν → (ω : V) ⊆ ν →
      ν ∈ booleanIntervalSaturation B m c z p →
      ∃ A : V, IsBooleanAntichainOn A B m z ∧ A ⊆ booleanInterval B m p ∧ ν ≤# A := by
    intro ν hν hων hνs
    obtain ⟨A, hA, he⟩ := partition_exists_below_booleanSaturation hν hων hνs
    exact ⟨A, (h.1.interval_antichain_iff hp hA.1.1).mp hA.1, hA.1.1, he.ge⟩
  letI : IsOrdinal μ := hμ.1
  rcases IsOrdinal.subset_or_supset (α := μ) (β := (ω : V)) with hμω | hωμ
  · obtain ⟨A, hA, hSub, hLE⟩ := hInf ω isCardinal_ω (subset_refl _) hωs
    exact ⟨A, hA, hSub, (cardLE_of_subset hμω).trans hLE⟩
  · exact hInf μ hμ hωμ hμs

/-- A stable element cannot have singular limit-cardinal saturation:
refine a cf(kappa)-sized partition by cofinally large antichains. -/
theorem stable_saturation_not_singular_limit (hAC : HasChoice V)
    (hp : IsSaturationStableBooleanElement B m c z p)
    (hκ : IsLimitCardinal (booleanIntervalSaturation B m c z p)) :
    cofinality (booleanIntervalSaturation B m c z p) ∉ booleanIntervalSaturation B m c z p := by
  let κ := booleanIntervalSaturation B m c z p
  let δ := cofinality κ
  have hκLim := isLimitOrdinal_of_isCardinal_of_ω_subset hκ.1 hκ.2.1
  have hδ := cofinality_isCardinal_of_isLimitOrdinal hκLim
  have hωδ := omega_subset_of_isLimitOrdinal (cofinality_isLimitOrdinal_of_isLimitOrdinal hκLim)
  letI : IsOrdinal κ := hκ.1.1
  letI : IsOrdinal δ := hδ.1
  intro hδκ
  have hωκ : (ω : V) ∈ κ := by
    rcases IsOrdinal.subset_iff.mp hωδ with he | hm
    · rw [he]
      exact hδκ
    · exact hκ.1.1.transitive _ hδκ _ hm
  obtain ⟨P, hP, hPe⟩ := partition_exists_below_booleanSaturation hδ hωδ hδκ
  have hPAnti : IsBooleanAntichainOn P B m z := (h.1.interval_antichain_iff hp.1 hP.1.1).mp hP.1
  obtain ⟨f, hf⟩ := hPe.symm.exists_bijective
  have hfB : f ∈ B ^ δ := mem_function_of_mem_function_of_subset hf.mem_function hPAnti.1
  have hRange : IsBooleanAntichainOn (range f) B m z := by simpa only [hf.range_eq] using hPAnti
  have hfp : ∀ i ∈ δ, f ‘ i ∈ booleanInterval B m p := fun i hi ↦
    hP.1.1 _ (hf.range_eq ▸ value_mem_range hf.mem_function hi)
  have hfNz : ∀ i ∈ δ, f ‘ i ≠ z := fun i hi he ↦
    hPAnti.2.1 (he ▸ (hf.range_eq ▸ value_mem_range hf.mem_function hi))
  obtain ⟨F, hF, _, hFκ, _, hSup⟩ := hκ.exists_cofinal_cardinal_family
  obtain ⟨A, hA, hBound, hOrigin⟩ := h.1.exists_antichain_refinement hAC hfB hf.injective hRange
    (F := F) (by
      intro i hi
      have he := hp.2.2 _ (hfp i hi) (hfNz i hi)
      exact h.interval_antichain_at_least (mem_booleanInterval.mp (hfp i hi)).1 (hfNz i hi)
        (hF.2.2 i hi) (he ▸ hFκ i hi) (he ▸ hωκ))
  have hAI : A ⊆ booleanInterval B m p := by
    intro a ha
    obtain ⟨i, hi, hai⟩ := hOrigin a ha
    have hParent := (h.1.mem_interval_iff_le hp.1).mp (hfp i hi)
    exact h.1.interval_subset_of_le hParent.1 hp.1 hParent.2 a hai
  have hLE : κ ≤# A := by
    simpa only [hSup] using hAC.cardinalFamilySup_cardLE hF hBound
  exact (h.interval_isComplete hp.1 hp.2.1).saturation_not_cardLE_antichain
    ((h.1.interval_antichain_iff hp.1 hAI).mpr hA) hLE

/-- Saturation is regular at every stable element, including atoms (whose
saturation is omega). Successor cardinals use the existing AC theorem. -/
theorem stable_saturation_regular (hAC : HasChoice V)
    (hp : IsSaturationStableBooleanElement B m c z p) :
    IsRegular (booleanIntervalSaturation B m c z p) := by
  let κ := booleanIntervalSaturation B m c z p
  have hκ := booleanIntervalSaturation_isCardinal B m c z p
  have hωκ := omega_subset_booleanIntervalSaturation B m c z p
  by_cases hLimit : IsLimitCardinal κ
  · have hLim := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ
    letI : IsOrdinal κ := hκ.1
    letI : IsOrdinal (cofinality κ) := (cofinality_isCardinal_of_isLimitOrdinal hLim).1
    rcases IsOrdinal.subset_iff.mp (cofinality_subset_of_isLimitOrdinal hLim) with he | hm
    · exact he
    · exact (h.stable_saturation_not_singular_limit hAC hp hLimit hm).elim
  · exact hAC.regular_of_not_limitCardinal hκ hωκ hLimit

end IsCompleteBooleanAlgebraOn
end LO.FirstOrder.SetTheory
