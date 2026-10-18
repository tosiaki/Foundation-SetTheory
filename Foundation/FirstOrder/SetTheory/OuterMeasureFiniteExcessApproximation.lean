module

public import Foundation.FirstOrder.SetTheory.OuterMeasureFiniteMassApproximation

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
/-- A measurable subset splits every containing test set, whether or not
that test set is measurable. -/
theorem IsOuterMeasureMeasurable.superset_value_eq_add {ν X A C : V}
    (hA : IsOuterMeasureMeasurable ν X A) (hC : C ⊆ X) (hAC : A ⊆ C) :
    ν ‘ C = extendedNonnegativeRealAdd (ν ‘ A) (ν ‘ (C \ A)) := by
  have he : C ∩ A = A := by
    ext x
    exact ⟨fun hx ↦ (mem_inter_iff.mp hx).2,
      fun hx ↦ mem_inter_iff.mpr ⟨hAC x hx, hx⟩⟩
  simpa only [he] using hA.2 C hC

/-- Finite measurable mass can be cancelled from an extended cover bound.
The containing set itself need not be measurable. -/
theorem IsOuterMeasureMeasurable.excess_le_of_cover_le_add {ν X A C ε : V}
    (hA : IsOuterMeasureMeasurable ν X A) (hν : IsOuterMeasureOn ν X)
    (hFinite : ν ‘ A ∈ (reals : V)) (hC : C ⊆ X) (hAC : A ⊆ C)
    (hε : realLE realZero ε)
    (hBound : extendedNonnegativeRealLE (ν ‘ C)
      (extendedNonnegativeRealAdd (ν ‘ A) ε)) :
    extendedNonnegativeRealLE (ν ‘ (C \ A)) ε := by
  rw [extendedNonnegativeRealAdd_eq_realAdd hFinite hε.2.1] at hBound
  have hCReal : ν ‘ C ∈ (reals : V) :=
    hBound.finite_of_right_real (realAdd_mem_reals hFinite hε.2.1)
  have hDiffC : C \ A ⊆ C := fun x hx ↦ (mem_sdiff_iff.mp hx).1
  have hDiffReal := hν.value_real_of_subset_finite hC hDiffC hCReal
  have hSplit := hA.superset_value_eq_add hC hAC
  rw [extendedNonnegativeRealAdd_eq_realAdd hFinite hDiffReal] at hSplit
  have hCmp := hBound.to_realLE (realAdd_mem_reals hFinite hε.2.1)
  rw [hSplit] at hCmp
  have hSmall : realLE (ν ‘ (C \ A)) ε := by
    simpa only [realAdd_add_left_neg hFinite hDiffReal,
      realAdd_add_left_neg hFinite hε.2.1] using
        realLE_add_right hCmp (realNeg_mem_reals hFinite)
  exact ⟨hν.value_mem (subset_trans hDiffC hC),
    mem_extendedNonnegativeReals.mpr (Or.inr hε), hSmall.2.2⟩

/-- Strict finite cover bounds give strict excess bounds, with no
measurability assumption on the containing cover union. -/
theorem IsOuterMeasureMeasurable.excess_lt_of_cover_lt_add {ν X A C ε : V}
    (hA : IsOuterMeasureMeasurable ν X A) (hν : IsOuterMeasureOn ν X)
    (hFinite : ν ‘ A ∈ (reals : V)) (hC : C ⊆ X) (hAC : A ⊆ C)
    (hε : ε ∈ (reals : V)) (hBound : realLT (ν ‘ C) (realAdd (ν ‘ A) ε)) :
    realLT (ν ‘ (C \ A)) ε := by
  have hDiffC : C \ A ⊆ C := fun x hx ↦ (mem_sdiff_iff.mp hx).1
  have hDiffReal := hν.value_real_of_subset_finite hC hDiffC hBound.1
  have hSplit := hA.superset_value_eq_add hC hAC
  rw [extendedNonnegativeRealAdd_eq_realAdd hFinite hDiffReal] at hSplit
  rw [hSplit] at hBound
  simpa only [realAdd_add_left_neg hFinite hDiffReal,
    realAdd_add_left_neg hFinite hε] using
      realLT_add_right hBound (realNeg_mem_reals hFinite)

/-- A finite measurable set admits a countable source cover with arbitrarily
small strict excess. Only one near-optimal cover is selected, so no countable
choice is required. Semiring operations and source-function typing are not
needed once the outer-measure cover-infimum representation is given. -/
theorem IsOuterMeasureOn.exists_countable_source_cover_excess_lt {ν μ B X A ε : V}
    (hν : IsOuterMeasureOn ν X)
    (hVal : ∀ E ⊆ X, ν ‘ E = coverOuterMeasureValue μ B E)
    (hBX : ∀ D ∈ B, D ⊆ X)
    (hMeas : ∀ D ∈ B, IsOuterMeasureMeasurable ν X D)
    (hA : IsOuterMeasureMeasurable ν X A) (hFinite : ν ‘ A ∈ (reals : V))
    (hε : realLT realZero ε) :
    ∃ H, H ⊆ B ∧ H ≤# (ω : V) ∧ A ⊆ ⋃ˢ H ∧
      ⋃ˢ H ∈ generatedSigmaAlgebra B X ∧ IsOuterMeasureMeasurable ν X (⋃ˢ H) ∧
      realLT (ν ‘ ((⋃ˢ H) \ A)) ε := by
  obtain ⟨H, hHB, hCount, hCover, hGenerated, hUnionMeas, hUnionSmall⟩ :=
    hν.exists_countable_source_cover_mass_lt_add hVal hBX hMeas hA.1 hFinite hε
  exact ⟨H, hHB, hCount, hCover, hGenerated, hUnionMeas,
    hA.excess_lt_of_cover_lt_add hν hFinite hUnionMeas.1 hCover hε.2.1 hUnionSmall⟩

theorem IsOuterMeasureOn.exists_semiring_cover_excess_lt {ν μ B X A ε : V}
    (hν : IsOuterMeasureOn ν X)
    (hVal : ∀ E ⊆ X, ν ‘ E = coverOuterMeasureValue μ B E)
    (hB : IsSemiringOfSubsetsOn B X)
    (hMeas : ∀ D ∈ B, IsOuterMeasureMeasurable ν X D)
    (hA : IsOuterMeasureMeasurable ν X A) (hFinite : ν ‘ A ∈ (reals : V))
    (hε : realLT realZero ε) :
    ∃ H, H ⊆ B ∧ H ≤# (ω : V) ∧ A ⊆ ⋃ˢ H ∧
      ⋃ˢ H ∈ generatedSigmaAlgebra B X ∧ IsOuterMeasureMeasurable ν X (⋃ˢ H) ∧
      realLT (ν ‘ ((⋃ˢ H) \ A)) ε :=
  hν.exists_countable_source_cover_excess_lt hVal hB.1 hMeas hA hFinite hε

theorem IsOuterMeasureOn.exists_semiring_cover_excess_le {ν μ B X A ε : V}
    (hν : IsOuterMeasureOn ν X)
    (hVal : ∀ E ⊆ X, ν ‘ E = coverOuterMeasureValue μ B E)
    (hB : IsSemiringOfSubsetsOn B X)
    (hMeas : ∀ D ∈ B, IsOuterMeasureMeasurable ν X D)
    (hA : IsOuterMeasureMeasurable ν X A) (hFinite : ν ‘ A ∈ (reals : V))
    (hε : realLT realZero ε) :
    ∃ H, H ⊆ B ∧ H ≤# (ω : V) ∧ A ⊆ ⋃ˢ H ∧
      ⋃ˢ H ∈ generatedSigmaAlgebra B X ∧ IsOuterMeasureMeasurable ν X (⋃ˢ H) ∧
      extendedNonnegativeRealLE (ν ‘ ((⋃ˢ H) \ A)) ε := by
  obtain ⟨H, hHB, hCount, hCover, hGen, hMeasC, hSmall⟩ :=
    hν.exists_semiring_cover_excess_lt hVal hB hMeas hA hFinite hε
  exact ⟨H, hHB, hCount, hCover, hGen, hMeasC,
    hν.value_mem (fun x hx ↦ hMeasC.1 x (mem_sdiff_iff.mp hx).1),
    mem_extendedNonnegativeReals.mpr (Or.inr (realLE_of_realLT hε)),
    (realLE_of_realLT hSmall).2.2⟩

end LO.FirstOrder.SetTheory
