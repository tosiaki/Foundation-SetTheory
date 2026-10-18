module

public import Foundation.FirstOrder.SetTheory.OuterMeasureFiniteExcessApproximation
public import Foundation.FirstOrder.SetTheory.OuterMeasureLocalizedCovers
public import Foundation.FirstOrder.SetTheory.PositiveSummableBudgetZF
public import Foundation.FirstOrder.SetTheory.SemiringCountableDisjointization
public import Foundation.FirstOrder.SetTheory.SemiringMeasureExtension
public import Foundation.FirstOrder.SetTheory.OuterMeasureSigmaHull
public import Foundation.FirstOrder.SetTheory.OuterMeasureNullCompletion

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Sigma-finite measurable source sets admit countable source covers with
arbitrarily small excess for every measurable set, including sets of infinite
mass. Countable choice selects the localized covers, and a positive summable
budget controls their combined error. No semiring operations are needed here. -/
theorem IsOuterMeasureOn.exists_sigmaFinite_source_cover_excess_le
    {ν μ B X A ε : V} (hν : IsOuterMeasureOn ν X)
    (hCC : HasCountableChoice V)
    (hVal : ∀ E ⊆ X, ν ‘ E = coverOuterMeasureValue μ B E)
    (hBX : ∀ D ∈ B, D ⊆ X)
    (hMeas : ∀ D ∈ B, IsOuterMeasureMeasurable ν X D)
    (hSigma : IsSigmaFiniteOn ν B X) (hA : IsOuterMeasureMeasurable ν X A)
    (hε : realLT realZero ε) :
    ∃ H, H ⊆ B ∧ H ≤# (ω : V) ∧ A ⊆ ⋃ˢ H ∧
      ⋃ˢ H ∈ generatedSigmaAlgebra B X ∧ IsOuterMeasureMeasurable ν X (⋃ˢ H) ∧
      extendedNonnegativeRealLE (ν ‘ ((⋃ˢ H) \ A)) ε := by
  obtain ⟨f, hf, hCoverX, hFinite⟩ := hSigma
  have hfB (n : V) (hn : n ∈ (ω : V)) : f ‘ n ∈ B :=
    range_subset_of_mem_function hf _ (value_mem_range hf hn)
  obtain ⟨a, ha, s, hs, hsε, hPos⟩ := exists_positive_extendedSummable_budget_zf hε
  let R : V → V → Prop := fun n J ↦ J ≤# (ω : V) ∧
    A ∩ (f ‘ n) ⊆ ⋃ˢ J ∧
    extendedNonnegativeRealLE (ν ‘ ((⋃ˢ J) \ (A ∩ (f ‘ n)))) (a ‘ n)
  have hR : ℒₛₑₜ-relation[V] R := by dsimp [R]; definability
  obtain ⟨g, hg, hChosen⟩ := hCC.select_definable_relation
    (Y := ℘ B) (CardLE.refl (ω : V)) R hR (by
      intro n hn
      have hLocal : IsOuterMeasureMeasurable ν X (A ∩ (f ‘ n)) :=
        hA.inter hν (hMeas _ (hfB n hn))
      have hLocalFinite : ν ‘ (A ∩ (f ‘ n)) ∈ (reals : V) :=
        hν.value_real_of_subset_finite (hBX _ (hfB n hn))
          (fun x hx ↦ (mem_inter_iff.mp hx).2) (hFinite n hn)
      obtain ⟨J, hJB, hCount, hCover, _, _, hSmall⟩ :=
        hν.exists_countable_source_cover_excess_lt hVal hBX hMeas hLocal hLocalFinite (hPos n hn)
      exact ⟨J, mem_power_iff.mpr hJB, hCount, hCover,
        hν.value_mem (fun x hx ↦ by
          obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp (mem_sdiff_iff.mp hx).1
          exact hBX D (hJB D hD) x hxD),
        range_subset_of_mem_function ha _ (value_mem_range ha hn),
        (realLE_of_realLT hSmall).2.2⟩)
  have hgB (n : V) (hn : n ∈ (ω : V)) : g ‘ n ⊆ B :=
    mem_power_iff.mp (range_subset_of_mem_function hg _ (value_mem_range hg hn))
  have hUnionX (n : V) (hn : n ∈ (ω : V)) : ⋃ˢ (g ‘ n) ⊆ X := by
    intro x hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
    exact hBX D (hgB n hn D hD) x hxD
  let H : V := ⋃ˢ range g
  have hHB : H ⊆ B := by
    intro D hD
    obtain ⟨J, hJ, hDJ⟩ := mem_sUnion_iff.mp hD
    obtain ⟨n, hnJ⟩ := mem_range_iff.mp hJ
    have hn := (mem_of_mem_functions hg hnJ).1
    exact hgB n hn D ((value_eq_of_kpair_mem hg hnJ).symm ▸ hDJ)
  have hCount : H ≤# (ω : V) := hCC.sUnion_range_countable hg
    (fun n hn ↦ (hChosen n hn).1)
  have hCX : ⋃ˢ H ⊆ X := by
    intro x hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
    exact hBX D (hHB D hD) x hxD
  have hCover : A ⊆ ⋃ˢ H := by
    intro x hx
    have hxX := hA.1 x hx
    rw [hCoverX] at hxX
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hxX
    obtain ⟨n, hnD⟩ := mem_range_iff.mp hD
    have hn := (mem_of_mem_functions hf hnD).1
    have hxLocal : x ∈ A ∩ (f ‘ n) := mem_inter_iff.mpr
      ⟨hx, (value_eq_of_kpair_mem hf hnD).symm ▸ hxD⟩
    obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp ((hChosen n hn).2.1 x hxLocal)
    exact mem_sUnion_iff.mpr ⟨C,
      mem_sUnion_iff.mpr ⟨g ‘ n, value_mem_range hg hn, hC⟩, hxC⟩
  obtain ⟨d, hd, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) (℘ X) (fun n ↦ (⋃ˢ (g ‘ n)) \ A) (by definability) (by
      intro n hn
      exact mem_power_iff.mpr (fun x hx ↦ hUnionX n hn x (mem_sdiff_iff.mp hx).1))
  have hdVal (n : V) (hn : n ∈ (ω : V)) : d ‘ n = (⋃ˢ (g ‘ n)) \ A :=
    value_eq_of_kpair_mem hd ((hGraph n hn _).mpr rfl)
  have hDiffCover : (⋃ˢ H) \ A ⊆ ⋃ˢ range d := by
    intro x hx
    obtain ⟨hxH, hxNot⟩ := mem_sdiff_iff.mp hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hxH
    obtain ⟨J, hJ, hDJ⟩ := mem_sUnion_iff.mp hD
    obtain ⟨n, hnJ⟩ := mem_range_iff.mp hJ
    have hn := (mem_of_mem_functions hg hnJ).1
    refine mem_sUnion_iff.mpr ⟨d ‘ n, value_mem_range hd hn, ?_⟩
    rw [hdVal n hn]
    exact mem_sdiff_iff.mpr ⟨mem_sUnion_iff.mpr ⟨D,
      (value_eq_of_kpair_mem hg hnJ).symm ▸ hDJ, hxD⟩, hxNot⟩
  obtain ⟨b, hb, t, ht, hMass⟩ := hν.exists_massSeries hd
  have hTerms : ∀ n ∈ (ω : V), extendedNonnegativeRealLE (b ‘ n) (a ‘ n) := by
    intro n hn
    rw [hMass n hn, hdVal n hn]
    have hLocalDiff : (⋃ˢ (g ‘ n)) \ (A ∩ (f ‘ n)) ⊆ X :=
      fun x hx ↦ hUnionX n hn x (mem_sdiff_iff.mp hx).1
    apply extendedNonnegativeRealLE_trans
      (hν.2.2.1 _ (fun x hx ↦ hUnionX n hn x (mem_sdiff_iff.mp hx).1)
        _ hLocalDiff ?_) (hChosen n hn).2.2
    intro x hx
    obtain ⟨hxU, hxA⟩ := mem_sdiff_iff.mp hx
    exact mem_sdiff_iff.mpr ⟨hxU, fun hh ↦ hxA (mem_inter_iff.mp hh).1⟩
  have hBudget : extendedNonnegativeRealLE s ε :=
    ⟨(hs.term_le zero_mem_ω).2.1,
      mem_extendedNonnegativeReals.mpr (Or.inr (realLE_of_realLT hε)),
      (realLE_of_realLT hsε).2.2⟩
  have hSmall := extendedNonnegativeRealLE_trans
    (hν.countable_cover_le_sum hd hb hMass ht
      (fun x hx ↦ hCX x (mem_sdiff_iff.mp hx).1) hDiffCover)
    (extendedNonnegativeRealLE_trans (ht.mono hs hTerms) hBudget)
  have hSourceGen : B ⊆ generatedSigmaAlgebra B X :=
    subset_generatedSigmaAlgebra (fun D hD ↦ mem_power_iff.mpr (hBX D hD))
  have hGen : ⋃ˢ H ∈ generatedSigmaAlgebra B X :=
    (generatedSigmaAlgebra_isSigmaAlgebra B X).2 H (subset_trans hHB hSourceGen) hCount
  have hMeasU : IsOuterMeasureMeasurable ν X (⋃ˢ H) := by
    apply mem_outerMeasureMeasurableSets.mp
    exact hν.measurableSets_isSigmaAlgebra.2 H
      (fun D hD ↦ mem_outerMeasureMeasurableSets.mpr (hMeas D (hHB D hD))) hCount
  exact ⟨H, hHB, hCount, hCover, hGen, hMeasU, hSmall⟩

theorem IsOuterMeasureOn.exists_sigmaFinite_semiring_cover_excess_le
    {ν μ B X A ε : V} (hν : IsOuterMeasureOn ν X)
    (hCC : HasCountableChoice V)
    (hVal : ∀ E ⊆ X, ν ‘ E = coverOuterMeasureValue μ B E)
    (hB : IsSemiringOfSubsetsOn B X)
    (hMeas : ∀ D ∈ B, IsOuterMeasureMeasurable ν X D)
    (hSigma : IsSigmaFiniteOn ν B X) (hA : IsOuterMeasureMeasurable ν X A)
    (hε : realLT realZero ε) :
    ∃ H, H ⊆ B ∧ H ≤# (ω : V) ∧ A ⊆ ⋃ˢ H ∧
      ⋃ˢ H ∈ generatedSigmaAlgebra B X ∧ IsOuterMeasureMeasurable ν X (⋃ˢ H) ∧
      extendedNonnegativeRealLE (ν ‘ ((⋃ˢ H) \ A)) ε :=
  hν.exists_sigmaFinite_source_cover_excess_le hCC hVal hB.1 hMeas hSigma hA hε

/-- A disjoint source cover with small excess exists even for arbitrary
Caratheodory-measurable sets, not only sets in the generated sigma algebra. -/
theorem IsOuterMeasureOn.exists_sigmaFinite_semiring_disjoint_cover_excess_le
    {ν μ B X A ε : V} (hν : IsOuterMeasureOn ν X)
    (hCC : HasCountableChoice V)
    (hVal : ∀ E ⊆ X, ν ‘ E = coverOuterMeasureValue μ B E)
    (hB : IsSemiringOfSubsetsOn B X)
    (hMeas : ∀ D ∈ B, IsOuterMeasureMeasurable ν X D)
    (hSigma : IsSigmaFiniteOn ν B X) (hA : IsOuterMeasureMeasurable ν X A)
    (hε : realLT realZero ε) :
    ∃ D, D ⊆ B ∧ D ≤# (ω : V) ∧ A ⊆ ⋃ˢ D ∧
      (∀ E ∈ D, ∀ F ∈ D, E ≠ F → E ∩ F = ∅) ∧
      ⋃ˢ D ∈ generatedSigmaAlgebra B X ∧ IsOuterMeasureMeasurable ν X (⋃ˢ D) ∧
      extendedNonnegativeRealLE (ν ‘ ((⋃ˢ D) \ A)) ε := by
  obtain ⟨H, hHB, hCount, hCover, hGen, hMeasU, hSmall⟩ :=
    hν.exists_sigmaFinite_semiring_cover_excess_le hCC hVal hB hMeas hSigma hA hε
  obtain ⟨D, hDB, hDCount, hUnion, hDisjoint⟩ :=
    hB.exists_countable_disjoint_refinement hCC hHB hCount
  exact ⟨D, hDB, hDCount, hUnion.symm ▸ hCover, hDisjoint,
    hUnion.symm ▸ hGen, hUnion.symm ▸ hMeasU, hUnion.symm ▸ hSmall⟩

/-- The requested generated-sigma-algebra form of disjoint approximation. -/
theorem IsOuterMeasureOn.exists_generatedSigma_disjoint_cover_excess_le
    {ν μ B X A ε : V} (hν : IsOuterMeasureOn ν X)
    (hCC : HasCountableChoice V)
    (hVal : ∀ E ⊆ X, ν ‘ E = coverOuterMeasureValue μ B E)
    (hB : IsSemiringOfSubsetsOn B X)
    (hMeas : ∀ D ∈ B, IsOuterMeasureMeasurable ν X D)
    (hSigma : IsSigmaFiniteOn ν B X) (hA : A ∈ generatedSigmaAlgebra B X)
    (hε : realLT realZero ε) :
    ∃ D, D ⊆ B ∧ D ≤# (ω : V) ∧ A ⊆ ⋃ˢ D ∧
      (∀ E ∈ D, ∀ F ∈ D, E ≠ F → E ∩ F = ∅) ∧
      ⋃ˢ D ∈ generatedSigmaAlgebra B X ∧ IsOuterMeasureMeasurable ν X (⋃ˢ D) ∧
      extendedNonnegativeRealLE (ν ‘ ((⋃ˢ D) \ A)) ε :=
  hν.exists_sigmaFinite_semiring_disjoint_cover_excess_le hCC hVal hB hMeas hSigma
    (mem_outerMeasureMeasurableSets.mp (hν.generatedSigmaAlgebra_subset_measurable hMeas A hA)) hε

/-- Every measurable set is between generated-sigma-algebra sets with a
null gap. Sigma-finiteness is required on the original measurable source,
and the only internal choice hypothesis is countable choice. -/
theorem IsOuterMeasureOn.exists_semiringGeneratedSigmaNullSandwich
    {ν μ B X A : V} (hν : IsOuterMeasureOn ν X)
    (hCC : HasCountableChoice V)
    (hVal : ∀ E ⊆ X, ν ‘ E = coverOuterMeasureValue μ B E)
    (hB : IsSemiringOfSubsetsOn B X)
    (hMeas : ∀ D ∈ B, IsOuterMeasureMeasurable ν X D)
    (hSigma : IsSigmaFiniteOn ν B X) (hA : IsOuterMeasureMeasurable ν X A) :
    ∃ L ∈ generatedSigmaAlgebra B X, ∃ U ∈ generatedSigmaAlgebra B X,
      L ⊆ A ∧ A ⊆ U ∧ ν ‘ (U \ L) = realZero := by
  apply hν.exists_sigmaNullSandwich_of_excess_approximation hCC
    (generatedSigmaAlgebra_isSigmaAlgebra B X) ?_ hA
  intro E hE ε hε
  obtain ⟨H, _, _, hCover, hGen, _, hSmall⟩ :=
    hν.exists_sigmaFinite_semiring_cover_excess_le hCC hVal hB hMeas hSigma hE hε
  exact ⟨⋃ˢ H, hGen, hCover, hSmall⟩

/-- Null sandwiches characterize the full Caratheodory sigma algebra: the
reverse direction uses completeness of every outer measure and is choice-free. -/
theorem IsOuterMeasureOn.measurable_iff_semiringGeneratedSigmaNullSandwich
    {ν μ B X A : V} (hν : IsOuterMeasureOn ν X)
    (hCC : HasCountableChoice V)
    (hVal : ∀ E ⊆ X, ν ‘ E = coverOuterMeasureValue μ B E)
    (hB : IsSemiringOfSubsetsOn B X)
    (hMeas : ∀ D ∈ B, IsOuterMeasureMeasurable ν X D)
    (hSigma : IsSigmaFiniteOn ν B X) :
    IsOuterMeasureMeasurable ν X A ↔
      ∃ L ∈ generatedSigmaAlgebra B X, ∃ U ∈ generatedSigmaAlgebra B X,
        L ⊆ A ∧ A ⊆ U ∧ ν ‘ (U \ L) = realZero :=
  hν.measurable_iff_sigma_null_sandwich (generatedSigmaAlgebra_isSigmaAlgebra B X)
    (hν.generatedSigmaAlgebra_subset_measurable hMeas)
    (fun _ hD ↦ hν.exists_semiringGeneratedSigmaNullSandwich hCC hVal hB hMeas hSigma hD)

/-- The measurable sets of a sigma-finite semiring cover outer measure are
exactly the null completion of the source-generated sigma algebra. -/
theorem IsOuterMeasureOn.semiringGeneratedSigmaNullCompletion_eq_measurableSets
    {ν μ B X : V} (hν : IsOuterMeasureOn ν X)
    (hCC : HasCountableChoice V)
    (hVal : ∀ E ⊆ X, ν ‘ E = coverOuterMeasureValue μ B E)
    (hB : IsSemiringOfSubsetsOn B X)
    (hMeas : ∀ D ∈ B, IsOuterMeasureMeasurable ν X D)
    (hSigma : IsSigmaFiniteOn ν B X) :
    sigmaNullCompletion ν (generatedSigmaAlgebra B X) X = outerMeasureMeasurableSets ν X :=
  hν.sigmaNullCompletion_eq_measurableSets (generatedSigmaAlgebra_isSigmaAlgebra B X)
    (hν.generatedSigmaAlgebra_subset_measurable hMeas)
    (fun _ hD ↦ hν.exists_semiringGeneratedSigmaNullSandwich hCC hVal hB hMeas hSigma hD)

end LO.FirstOrder.SetTheory
