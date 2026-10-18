module

public import Foundation.FirstOrder.SetTheory.OuterMeasureEnvelope
public import Foundation.FirstOrder.SetTheory.OuterMeasureFiniteMassApproximation
public import Foundation.FirstOrder.SetTheory.SemiringMeasureExtension
public import Foundation.FirstOrder.SetTheory.OuterMeasureNullLevels
public import Foundation.FirstOrder.SetTheory.ExtendedNonnegativeOrder

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Every carrier-contained set has a measurable envelope in the generated
sigma algebra of a sigma-finite measurable cover source. The original set
need not be measurable or have finite mass. Every measurable subset of the
envelope's gap is null; the gap itself is not asserted to be null.
Countable choice selects finite local envelopes, and their countable union
is an envelope. No semiring operations or further choice premise is used. -/
theorem IsOuterMeasureOn.exists_sigmaFinite_source_measurable_envelope
    {ν μ B X A : V} (hν : IsOuterMeasureOn ν X)
    (hCC : HasCountableChoice V)
    (hVal : ∀ E ⊆ X, ν ‘ E = coverOuterMeasureValue μ B E)
    (hBX : ∀ D ∈ B, D ⊆ X)
    (hMeas : ∀ D ∈ B, IsOuterMeasureMeasurable ν X D)
    (hSigma : IsSigmaFiniteOn ν B X) (hAX : A ⊆ X) :
    ∃ U ∈ generatedSigmaAlgebra B X, A ⊆ U ∧ IsOuterMeasureMeasurable ν X U ∧
      ∀ D, IsOuterMeasureMeasurable ν X D → D ⊆ U \ A → ν ‘ D = realZero := by
  obtain ⟨f, hf, hCoverX, hFinite⟩ := hSigma
  have hGen := generatedSigmaAlgebra_isSigmaAlgebra B X
  have hGenMeas := hν.generatedSigmaAlgebra_subset_measurable hMeas
  let R : V → V → Prop := fun n U ↦ A ∩ (f ‘ n) ⊆ U ∧
    ∀ D, IsOuterMeasureMeasurable ν X D → D ⊆ U \ (A ∩ (f ‘ n)) → ν ‘ D = realZero
  have hR : ℒₛₑₜ-relation[V] R := by
    dsimp [R]
    unfold realZero
    definability
  obtain ⟨g, hg, hChosen⟩ := hCC.select_definable_relation
    (Y := generatedSigmaAlgebra B X) (CardLE.refl (ω : V)) R hR (by
      intro n hn
      have hfB : f ‘ n ∈ B := range_subset_of_mem_function hf _ (value_mem_range hf hn)
      have hLocalX : A ∩ (f ‘ n) ⊆ X :=
        fun x hx ↦ hAX x (mem_inter_iff.mp hx).1
      have hLocalFinite : ν ‘ (A ∩ (f ‘ n)) ∈ (reals : V) :=
        hν.value_real_of_subset_finite (hBX _ hfB)
          (fun x hx ↦ (mem_inter_iff.mp hx).2) (hFinite n hn)
      obtain ⟨U, hUGen, hLocalU, _, hEnvelope⟩ :=
        hν.exists_sigmaEnvelope_of_mass_approximation hCC hGen hLocalX hLocalFinite (by
          intro ε hε
          obtain ⟨H, _, _, hCover, hGenerated, hUnionMeas, hUnionSmall⟩ :=
            hν.exists_countable_source_cover_mass_lt_add hVal hBX hMeas hLocalX hLocalFinite hε
          refine ⟨⋃ˢ H, hGenerated, hCover, ?_⟩
          rw [extendedNonnegativeRealAdd_eq_realAdd hLocalFinite hε.2.1]
          exact (realLE_of_realLT hUnionSmall).to_extendedNonnegativeRealLE
            ((zero_extendedNonnegativeRealLE (hν.value_mem hUnionMeas.1)).to_realLE hUnionSmall.1))
      exact ⟨U, hUGen, hLocalU, hEnvelope⟩)
  have hHullMeas (n : V) (hn : n ∈ (ω : V)) : IsOuterMeasureMeasurable ν X (g ‘ n) :=
    mem_outerMeasureMeasurableSets.mp
      (hGenMeas _ (range_subset_of_mem_function hg _ (value_mem_range hg hn)))
  let U : V := ⋃ˢ range g
  have hUGen : U ∈ generatedSigmaAlgebra B X :=
    hGen.2 _ (range_subset_of_mem_function hg)
      (range_cardLE_omega_of_mem_function_of_cardLE_omega (CardLE.refl (ω : V)) hg)
  have hAU : A ⊆ U := by
    intro x hx
    have hxX := hAX x hx
    rw [hCoverX] at hxX
    obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hxX
    obtain ⟨n, hnC⟩ := mem_range_iff.mp hC
    have hn := (mem_of_mem_functions hf hnC).1
    have hxLocal : x ∈ A ∩ (f ‘ n) :=
      mem_inter_iff.mpr ⟨hx, (value_eq_of_kpair_mem hf hnC).symm ▸ hxC⟩
    exact mem_sUnion_iff.mpr ⟨g ‘ n, value_mem_range hg hn, (hChosen n hn).1 x hxLocal⟩
  refine ⟨U, hUGen, hAU, mem_outerMeasureMeasurableSets.mp (hGenMeas U hUGen), ?_⟩
  intro D hD hGap
  obtain ⟨d, hd, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) (℘ X) (fun n ↦ D ∩ (g ‘ n)) (by definability)
    (fun _ _ ↦ mem_power_iff.mpr (fun x hx ↦ hD.1 x (mem_inter_iff.mp hx).1))
  have hDVal (n : V) (hn : n ∈ (ω : V)) : d ‘ n = D ∩ (g ‘ n) :=
    value_eq_of_kpair_mem hd ((hGraph n hn _).mpr rfl)
  have hNull : ∀ n ∈ (ω : V), ν ‘ (d ‘ n) = realZero := by
    intro n hn
    rw [hDVal n hn]
    apply (hChosen n hn).2
    · exact hD.inter hν (hHullMeas n hn)
    · intro x hx
      obtain ⟨hxD, hxG⟩ := mem_inter_iff.mp hx
      exact mem_sdiff_iff.mpr ⟨hxG,
        fun hxLocal ↦ (mem_sdiff_iff.mp (hGap x hxD)).2 (mem_inter_iff.mp hxLocal).1⟩
  have hUnion : ⋃ˢ range d = D := by
    ext x
    constructor
    · intro hx
      obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
      obtain ⟨n, hnC⟩ := mem_range_iff.mp hC
      have hn := (mem_of_mem_functions hd hnC).1
      have hxDN : x ∈ d ‘ n := (value_eq_of_kpair_mem hd hnC).symm ▸ hxC
      rw [hDVal n hn] at hxDN
      exact (mem_inter_iff.mp hxDN).1
    · intro hx
      obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp (mem_sdiff_iff.mp (hGap x hx)).1
      obtain ⟨n, hnC⟩ := mem_range_iff.mp hC
      have hn := (mem_of_mem_functions hg hnC).1
      refine mem_sUnion_iff.mpr ⟨d ‘ n, value_mem_range hd hn, ?_⟩
      rw [hDVal n hn]
      exact mem_inter_iff.mpr ⟨hx, (value_eq_of_kpair_mem hg hnC).symm ▸ hxC⟩
  simpa only [hUnion] using hν.null_sequence_union hd hNull

/-- Semiring-specialized interface to the arbitrary-set envelope theorem.
Only source containment is used from the semiring structure. -/
theorem IsOuterMeasureOn.exists_sigmaFinite_semiring_measurable_envelope
    {ν μ B X A : V} (hν : IsOuterMeasureOn ν X)
    (hCC : HasCountableChoice V)
    (hVal : ∀ E ⊆ X, ν ‘ E = coverOuterMeasureValue μ B E)
    (hB : IsSemiringOfSubsetsOn B X)
    (hMeas : ∀ D ∈ B, IsOuterMeasureMeasurable ν X D)
    (hSigma : IsSigmaFiniteOn ν B X) (hAX : A ⊆ X) :
    ∃ U ∈ generatedSigmaAlgebra B X, A ⊆ U ∧ IsOuterMeasureMeasurable ν X U ∧
      ∀ D, IsOuterMeasureMeasurable ν X D → D ⊆ U \ A → ν ‘ D = realZero :=
  hν.exists_sigmaFinite_source_measurable_envelope hCC hVal hB.1 hMeas hSigma hAX

end LO.FirstOrder.SetTheory
