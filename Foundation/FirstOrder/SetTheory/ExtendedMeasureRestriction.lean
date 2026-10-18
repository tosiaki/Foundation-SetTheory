module

public import Foundation.FirstOrder.SetTheory.ExtendedSetMeasure

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Restriction to a sub-sigma-algebra preserves extended measures. -/
theorem IsExtendedMeasureOn.of_agreement_on_subalgebra {μ ν B C X : V}
    (hμ : IsExtendedMeasureOn μ B X) (hC : IsSigmaAlgebraOfSubsetsOn C X)
    (hCB : C ⊆ B) (hν : ν ∈ (extendedNonnegativeReals : V) ^ C)
    (hVal : ∀ A ∈ C, ν ‘ A = μ ‘ A) : IsExtendedMeasureOn ν C X := by
  refine ⟨hC, hν, (hVal _ hC.1.empty_mem).trans hμ.2.2.1, ?_, ?_⟩
  · intro A hA D hD hAD
    rw [hVal A hA, hVal D hD]
    exact hμ.2.2.2.1 A (hCB A hA) D (hCB D hD) hAD
  · intro f hf hDis
    obtain ⟨a, ha, hMass, hSum⟩ := hμ.2.2.2.2 f
      (mem_function_of_mem_function_of_subset hf hCB) hDis
    have hUnion : ⋃ˢ (range f) ∈ C := hC.2 _ (range_subset_of_mem_function hf)
      (range_cardLE_omega_of_mem_function_of_cardLE_omega (CardLE.refl _) hf)
    refine ⟨a, ha, ?_, ?_⟩
    · intro n hn
      rw [hVal _ (range_subset_of_mem_function hf _ (value_mem_range hf hn))]
      exact hMass n hn
    · rwa [hVal _ hUnion]

theorem IsExtendedMeasureOn.exists_restriction {μ B C X : V}
    (hμ : IsExtendedMeasureOn μ B X) (hC : IsSigmaAlgebraOfSubsetsOn C X)
    (hCB : C ⊆ B) :
    ∃ ν, IsExtendedMeasureOn ν C X ∧ ∀ A ∈ C, ν ‘ A = μ ‘ A := by
  obtain ⟨ν, hν, hg⟩ := graph_exists_mem_function_of_definableFunction
    C extendedNonnegativeReals (fun A ↦ μ ‘ A) (by definability)
    (fun A hA ↦ range_subset_of_mem_function hμ.2.1 _
      (value_mem_range hμ.2.1 (hCB A hA)))
  have hVal : ∀ A ∈ C, ν ‘ A = μ ‘ A :=
    fun A hA ↦ value_eq_of_kpair_mem hν ((hg A hA _).mpr rfl)
  exact ⟨ν, hμ.of_agreement_on_subalgebra hC hCB hν hVal, hVal⟩

omit [V ⊧ₘ* 𝗭𝗙] in
/-- An existing sigma-finite source cover remains a sigma-finite cover
after extending the domain while preserving its source values. -/
theorem IsSigmaFiniteOn.mono_of_agreement {μ ν B C X : V}
    (hSigma : IsSigmaFiniteOn μ B X) (hBC : B ⊆ C)
    (hVal : ∀ A ∈ B, ν ‘ A = μ ‘ A) : IsSigmaFiniteOn ν C X := by
  obtain ⟨f, hf, hUnion, hFinite⟩ := hSigma
  refine ⟨f, mem_function_of_mem_function_of_subset hf hBC, hUnion, ?_⟩
  intro n hn
  rw [hVal _ (range_subset_of_mem_function hf _ (value_mem_range hf hn))]
  exact hFinite n hn

end LO.FirstOrder.SetTheory
