module

public import Foundation.FirstOrder.SetTheory.OuterMeasureSigmaAlgebra
public import Foundation.FirstOrder.SetTheory.OuterMeasureExtendedDisjointSeries

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Extended nonnegative, countably additive measures. Existing finite
real-valued measures retain the name `IsMeasureOn`. -/
def IsExtendedMeasureOn (μ B X : V) : Prop :=
  IsSigmaAlgebraOfSubsetsOn B X ∧ μ ∈ (extendedNonnegativeReals : V) ^ B ∧
  μ ‘ (∅ : V) = realZero ∧
  (∀ A ∈ B, ∀ C ∈ B, A ⊆ C → extendedNonnegativeRealLE (μ ‘ A) (μ ‘ C)) ∧
  ∀ f, f ∈ B ^ (ω : V) →
    (∀ i ∈ (ω : V), ∀ j ∈ (ω : V), i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅) →
    ∃ a, a ∈ (extendedNonnegativeReals : V) ^ (ω : V) ∧
      (∀ n ∈ (ω : V), a ‘ n = μ ‘ (f ‘ n)) ∧
      HasExtendedNonnegativeSum a (μ ‘ (⋃ˢ (range f)))

instance IsExtendedMeasureOn.definable : ℒₛₑₜ-relation₃[V] IsExtendedMeasureOn := by
  unfold IsExtendedMeasureOn realZero
  definability

/-- Finite additivity is meaningful on smaller set systems as well. -/
def IsExtendedFinitelyAdditiveOn (μ B : V) : Prop :=
  μ ‘ (∅ : V) = realZero ∧ ∀ A ∈ B, ∀ C ∈ B, A ∩ C = ∅ →
    μ ‘ (A ∪ C) = extendedNonnegativeRealAdd (μ ‘ A) (μ ‘ C)

instance IsExtendedFinitelyAdditiveOn.definable :
    ℒₛₑₜ-relation[V] IsExtendedFinitelyAdditiveOn := by
  unfold IsExtendedFinitelyAdditiveOn realZero
  definability

/-- A supplied countable cover by finite-mass members. This definition
does not require the ambient set system already to be a sigma algebra. -/
def IsSigmaFiniteOn (μ B X : V) : Prop :=
  ∃ f, f ∈ B ^ (ω : V) ∧ X = ⋃ˢ (range f) ∧
    ∀ n ∈ (ω : V), μ ‘ (f ‘ n) ∈ (reals : V)

instance IsSigmaFiniteOn.definable : ℒₛₑₜ-relation₃[V] IsSigmaFiniteOn := by
  unfold IsSigmaFiniteOn
  definability

/-- Carathéodory's induced extended measure, with finite additivity
recorded explicitly for the forthcoming extension construction. -/
theorem IsOuterMeasureOn.exists_inducedExtendedMeasure {μ X : V}
    (hμ : IsOuterMeasureOn μ X) :
    ∃ ν, IsExtendedMeasureOn ν (outerMeasureMeasurableSets μ X) X ∧
      IsExtendedFinitelyAdditiveOn ν (outerMeasureMeasurableSets μ X) ∧
      ∀ A ∈ outerMeasureMeasurableSets μ X, ν ‘ A = μ ‘ A := by
  let B := outerMeasureMeasurableSets μ X
  have hB := hμ.measurableSets_isSigmaAlgebra
  obtain ⟨ν, hν, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    B extendedNonnegativeReals (fun A ↦ μ ‘ A) (by definability)
    (fun A hA ↦ hμ.value_mem (hB.1.subset_space A hA))
  have hVal : ∀ A ∈ B, ν ‘ A = μ ‘ A :=
    fun A hA ↦ value_eq_of_kpair_mem hν ((hGraph A hA _).mpr rfl)
  have hz : ν ‘ (∅ : V) = realZero := (hVal ∅ hB.1.empty_mem).trans hμ.2.1
  refine ⟨ν, ⟨hB, hν, hz, ?_, ?_⟩, ⟨hz, ?_⟩, hVal⟩
  · intro A hA C hC hAC
    rw [hVal A hA, hVal C hC]
    exact hμ.2.2.1 A (hB.1.subset_space A hA) C (hB.1.subset_space C hC) hAC
  · intro f hf hDisjoint
    have hBP : B ⊆ ℘ X := fun A hA ↦ mem_power_iff.mpr (hB.1.subset_space A hA)
    have hfP := mem_function_of_mem_function_of_subset hf hBP
    obtain ⟨a, ha, hA, hSum⟩ := hμ.sum_disjoint_measurable hfP
      (fun n hn ↦ mem_outerMeasureMeasurableSets.mp
        (range_subset_of_mem_function hf _ (value_mem_range hf hn))) hDisjoint
    have hUnion : ⋃ˢ (range f) ∈ B := hB.2 (range f)
      (range_subset_of_mem_function hf)
      (range_cardLE_omega_of_mem_function_of_cardLE_omega (CardLE.refl _) hf)
    refine ⟨a, ha, ?_, ?_⟩
    · intro n hn
      rw [hVal _ (range_subset_of_mem_function hf _ (value_mem_range hf hn))]
      exact hA n hn
    · rwa [hVal _ hUnion]
  · intro A hA C hC hDisjoint
    rw [hVal _ (hB.1.union_mem A hA C hC), hVal A hA, hVal C hC]
    exact (mem_outerMeasureMeasurableSets.mp hA).add_disjoint
      (hB.1.subset_space C hC) hDisjoint

end LO.FirstOrder.SetTheory
