module

public import Foundation.FirstOrder.SetTheory.RealSeries
public import Foundation.FirstOrder.SetTheory.BooleanAlgebra
public import Foundation.FirstOrder.SetTheory.Cardinal

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Closure under actual countable unions, not just internal Boolean suprema. -/
def IsSigmaAlgebraOfSubsetsOn (B X : V) : Prop :=
  IsAlgebraOfSubsetsOn B X ∧
  ∀ H, H ⊆ B → H ≤# (ω : V) → ⋃ˢ H ∈ B

instance IsSigmaAlgebraOfSubsetsOn.definable :
    ℒₛₑₜ-relation[V] IsSigmaAlgebraOfSubsetsOn := by
  unfold IsSigmaAlgebraOfSubsetsOn
  definability

theorem powerSet_isSigmaAlgebra (X : V) : IsSigmaAlgebraOfSubsetsOn (℘ X) X := by
  refine ⟨powerSet_isAlgebraOfSubsets X, ?_⟩
  intro H hH _
  apply mem_power_iff.mpr
  intro x hx
  obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
  exact mem_power_iff.mp (hH A hA) x hxA

/-- A finite, nonnegative, real-valued countably additive measure. -/
def IsMeasureOn (μ B X : V) : Prop :=
  IsSigmaAlgebraOfSubsetsOn B X ∧ μ ∈ (reals : V) ^ B ∧
  μ ‘ (∅ : V) = realZero ∧
  (∀ A ∈ B, ∀ C ∈ B, A ⊆ C → realLE (μ ‘ A) (μ ‘ C)) ∧
  ∀ f, f ∈ B ^ (ω : V) →
    (∀ i ∈ (ω : V), ∀ j ∈ (ω : V), i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅) →
    ∃ a, a ∈ (reals : V) ^ (ω : V) ∧
      (∀ n ∈ (ω : V), a ‘ n = μ ‘ (f ‘ n)) ∧
      HasNonnegativeRealSum a (μ ‘ (⋃ˢ (range f)))

instance IsMeasureOn.definable : ℒₛₑₜ-relation₃[V] IsMeasureOn := by
  unfold IsMeasureOn realZero
  definability

def IsProbabilityMeasureOn (μ B X : V) : Prop :=
  IsMeasureOn μ B X ∧ μ ‘ X = realOne

/-- Singleton-null, in the terminology requested here; distinct from nonzero. -/
def IsNontrivialMeasureOn (μ B X : V) : Prop :=
  IsMeasureOn μ B X ∧ ∀ x ∈ X, ({x} : V) ∈ B ∧ μ ‘ ({x} : V) = realZero

def IsTwoValuedMeasureOn (μ B X : V) : Prop :=
  IsMeasureOn μ B X ∧ ∀ A ∈ B, μ ‘ A = realZero ∨ μ ‘ A = realOne

def IsMeasureAtom (μ B A : V) : Prop :=
  A ∈ B ∧ μ ‘ A ≠ realZero ∧
  ∀ C ∈ B, C ⊆ A → μ ‘ C = realZero ∨ μ ‘ C = μ ‘ A

instance IsProbabilityMeasureOn.definable : ℒₛₑₜ-relation₃[V] IsProbabilityMeasureOn := by
  unfold IsProbabilityMeasureOn realOne
  definability
instance IsNontrivialMeasureOn.definable : ℒₛₑₜ-relation₃[V] IsNontrivialMeasureOn := by
  unfold IsNontrivialMeasureOn realZero
  definability
instance IsTwoValuedMeasureOn.definable : ℒₛₑₜ-relation₃[V] IsTwoValuedMeasureOn := by
  unfold IsTwoValuedMeasureOn realZero realOne
  definability
instance IsMeasureAtom.definable : ℒₛₑₜ-relation₃[V] IsMeasureAtom := by
  unfold IsMeasureAtom realZero
  definability

theorem IsMeasureOn.nonneg {μ B X A : V} (h : IsMeasureOn μ B X) (hA : A ∈ B) :
    realLE realZero (μ ‘ A) := by
  have hh := h.2.2.2.1 ∅ h.1.1.empty_mem A hA (empty_subset A)
  simpa only [h.2.2.1] using hh

theorem IsMeasureOn.le_total {μ B X A : V} (h : IsMeasureOn μ B X) (hA : A ∈ B) :
    realLE (μ ‘ A) (μ ‘ X) :=
  h.2.2.2.1 A hA X h.1.1.space_mem (h.1.1.subset_space A hA)

theorem IsMeasureOn.eq_zero_of_total_eq_zero {μ B X A : V}
    (h : IsMeasureOn μ B X) (hX : μ ‘ X = realZero) (hA : A ∈ B) :
    μ ‘ A = realZero := by
  apply realLE_antisymm _ (h.nonneg hA)
  simpa only [hX] using h.le_total hA

/-- The zero measure must be excluded when passing from two values to ultrafilters. -/
theorem IsTwoValuedMeasureOn.isProbability_of_nonzero {μ B X : V}
    (h : IsTwoValuedMeasureOn μ B X) (hne : ∃ A ∈ B, μ ‘ A ≠ realZero) :
    IsProbabilityMeasureOn μ B X := by
  refine ⟨h.1, ?_⟩
  rcases h.2 X h.1.1.1.space_mem with hz | ho
  · obtain ⟨A, hA, hn⟩ := hne
    exact (hn (h.1.eq_zero_of_total_eq_zero hz hA)).elim
  · exact ho

theorem IsMeasureOn.positive_iff_ne_zero {μ B X A : V}
    (h : IsMeasureOn μ B X) (hA : A ∈ B) :
    realLT realZero (μ ‘ A) ↔ μ ‘ A ≠ realZero := by
  constructor
  · intro hp he
    have hh := (ssubset_def.mp hp.2.2).2
    exact hh he.symm
  · intro hn
    exact realLT_of_realLE_of_ne (h.nonneg hA) hn.symm

/-- Failure of atomicity gives a measurable part with strictly intermediate mass. -/
theorem IsMeasureOn.exists_intermediate_of_not_atom {μ B X A : V}
    (h : IsMeasureOn μ B X) (hA : A ∈ B) (hpos : μ ‘ A ≠ realZero)
    (hna : ¬ IsMeasureAtom μ B A) :
    ∃ C ∈ B, C ⊆ A ∧ realLT realZero (μ ‘ C) ∧ realLT (μ ‘ C) (μ ‘ A) := by
  have hn : ¬ ∀ C ∈ B, C ⊆ A → μ ‘ C = realZero ∨ μ ‘ C = μ ‘ A :=
    fun hh ↦ hna ⟨hA, hpos, hh⟩
  push_neg at hn
  obtain ⟨C, hC, hCA, hC0, hCeq⟩ := hn
  exact ⟨C, hC, hCA, (h.positive_iff_ne_zero hC).mpr hC0,
    realLT_of_realLE_of_ne (h.2.2.2.1 C hC A hA hCA) hCeq⟩

end LO.FirstOrder.SetTheory
