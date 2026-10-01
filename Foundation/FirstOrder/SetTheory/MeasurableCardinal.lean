module

public import Foundation.FirstOrder.SetTheory.UltrafilterSmallWitness
public import Foundation.FirstOrder.SetTheory.NonprincipalMeasure

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The standard definition excludes omega: completeness means closure under
families of size strictly below kappa. -/
def IsMeasurableCardinal (κ : V) : Prop :=
  IsCardinal κ ∧ (ω : V) ∈ κ ∧ ∃ U,
    IsUltrafilterOn U κ ∧ ¬ IsPrincipalFilterOn U κ ∧ IsCardinalCompleteFilterOn U κ κ

def IsLeastSigmaUltrafilterCardinal (κ : V) : Prop :=
  IsCardinal κ ∧ HasNonprincipalSigmaUltrafilter κ ∧
    ∀ ν ∈ κ, IsCardinal ν → ¬ HasNonprincipalSigmaUltrafilter ν

def HasNonzeroNontrivialTwoValuedMeasure (X : V) : Prop :=
  ∃ μ, IsTwoValuedMeasureOn μ (℘ X) X ∧ IsNontrivialMeasureOn μ (℘ X) X ∧
    ∃ C ∈ ℘ X, μ ‘ C ≠ realZero

def IsLeastTwoValuedMeasureCardinal (κ : V) : Prop :=
  IsCardinal κ ∧ HasNonzeroNontrivialTwoValuedMeasure κ ∧
    ∀ ν ∈ κ, IsCardinal ν → ¬ HasNonzeroNontrivialTwoValuedMeasure ν

instance IsMeasurableCardinal.definable : ℒₛₑₜ-predicate[V] IsMeasurableCardinal := by
  unfold IsMeasurableCardinal
  definability
instance IsLeastSigmaUltrafilterCardinal.definable : ℒₛₑₜ-predicate[V] IsLeastSigmaUltrafilterCardinal := by
  unfold IsLeastSigmaUltrafilterCardinal
  definability
instance HasNonzeroNontrivialTwoValuedMeasure.definable : ℒₛₑₜ-predicate[V] HasNonzeroNontrivialTwoValuedMeasure := by
  unfold HasNonzeroNontrivialTwoValuedMeasure realZero
  definability
instance IsLeastTwoValuedMeasureCardinal.definable : ℒₛₑₜ-predicate[V] IsLeastTwoValuedMeasureCardinal := by
  unfold IsLeastTwoValuedMeasureCardinal
  definability

/-- Minimality upgrades sigma-completeness to kappa-completeness for every
sigma-complete ultrafilter on kappa, not merely for a chosen witness. -/
theorem IsLeastSigmaUltrafilterCardinal.cardinalComplete {κ U : V}
    (h : IsLeastSigmaUltrafilterCardinal κ) (hU : IsUltrafilterOn U κ)
    (hσ : IsSigmaCompleteFilterOn U κ) : IsCardinalCompleteFilterOn U κ κ := by
  refine ⟨hU.1, ?_⟩
  intro H hH hsmall
  by_contra hbad
  obtain ⟨ν, hνκ, hν, W, hW, hWσ, hWnp⟩ :=
    hU.smaller_sigmaComplete_of_failure h.1 hσ hH hsmall hbad
  exact h.2.2 ν hνκ hν ⟨W, hW, hWσ, hWnp⟩

theorem IsLeastSigmaUltrafilterCardinal.isMeasurable {κ : V}
    (h : IsLeastSigmaUltrafilterCardinal κ) : IsMeasurableCardinal κ := by
  obtain ⟨U, hU, hσ, hnp⟩ := h.2.1
  exact ⟨h.1, h.2.1.uncountable h.1, U, hU, hnp, h.cardinalComplete hU hσ⟩

theorem nonzeroNontrivialTwoValuedMeasure_iff_probability {X : V} :
    HasNonzeroNontrivialTwoValuedMeasure X ↔ HasNontrivialTwoValuedProbabilityMeasure X := by
  constructor
  · rintro ⟨μ, ht, hn, hne⟩
    exact ⟨μ, ht.isProbability_of_nonzero hne, ht, hn⟩
  · rintro ⟨μ, hp, ht, hn⟩
    exact ⟨μ, ht, hn, X, mem_power_iff.mpr (subset_refl X),
      fun hz ↦ realOne_ne_realZero (hp.2.symm.trans hz)⟩

theorem nonzeroNontrivialTwoValuedMeasure_iff_sigmaUltrafilter {X : V} :
    HasNonzeroNontrivialTwoValuedMeasure X ↔ HasNonprincipalSigmaUltrafilter X :=
  nonzeroNontrivialTwoValuedMeasure_iff_probability.trans
    nonprincipalSigmaUltrafilter_iff_nontrivialTwoValuedProbabilityMeasure.symm

theorem leastTwoValuedMeasureCardinal_iff_leastSigmaUltrafilterCardinal {κ : V} :
    IsLeastTwoValuedMeasureCardinal κ ↔ IsLeastSigmaUltrafilterCardinal κ := by
  unfold IsLeastTwoValuedMeasureCardinal IsLeastSigmaUltrafilterCardinal
  simp only [nonzeroNontrivialTwoValuedMeasure_iff_sigmaUltrafilter]

/-- Conditional existence statement: if such a least cardinal exists, it is measurable. -/
theorem IsLeastTwoValuedMeasureCardinal.isMeasurable {κ : V}
    (h : IsLeastTwoValuedMeasureCardinal κ) : IsMeasurableCardinal κ :=
  (leastTwoValuedMeasureCardinal_iff_leastSigmaUltrafilterCardinal.mp h).isMeasurable

theorem IsMeasurableCardinal.hasNonprincipalSigmaUltrafilter {κ : V}
    (h : IsMeasurableCardinal κ) : HasNonprincipalSigmaUltrafilter κ := by
  obtain ⟨U, hU, hnp, hc⟩ := h.2.2
  refine ⟨U, hU, ⟨hU.1, ?_⟩, hnp⟩
  intro H hH hsmall
  have hωκ := (cardLT_iff_mem_of_isCardinal isCardinal_ω h.1).mpr h.2.1
  exact hc.2 H hH ⟨hsmall.trans hωκ.1, fun hh ↦ hωκ.2 (hh.trans hsmall)⟩

end LO.FirstOrder.SetTheory
