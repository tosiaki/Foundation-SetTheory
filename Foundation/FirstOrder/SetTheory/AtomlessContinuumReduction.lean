module

public import Foundation.FirstOrder.SetTheory.IdealContinuumCodes
public import Foundation.FirstOrder.SetTheory.NullFiberObstruction
public import Foundation.FirstOrder.SetTheory.MeasureAtomMeasurable
public import Foundation.FirstOrder.SetTheory.IdealAtomMeasurable
public import Foundation.FirstOrder.SetTheory.MeasurePushforward

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsAtomlessMeasureOn.exists_continuum_null_fiber_map {μ X : V}
    (ha : IsAtomlessMeasureOn μ (℘ X) X) (hp : μ ‘ X ≠ realZero)
    (hAC : HasChoice V) :
    ∃ f ∈ ((2 : V) ^ (ω : V)) ^ X,
      ∀ y ∈ (2 : V) ^ (ω : V), μ ‘ (filterPreimage f X {y}) = realZero := by
  obtain ⟨f, hf, hnull⟩ := (ha.nullIdeal_atomless hp).exists_continuum_null_fiber_map
    (ha.1.nullIdeal_countableDisjointPositive hAC) hAC
  exact ⟨f, hf, fun y hy ↦ (mem_measureNullIdeal.mp (hnull y hy)).2⟩

/-- The pushforward lives on the full continuum, hence in particular on a subset of it. -/
theorem IsAtomlessMeasureOn.continuum_has_nontrivial_probability_measure {μ X : V}
    (ha : IsAtomlessMeasureOn μ (℘ X) X) (hp : μ ‘ X ≠ realZero)
    (hAC : HasChoice V) : HasNontrivialProbabilityMeasure ((2 : V) ^ (ω : V)) := by
  obtain ⟨f, hf, hnull⟩ := ha.exists_continuum_null_fiber_map hp hAC
  exact ha.1.nontrivial_probability_pushforward (subset_refl X) hp hf hnull

theorem IsCardinalCompleteIdealOn.measurable_or_cardLE_continuum {I κ : V}
    (h : IsCardinalCompleteIdealOn I κ κ) (hκ : IsCardinal κ) (hω : (ω : V) ∈ κ)
    (hs : ∀ x ∈ κ, ({x} : V) ∈ I) (hcc : HasCountableDisjointPositiveSets I κ)
    (hAC : HasChoice V) : IsMeasurableCardinal κ ∨ κ ≤# (2 : V) ^ (ω : V) := by
  rcases h.measurable_or_atomless hκ hω hs with hm | ha
  · exact Or.inl hm
  · obtain ⟨f, hf, hnull⟩ := ha.exists_continuum_null_fiber_map hcc hAC
    exact Or.inr (h.cardLE_null_fiber_target hAC hκ h.1.space_not_mem hf hnull)

theorem IsRealValuedMeasurableCardinal.measurable_or_cardLE_continuum {κ : V}
    (h : IsRealValuedMeasurableCardinal κ) (hAC : HasChoice V) :
    IsMeasurableCardinal κ ∨ κ ≤# (2 : V) ^ (ω : V) := by
  rcases h.measurable_or_atomless with hm | ⟨μ, hp, _, hc, ha⟩
  · exact Or.inl hm
  · have hpos : μ ‘ κ ≠ realZero := by rw [hp.2]; exact realOne_ne_realZero
    obtain ⟨f, hf, hnull⟩ := ha.exists_continuum_null_fiber_map hpos hAC
    exact Or.inr (hc.cardLE_null_fiber_target hAC h.1 (subset_refl κ) hpos hf hnull)

end LO.FirstOrder.SetTheory
