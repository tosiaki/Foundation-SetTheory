module

public import Foundation.FirstOrder.SetTheory.RealPlaneCountableCoverMarkov
public import Foundation.FirstOrder.SetTheory.OuterMeasureCoverApproximation
public import Foundation.FirstOrder.SetTheory.OuterMeasurePositiveBounds

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A plane set with zero canonical box-cover outer measure has null
positive section-level sets. The scalar outer measure has the calibrated
interval masses; the plane value is genuinely the cover infimum, not merely
a calibrated outer measure. No plane or section measurability, countable
choice, or finite section-length assumption is used. -/
theorem IsOuterMeasureOn.realPlane_section_levels_null_of_cover_value_zero
    {μ ν v A : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hIntervals : ∀ I ∈ (realHalfOpenIntervals : V),
      IsOuterMeasureMeasurable μ reals I)
    (hMass : ∀ l ∈ (reals : V), ∀ u ∈ (reals : V),
      μ ‘ (realHalfOpenInterval l u) = realHalfOpenSideLength l u)
    (hv : v ∈ (reals : V) ^ realHalfOpenBoxes (2 : V))
    (hVolume : ∀ a ∈ realCoordinateSpace (2 : V),
      ∀ b ∈ realCoordinateSpace (2 : V),
      v ‘ (realHalfOpenBox (2 : V) a b) = realBoxVolume (2 : V) a b)
    (hVal : ∀ C, C ⊆ realCoordinateSpace (2 : V) →
      ν ‘ C = coverOuterMeasureValue v (realHalfOpenBoxes (2 : V)) C)
    (hA : A ⊆ realCoordinateSpace (2 : V)) (hNull : ν ‘ A = realZero) :
    ∀ r, realLT realZero r →
      μ ‘ (realPlaneSectionLevelCoordinates μ A r) = realZero := by
  have hCandidate : coverOuterMeasureValue v (realHalfOpenBoxes (2 : V)) A = realZero :=
    (hVal A hA).symm.trans hNull
  intro r hr
  obtain ⟨p, _, hq, hqr⟩ := exists_rational_between_reals hr
  apply hμ.value_zero_of_le_all_positive
    (show realPlaneSectionLevelCoordinates μ A r ⊆ (reals : V) from sep_subset)
  intro ε hε
  have hBudget : realLT realZero (realMul ε (realOfRational p)) := realMul_pos hε hq
  obtain ⟨s, hCost, hs⟩ := exists_countableCoverCost_lt
    (μ := v) (B := realHalfOpenBoxes (2 : V)) (A := A)
    (by rw [hCandidate]; exact hBudget)
  have hsE : s ∈ (extendedNonnegativeReals : V) := by
    obtain ⟨f, _, _, c, _, _, hSum⟩ := hCost
    exact hSum.mem_extendedNonnegativeReals
  have hs0 : realLE realZero s := (zero_extendedNonnegativeRealLE hsE).to_realLE hs.1
  have hBound := hμ.realPlane_countableCoverCost_section_level_bound
    hIntervals hMass hv hVolume hCost hBudget.2.1
    ((realLE_of_realLT hs).to_extendedNonnegativeRealLE hs0) hq hqr
  simpa only [realMul_assoc hε.2.1 hq.2.1 (realInv_pos hq).2.1,
    realMul_inv_right hq.2.1 (real_ne_zero_of_pos hq),
    realMul_one_right hε.2.1] using hBound

/-- Zero canonical plane outer measure implies almost-everywhere-zero
vertical section outer length, including possibly nonmeasurable sections.
The exceptional coordinate set is outer-null; no new choice is needed. -/
theorem IsOuterMeasureOn.realPlane_positiveSections_null_of_cover_value_zero
    {μ ν v A : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hIntervals : ∀ I ∈ (realHalfOpenIntervals : V),
      IsOuterMeasureMeasurable μ reals I)
    (hMass : ∀ l ∈ (reals : V), ∀ u ∈ (reals : V),
      μ ‘ (realHalfOpenInterval l u) = realHalfOpenSideLength l u)
    (hv : v ∈ (reals : V) ^ realHalfOpenBoxes (2 : V))
    (hVolume : ∀ a ∈ realCoordinateSpace (2 : V),
      ∀ b ∈ realCoordinateSpace (2 : V),
      v ‘ (realHalfOpenBox (2 : V) a b) = realBoxVolume (2 : V) a b)
    (hVal : ∀ C, C ⊆ realCoordinateSpace (2 : V) →
      ν ‘ C = coverOuterMeasureValue v (realHalfOpenBoxes (2 : V)) C)
    (hA : A ⊆ realCoordinateSpace (2 : V)) (hNull : ν ‘ A = realZero) :
    μ ‘ (realPlanePositiveSectionCoordinates μ A) = realZero :=
  (realPlane_positiveSections_null_iff_levels_null hμ hμ).mpr
    (hμ.realPlane_section_levels_null_of_cover_value_zero
      hIntervals hMass hv hVolume hVal hA hNull)

end LO.FirstOrder.SetTheory
