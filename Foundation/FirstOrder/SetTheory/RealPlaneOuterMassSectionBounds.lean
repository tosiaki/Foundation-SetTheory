module

public import Foundation.FirstOrder.SetTheory.RealPlaneOuterNullSections

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A finite strict area budget for the actual box-cover outer measure
gives a quantitative section-level bound. The set and its sections need
not be measurable. The cover is selected once from the defining infimum;
no internal choice principle is required. -/
theorem IsOuterMeasureOn.realPlane_section_level_bound_of_outerMass_lt
    {μ ν v A t q r : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hIntervals : ∀ I ∈ (realHalfOpenIntervals : V),
      IsOuterMeasureMeasurable μ reals I)
    (hMass : ∀ l ∈ (reals : V), ∀ u ∈ (reals : V),
      μ ‘ (realHalfOpenInterval l u) = realHalfOpenSideLength l u)
    (hv : v ∈ (reals : V) ^ realHalfOpenBoxes (2 : V))
    (hVolume : ∀ a ∈ realCoordinateSpace (2 : V), ∀ b ∈ realCoordinateSpace (2 : V),
      v ‘ (realHalfOpenBox (2 : V) a b) = realBoxVolume (2 : V) a b)
    (hVal : ∀ C ⊆ realCoordinateSpace (2 : V),
      ν ‘ C = coverOuterMeasureValue v (realHalfOpenBoxes (2 : V)) C)
    (hA : A ⊆ realCoordinateSpace (2 : V)) (hBudget : realLT (ν ‘ A) t)
    (hq : realLT realZero q) (hqr : realLT q r) :
    extendedNonnegativeRealLE (μ ‘ (realPlaneSectionLevelCoordinates μ A r))
      (realMul t (realInv q)) := by
  obtain ⟨s, hCost, hs⟩ := exists_countableCoverCost_lt
    (μ := v) (B := realHalfOpenBoxes (2 : V)) (A := A)
    (by rw [← hVal A hA]; exact hBudget)
  have hsE : s ∈ (extendedNonnegativeReals : V) := by
    obtain ⟨f, _, _, c, _, _, hSum⟩ := hCost
    exact hSum.mem_extendedNonnegativeReals
  have hs0 : realLE realZero s := (zero_extendedNonnegativeRealLE hsE).to_realLE hs.1
  exact hμ.realPlane_countableCoverCost_section_level_bound
    hIntervals hMass hv hVolume hCost hs.2.1
    (realLE.to_extendedNonnegativeRealLE (realLE_of_realLT hs) hs0) hq hqr

end LO.FirstOrder.SetTheory
