module

public import Foundation.FirstOrder.SetTheory.NormalMeasureRegulars
public import Foundation.FirstOrder.SetTheory.NormalUltrafilterNormalization
public import Foundation.FirstOrder.SetTheory.MeasurableInaccessible

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsMeasurableCardinal.regularCardinals_stationary {κ : V}
    (h : IsMeasurableCardinal κ) (hAC : HasChoice V) :
    IsStationaryInOrdinal (regularCardinalsBelow κ) κ := by
  obtain ⟨U, hU, hnp, hc, hn⟩ := h.exists_normal_ultrafilter hAC
  have hωsub := h.1.1.transitive _ h.2.1
  exact hn.member_stationary
    (hU.containsFinalSegments_of_cardinalComplete hc hnp h.1 hωsub hAC)
    h.1 (h.isRegular hAC) h.2.1 (hn.regularCardinals_mem hU hc hnp h.1 hωsub hAC)

/-- In ZFC every measurable cardinal is Mahlo. -/
theorem IsMeasurableCardinal.isMahlo {κ : V} (h : IsMeasurableCardinal κ)
    (hAC : HasChoice V) : IsMahlo κ :=
  ⟨h.isStrongLimitCardinal hAC, h.1, h.isRegular hAC, h.2.1,
    h.regularCardinals_stationary hAC⟩

end LO.FirstOrder.SetTheory
