module

public import Foundation.FirstOrder.SetTheory.MeasurableRegular
public import Foundation.FirstOrder.SetTheory.MeasurableBinaryBound

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- In ZFC every measurable cardinal is strongly inaccessible. -/
theorem IsMeasurableCardinal.isInaccessible {κ : V} (h : IsMeasurableCardinal κ)
    (hAC : HasChoice V) : IsInaccessible κ :=
  ⟨h.isStrongLimitCardinal hAC, h.isRegular hAC,
    fun he ↦ mem_irrefl (ω : V) (he ▸ h.2.1)⟩

end LO.FirstOrder.SetTheory
