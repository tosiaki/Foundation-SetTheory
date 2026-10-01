module

public import Foundation.FirstOrder.SetTheory.UlamIdealObstruction
public import Foundation.FirstOrder.SetTheory.MeasureAtoms
public import Foundation.FirstOrder.SetTheory.NullIdealCardinalAdditivity

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem no_singleton_null_successor_additive_probability {κ μ : V}
    (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ) (hAC : HasChoice V)
    (hp : IsProbabilityMeasureOn μ (℘ (hartogs κ)) (hartogs κ))
    (hn : IsNontrivialMeasureOn μ (℘ (hartogs κ)) (hartogs κ))
    (hc : IsCardinalAdditiveMeasureOn μ (℘ (hartogs κ)) (hartogs κ) (hartogs κ)) : False := by
  have hpos : μ ‘ (hartogs κ) ≠ realZero := by rw [hp.2]; exact realOne_ne_realZero
  apply no_countableChain_complete_ideal_on_successor hκ hω hAC
    (hc.nullIdeal_cardinalComplete (hartogs_isCardinal κ) hpos)
  · intro x hx
    exact mem_measureNullIdeal.mpr ⟨fun y hy ↦ (mem_singleton_iff.mp hy).symm ▸ hx, (hn.2 x hx).2⟩
  · exact hp.1.nullIdeal_countableDisjointPositive hAC

theorem not_realValuedMeasurable_successor {κ : V}
    (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ) (hAC : HasChoice V) :
    ¬ IsRealValuedMeasurableCardinal (hartogs κ) := by
  intro h
  obtain ⟨μ, hp, hn, hc⟩ := h.2.2
  exact no_singleton_null_successor_additive_probability hκ hω hAC hp hn hc

end LO.FirstOrder.SetTheory
