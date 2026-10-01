module

public import Foundation.FirstOrder.SetTheory.DominatingScale
public import Foundation.FirstOrder.SetTheory.NullIdealCardinalAdditivity

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The combinatorial half of the scale obstruction: every pointwise-bounded
subfamily is null for a singleton-null kappa-additive probability measure. -/
theorem IsNatDominatingScale.bounded_indices_measure_zero {F κ μ g : V}
    (h : IsNatDominatingScale F κ) (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ)
    (hp : IsProbabilityMeasureOn μ (℘ κ) κ) (hn : IsNontrivialMeasureOn μ (℘ κ) κ)
    (hc : IsCardinalAdditiveMeasureOn μ (℘ κ) κ κ)
    (hg : g ∈ (ω : V) ^ (ω : V)) (hAC : HasChoice V) :
    μ ‘ (scaleBoundedIndices F κ g) = realZero := by
  have hpos : μ ‘ κ ≠ realZero := by rw [hp.2]; exact realOne_ne_realZero
  apply (mem_measureNullIdeal.mp (h.bounded_indices_null hκ hω hg
    (hc.nullIdeal_cardinalComplete hκ hpos) ?_ hAC)).2
  intro x hx
  exact mem_measureNullIdeal.mpr ⟨fun y hy ↦ (mem_singleton_iff.mp hy).symm ▸ hx, (hn.2 x hx).2⟩

end LO.FirstOrder.SetTheory
