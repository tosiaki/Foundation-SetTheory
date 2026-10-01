module

public import Foundation.FirstOrder.SetTheory.MeasurableInaccessible
public import Foundation.FirstOrder.SetTheory.UltrafilterCardinalPushforward
public import Foundation.FirstOrder.SetTheory.UltrafilterTreeBranch
public import Foundation.FirstOrder.SetTheory.InaccessibleTreePartitions

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A measurable cardinal has the tree property: transfer its measure
ultrafilter to the carrier and take the roots of ultrafilter-large cones. -/
theorem IsMeasurableCardinal.hasTreeProperty {κ : V} (h : IsMeasurableCardinal κ)
    (hAC : HasChoice V) : HasTreeProperty κ := by
  intro R T hT
  obtain ⟨U, hU, hnp, hc⟩ := h.2.2
  obtain ⟨e, he⟩ := (hT.carrier_cardEQ hAC (h.1.1.transitive _ h.2.1)).symm.exists_bijective
  have hu : ∀ A ∈ U, κ ≤# A := fun A hA ↦
    (hU.member_cardEQ_of_cardinalComplete hc hnp hAC hA).ge
  exact hT.chain_of_complete_uniform_ultrafilter hAC (h.isRegular hAC) h.2.1
    (hU.pushforward he.mem_function)
    (hU.pushforward_cardinalComplete hc he.mem_function hAC)
    (fun B hB ↦ IsUltrafilterOn.pushforward_member_cardLE he.mem_function he.injective hu hB)

/-- In ZFC every measurable cardinal is weakly compact. -/
theorem IsMeasurableCardinal.isWeaklyCompact {κ : V} (h : IsMeasurableCardinal κ)
    (hAC : HasChoice V) : IsWeaklyCompact κ :=
  (h.isInaccessible hAC).isWeaklyCompact_of_treeProperty hAC (h.hasTreeProperty hAC)

end LO.FirstOrder.SetTheory
