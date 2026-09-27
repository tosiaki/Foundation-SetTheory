module

public import Foundation.FirstOrder.SetTheory.StrongLimit
public import Foundation.FirstOrder.SetTheory.CardinalChoice

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Strong limits bound powers of arbitrary small sets, not only cardinal representatives. -/
theorem IsStrongLimitCardinal.small_power {κ X Y : V} (h : IsStrongLimitCardinal κ)
    (hAC : HasChoice V) (hX : X <# κ) (hY : Y <# κ) : X ^ Y <# κ := by
  have hx := hAC.card_spec X
  have hy := hAC.card_spec Y
  have hxκ : card X ∈ κ := (cardLT_iff_mem_of_isCardinal hx.1 h.1).mp
    ⟨hx.2.le.trans hX.1, fun hh ↦ hX.2 (hh.trans hx.2.le)⟩
  have hyκ : card Y ∈ κ := (cardLT_iff_mem_of_isCardinal hy.1 h.1).mp
    ⟨hy.2.le.trans hY.1, fun hh ↦ hY.2 (hh.trans hy.2.le)⟩
  have hp := h.power_cardLT hx.1 hxκ hy.1 hyκ
  have hb : X ^ Y ≤# (card X) ^ (card Y) :=
    (hx.2.ge.function_base Y).trans (hy.2.symm.function_domain (card X)).le
  exact ⟨hb.trans hp.1, fun hh ↦ hp.2 (hh.trans hb)⟩

theorem IsStrongLimitCardinal.small_power_ordinal {κ C α : V} (h : IsStrongLimitCardinal κ)
    (hAC : HasChoice V) (hC : C <# κ) (hα : α ∈ κ) : C ^ α <# κ :=
  h.small_power hAC hC ⟨cardLE_of_subset (h.1.1.transitive _ hα),
    fun hh ↦ h.1.2 α hα ⟨cardLE_of_subset (h.1.1.transitive _ hα), hh⟩⟩

end LO.FirstOrder.SetTheory
