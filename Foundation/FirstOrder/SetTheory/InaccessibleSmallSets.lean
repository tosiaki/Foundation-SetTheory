module

public import Foundation.FirstOrder.SetTheory.StrongLimit
public import Foundation.FirstOrder.SetTheory.CardinalChoice

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A set injecting strictly below a cardinal has a genuine cardinal
representative. No ambient choice principle is required. -/
theorem IsCardinal.card_spec_of_cardLT {κ X : V} (hκ : IsCardinal κ)
    (hX : X <# κ) : IsCardinal (card X) ∧ card X ≋ X ∧ card X ∈ κ := by
  have hs := card_spec (exists_isCardinal_cardEQ_of_cardLE hX.1
    ⟨κ, hκ, CardEQ.refl κ⟩)
  exact ⟨hs.1, hs.2, (cardLT_iff_mem_of_isCardinal hs.1 hκ).mp
    ⟨hs.2.le.trans hX.1, fun h ↦ hX.2 (h.trans hs.2.le)⟩⟩

omit [V ⊧ₘ* 𝗭𝗙] in
theorem IsInaccessible.isLimitOrdinal {κ : V} (hκ : IsInaccessible κ) :
    IsLimitOrdinal κ :=
  isLimitOrdinal_of_isCardinal_of_ω_subset hκ.1.1 hκ.1.2.1

omit [V ⊧ₘ* 𝗭𝗙] in
theorem IsInaccessible.omega_mem {κ : V} (hκ : IsInaccessible κ) : (ω : V) ∈ κ := by
  letI := hκ.1.1.1
  rcases IsOrdinal.subset_iff.mp hκ.1.2.1 with he | hm
  · exact False.elim (hκ.2.2 he.symm)
  · exact hm

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Initiality gives strict comparison for every ordinal below the cardinal. -/
theorem IsInaccessible.ordinal_cardLT {κ α : V} (hκ : IsInaccessible κ)
    (hα : α ∈ κ) : α <# κ := by
  have hle := cardLE_of_subset (hκ.1.1.1.transitive _ hα)
  exact ⟨hle, fun h ↦ hκ.1.1.2 α hα ⟨hle, h⟩⟩

/-- Strong-limit closure applies to arbitrary small sets: their injections
into the bound already supply well-orderability. -/
theorem IsStrongLimitCardinal.power_cardLT_of_cardLT {κ X : V}
    (hκ : IsStrongLimitCardinal κ) (hX : X <# κ) : ℘ X <# κ := by
  have hs := hκ.1.card_spec_of_cardLT hX
  have hp := hκ.2.2 (card X) hs.2.2 hs.1
  have hi : ℘ X ≤# (2 : V) ^ card X :=
    hs.2.1.ge.power.trans (two_pow_cardEQ_power (card X)).ge
  exact ⟨hi.trans hp.1, fun h ↦ hp.2 (h.trans hi)⟩

/-- Choice-free exponentiation closure, including non-cardinal small sets. -/
theorem IsStrongLimitCardinal.function_cardLT_of_cardLT {κ X Y : V}
    (hκ : IsStrongLimitCardinal κ) (hX : X <# κ) (hY : Y <# κ) : X ^ Y <# κ := by
  have hx := hκ.1.card_spec_of_cardLT hX
  have hy := hκ.1.card_spec_of_cardLT hY
  have hp := hκ.power_cardLT hx.1 hx.2.2 hy.1 hy.2.2
  have hi : X ^ Y ≤# (card X) ^ card Y :=
    (hx.2.1.ge.function_base Y).trans (hy.2.1.symm.function_domain (card X)).le
  exact ⟨hi.trans hp.1, fun h ↦ hp.2 (h.trans hi)⟩

omit [V ⊧ₘ* 𝗭𝗙] in
private lemma exists_common_small_cardinal {κ α β : V}
    (hα : IsCardinal α) (hακ : α ∈ κ) (hβ : IsCardinal β) (hβκ : β ∈ κ) :
    ∃ μ ∈ κ, IsCardinal μ ∧ α ⊆ μ ∧ β ⊆ μ := by
  letI := hα.1
  letI := hβ.1
  rcases IsOrdinal.subset_or_supset α β with hab | hba
  · exact ⟨β, hβκ, hβ, hab, subset_refl _⟩
  · exact ⟨α, hακ, hα, subset_refl _, hba⟩

/-- Products of two small sets stay small. A single infinite cardinal
bound is used, rather than a choice of well-orderings for a family. -/
theorem IsInaccessible.prod_cardLT {κ X Y : V} (hκ : IsInaccessible κ)
    (hX : X <# κ) (hY : Y <# κ) : X ×ˢ Y <# κ := by
  have hx := hκ.1.1.card_spec_of_cardLT hX
  have hy := hκ.1.1.card_spec_of_cardLT hY
  obtain ⟨ν, hνκ, hν, hxν, hyν⟩ :=
    exists_common_small_cardinal hx.1 hx.2.2 hy.1 hy.2.2
  obtain ⟨μ, hμκ, hμ, hνμ, hωμ⟩ :=
    exists_common_small_cardinal hν hνκ isCardinal_ω hκ.omega_mem
  have hi : X ×ˢ Y ≤# μ :=
    ((hx.2.1.ge.trans (cardLE_of_subset (subset_trans hxν hνμ))).prod
      (hy.2.1.ge.trans (cardLE_of_subset (subset_trans hyν hνμ)))).trans
      (prod_cardEQ_self_of_isCardinal_of_ω_subset hμ hωμ).le
  have hs := hκ.ordinal_cardLT hμκ
  exact ⟨hi.trans hs.1, fun h ↦ hs.2 (h.trans hi)⟩

end LO.FirstOrder.SetTheory
