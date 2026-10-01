module

public import Foundation.FirstOrder.SetTheory.UlamMatrix

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

noncomputable def ulamRowUnion (c κ α : V) : V :=
  {β ∈ hartogs κ; ∃ ξ ∈ κ, β ∈ ulamCell c κ α ξ}

@[simp] theorem mem_ulamRowUnion {c κ α β : V} :
    β ∈ ulamRowUnion c κ α ↔ β ∈ hartogs κ ∧ ∃ ξ ∈ κ, β ∈ ulamCell c κ α ξ := by
  simp only [ulamRowUnion, mem_sep_iff]

theorem IsUlamSelector.row_complement_cardLE {c κ α : V}
    (h : IsUlamSelector c κ) (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ)
    (hα : α ∈ hartogs κ) : (hartogs κ) \ ulamRowUnion c κ α ≤# κ := by
  have hκH := (hartogs_least_cardinal_above_of_isCardinal hκ).2.1
  have hlim := isLimitOrdinal_of_isCardinal_of_ω_subset (hartogs_isCardinal κ)
    (subset_trans hω ((hartogs_isOrdinal κ).transitive _ hκH))
  apply (cardLE_of_subset (show (hartogs κ) \ ulamRowUnion c κ α ⊆ succ α from ?_)).trans
    (cardLE_of_mem_hartogs (hlim.succ_mem hα))
  intro β hβ
  obtain ⟨hβH, hnot⟩ := mem_sdiff_iff.mp hβ
  letI := (hartogs_isOrdinal κ).of_mem hα
  letI := (hartogs_isOrdinal κ).of_mem hβH
  rcases IsOrdinal.mem_trichotomy (α := β) (β := α) with hlt | he | hgt
  · exact mem_succ_iff.mpr (Or.inr hlt)
  · exact mem_succ_iff.mpr (Or.inl he)
  · exact (hnot (mem_ulamRowUnion.mpr ⟨hβH, h.row_covers_tail hβH hgt⟩)).elim

end LO.FirstOrder.SetTheory
