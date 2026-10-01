module

public import Foundation.FirstOrder.SetTheory.MeasurableUniform
public import Foundation.FirstOrder.SetTheory.StrongLimit

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsMeasurableCardinal.isRegular {κ : V} (h : IsMeasurableCardinal κ)
    (hAC : HasChoice V) : IsRegular κ := by
  obtain ⟨U, hU, hnp, hcomplete⟩ := h.2.2
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset h.1 (h.1.1.transitive _ h.2.1)
  have hc := cofinality_isCardinal_of_isLimitOrdinal hl
  by_contra hn
  have hcκ : cofinality κ ∈ κ := by
    letI := h.1.1
    letI := hc.1
    rcases IsOrdinal.subset_iff.mp (cofinality_subset_of_isLimitOrdinal hl) with he | hm
    · exact (hn he).elim
    · exact hm
  have hsmall := (cardLT_iff_mem_of_isCardinal hc h.1).mpr hcκ
  obtain ⟨c, hcf⟩ := cofinality_hasFunction (hasCofinalFunction_of_isLimitOrdinal hl)
  have hv (i : V) (hi : i ∈ cofinality κ) : c ‘ i ∈ κ :=
    range_subset_of_mem_function hcf.mem_function _ (value_mem_range hcf.mem_function hi)
  have hcompl (i : V) (hi : i ∈ cofinality κ) : κ \ (c ‘ i) ∈ U := by
    have hs := h.1.1.transitive _ (hv i hi)
    have hle := cardLE_of_subset hs
    exact hU.small_complement_mem hcomplete hnp hAC hs
      ⟨hle, fun hh ↦ h.1.2 _ (hv i hi) ⟨hle, hh⟩⟩
  obtain ⟨f, hf, hgraph⟩ := graph_exists_mem_function_of_definableFunction (cofinality κ) U
    (fun i ↦ κ \ (c ‘ i)) (by definability) hcompl
  have hfval (i : V) (hi : i ∈ cofinality κ) : f ‘ i = κ \ (c ‘ i) :=
    value_eq_of_kpair_mem hf ((hgraph i hi _).mpr rfl)
  have hI := hcomplete.2 (range f) (range_subset_of_mem_function hf)
    ⟨(hAC.range_cardLE hf).trans hsmall.1, fun hh ↦ hsmall.2 (hh.trans (hAC.range_cardLE hf))⟩
  have hempty : intersectionWithin κ (range f) = ∅ := by
    apply mem_ext_iff.mpr
    intro x
    simp only [not_mem_empty, iff_false]
    intro hx
    obtain ⟨hxκ, hxI⟩ := mem_intersectionWithin.mp hx
    rw [← hcf.isCofinal.2] at hxκ
    obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hxκ
    obtain ⟨i, hiC⟩ := mem_range_iff.mp hC
    have hi := (mem_of_mem_functions hcf.mem_function hiC).1
    have hh := hxI _ (value_mem_range hf hi)
    rw [hfval i hi] at hh
    exact (mem_sdiff_iff.mp hh).2 ((value_eq_of_kpair_mem hcf.mem_function hiC).symm ▸ hxC)
  exact hU.1.empty_not_mem (hempty ▸ hI)

end LO.FirstOrder.SetTheory
