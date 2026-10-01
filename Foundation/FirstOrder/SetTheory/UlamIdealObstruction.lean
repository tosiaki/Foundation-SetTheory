module

public import Foundation.FirstOrder.SetTheory.UlamMatrix
public import Foundation.FirstOrder.SetTheory.IdealSmallSets

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

instance ulamCell.fixed_definable (c κ : V) : ℒₛₑₜ-function₂[V] (ulamCell c κ) := by
  have hd : ℒₛₑₜ-relation₃[V] (fun A α ξ ↦ ∀ β, β ∈ A ↔
    β ∈ hartogs κ ∧ α ∈ β ∧ (c ‘ (injectionCandidates κ β)) ‘ α = ξ) := by definability
  apply hd.of_iff
  intro v
  change v 0 = ulamCell c κ (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_ulamCell]

theorem IsUlamSelector.exists_positive_in_row {c κ I α : V}
    (h : IsUlamSelector c κ) (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ)
    (hI : IsCardinalCompleteIdealOn I (hartogs κ) (hartogs κ))
    (hs : ∀ x ∈ hartogs κ, ({x} : V) ∈ I) (hAC : HasChoice V)
    (hα : α ∈ hartogs κ) : ∃ ξ ∈ κ, ulamCell c κ α ξ ∉ I := by
  classical
  have hκH := (hartogs_least_cardinal_above_of_isCardinal hκ).2.1
  have hκsmall : κ <# hartogs κ :=
    ⟨cardLE_of_subset ((hartogs_isOrdinal κ).transitive _ hκH), hartogs_not_cardLE κ⟩
  have hlim := isLimitOrdinal_of_isCardinal_of_ω_subset (hartogs_isCardinal κ)
    (subset_trans hω ((hartogs_isOrdinal κ).transitive _ hκH))
  have hsa := hlim.succ_mem hα
  have hsmall : succ α <# hartogs κ :=
    ⟨(cardLE_of_mem_hartogs hsa).trans hκsmall.1,
      fun hh ↦ hartogs_not_cardLE κ (hh.trans (cardLE_of_mem_hartogs hsa))⟩
  have hinit := hI.small_set_mem hAC hs ((hartogs_isOrdinal κ).transitive _ hsa) hsmall
  by_contra hn
  push_neg at hn
  obtain ⟨f, hf, hg⟩ := graph_exists_mem_function_of_definableFunction κ I
    (ulamCell c κ α) (by
      show ℒₛₑₜ-relation[V] (fun A ξ ↦ A = ulamCell c κ α ξ)
      simp only [mem_ext_iff, mem_ulamCell]
      definability) hn
  have hu := hI.union_range_mem hAC hf hκsmall
  apply hI.1.space_not_mem
  apply hI.1.downward _ (hI.1.union_mem _ hinit _ hu) (hartogs κ)
  intro β hβ
  letI := (hartogs_isOrdinal κ).of_mem hα
  letI := (hartogs_isOrdinal κ).of_mem hβ
  rcases IsOrdinal.mem_trichotomy (α := β) (β := α) with hlt | he | hgt
  · exact mem_union_iff.mpr (Or.inl (mem_succ_iff.mpr (Or.inr hlt)))
  · exact mem_union_iff.mpr (Or.inl (mem_succ_iff.mpr (Or.inl he)))
  · obtain ⟨ξ, hξ, hβcell⟩ := h.row_covers_tail hβ hgt
    have hp := (hg ξ hξ (ulamCell c κ α ξ)).mpr rfl
    exact mem_union_iff.mpr (Or.inr (mem_sUnion_iff.mpr
      ⟨_, mem_range_of_kpair_mem hp, hβcell⟩))

noncomputable def ulamPositiveRows (c κ I ξ : V) : V :=
  {α ∈ hartogs κ; ulamCell c κ α ξ ∉ I}

@[simp] theorem mem_ulamPositiveRows {c κ I ξ α : V} :
    α ∈ ulamPositiveRows c κ I ξ ↔ α ∈ hartogs κ ∧ ulamCell c κ α ξ ∉ I := by
  simp only [ulamPositiveRows, mem_sep_iff]

instance ulamPositiveRows.definable (c κ I : V) : ℒₛₑₜ-function₁[V] (ulamPositiveRows c κ I) := by
  have hd : ℒₛₑₜ-relation[V] (fun H ξ ↦ ∀ α, α ∈ H ↔
    α ∈ hartogs κ ∧ ulamCell c κ α ξ ∉ I) := by definability
  apply hd.of_iff
  intro v
  change v 0 = ulamPositiveRows c κ I (v 1) ↔ _
  simp only [mem_ext_iff, mem_ulamPositiveRows]

theorem IsUlamSelector.positive_rows_countable {c κ I ξ : V}
    (h : IsUlamSelector c κ) (hI : IsIdealOn I (hartogs κ))
    (hcc : HasCountableDisjointPositiveSets I (hartogs κ)) :
    ulamPositiveRows c κ I ξ ≤# (ω : V) := by
  obtain ⟨f, hf, hg⟩ := graph_exists_mem_function_of_definableFunction
    (ulamPositiveRows c κ I ξ) (℘ (hartogs κ)) (fun α ↦ ulamCell c κ α ξ)
    (by
      show ℒₛₑₜ-relation[V] (fun A α ↦ A = ulamCell c κ α ξ)
      simp only [mem_ext_iff, mem_ulamCell]
      definability) (fun _ _ ↦ mem_power_iff.mpr (fun _ hx ↦ (mem_ulamCell.mp hx).1))
  have hv (α : V) (hα : α ∈ ulamPositiveRows c κ I ξ) : f ‘ α = ulamCell c κ α ξ :=
    value_eq_of_kpair_mem hf ((hg α hα _).mpr rfl)
  apply hcc.countable_indices hI hf
  · intro α hα
    rw [hv α hα]
    exact (mem_ulamPositiveRows.mp hα).2
  · intro α hα β hβ hne
    rw [hv α hα, hv β hβ]
    exact h.column_disjoint hne

theorem no_countableChain_complete_ideal_on_successor {κ I : V}
    (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ) (hAC : HasChoice V)
    (hI : IsCardinalCompleteIdealOn I (hartogs κ) (hartogs κ))
    (hs : ∀ x ∈ hartogs κ, ({x} : V) ∈ I)
    (hcc : HasCountableDisjointPositiveSets I (hartogs κ)) : False := by
  obtain ⟨c, hc⟩ := hAC.exists_ulamSelector κ
  obtain ⟨f, hf, hg⟩ := graph_exists_mem_function_of_definableFunction κ (℘ (hartogs κ))
    (ulamPositiveRows c κ I) (by infer_instance)
    (fun _ _ ↦ mem_power_iff.mpr (fun _ hx ↦ (mem_ulamPositiveRows.mp hx).1))
  have hv (ξ : V) (hξ : ξ ∈ κ) : f ‘ ξ = ulamPositiveRows c κ I ξ :=
    value_eq_of_kpair_mem hf ((hg ξ hξ _).mpr rfl)
  have hbound : ⋃ˢ (range f) ≤# κ := by
    apply hAC.sUnion_cardLE_of_bound hκ hω (hAC.range_cardLE hf)
    intro A hA
    obtain ⟨ξ, hξA⟩ := mem_range_iff.mp hA
    have hξ := (mem_of_mem_functions hf hξA).1
    rw [(hg ξ hξ A).mp hξA]
    exact (hc.positive_rows_countable hI.1 hcc).trans (cardLE_of_subset hω)
  apply hartogs_not_cardLE κ
  apply (cardLE_of_subset ?_).trans hbound
  intro α hα
  obtain ⟨ξ, hξ, hp⟩ := hc.exists_positive_in_row hκ hω hI hs hAC hα
  exact mem_sUnion_iff.mpr ⟨f ‘ ξ, value_mem_range hf hξ,
    (hv ξ hξ).symm ▸ mem_ulamPositiveRows.mpr ⟨hα, hp⟩⟩

end LO.FirstOrder.SetTheory
