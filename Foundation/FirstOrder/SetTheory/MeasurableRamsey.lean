module

public import Foundation.FirstOrder.SetTheory.NormalMeasureFiniteHomogeneity
public import Foundation.FirstOrder.SetTheory.NormalUltrafilterNormalization

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A partition of all finite subsets into fewer than kappa blocks is
homogeneous at each finite size on one member of the normal measure. -/
theorem IsNormalFilterOn.finite_partition_member {U κ P : V}
    (hN : IsNormalFilterOn U κ) (hU : IsUltrafilterOn U κ)
    (hc : IsCardinalCompleteFilterOn U κ κ) (hκ : IsCardinal κ)
    (hω : (ω : V) ∈ κ) (hAC : HasChoice V)
    (hP : IsPartitionOn P (finiteSubsets κ)) (hSmall : P <# κ) :
    ∃ H ∈ U, ∀ n ∈ (ω : V), ∃ B ∈ P, subsetsOfCardinality H n ⊆ B := by
  obtain ⟨f, hf, hfs⟩ := hAC.select_definable_relation (finiteSubsets κ) P
    (fun s B ↦ s ∈ B) (by definability) (fun s hs ↦ hP.block_of_point hs)
  obtain ⟨H, hH, hhom⟩ := hN.simultaneous_finite_homogeneous_member hU hc hκ hω hAC hSmall hf
  refine ⟨H, hH, ?_⟩
  intro n hn
  obtain ⟨B, hBP, hB⟩ := hhom n hn
  refine ⟨B, hBP, fun s hs ↦ ?_⟩
  have hsfin := sizedSubsets_subset_finiteSubsets hn s
    (subsetsOfCardinality_mono (hU.1.subset_space H hH) s hs)
  exact (hB s hs) ▸ hfs s hsfin

theorem IsNormalFilterOn.hasRamseyProperty {U κ : V}
    (hN : IsNormalFilterOn U κ) (hU : IsUltrafilterOn U κ)
    (hc : IsCardinalCompleteFilterOn U κ κ) (hnp : ¬ IsPrincipalFilterOn U κ)
    (hκ : IsCardinal κ) (hω : (ω : V) ∈ κ) (hAC : HasChoice V) : HasRamseyProperty κ := by
  intro R B hcover _
  obtain ⟨f, hf, hfs⟩ := hAC.select_definable_relation (finiteSubsets κ) (2 : V)
    (fun s i ↦ (s ∈ R ∧ i = 0) ∨ (s ∉ R ∧ i = 1)) (by definability) (by
      intro s hs
      by_cases hh : s ∈ R
      · exact ⟨0, by simp, Or.inl ⟨hh, rfl⟩⟩
      · exact ⟨1, by simp, Or.inr ⟨hh, rfl⟩⟩)
  have hTwo : (2 : V) <# κ := (IsFinite.of_mem_ω two_mem_ω).cardLT_of_omega_subset
    (hκ.1.transitive _ hω)
  obtain ⟨H, hH, hhom⟩ := hN.simultaneous_finite_homogeneous_member hU hc hκ hω hAC hTwo hf
  have hHκ := hU.1.subset_space H hH
  refine ⟨H, hHκ, hU.member_cardEQ_of_cardinalComplete hc hnp hAC hH, ?_⟩
  intro n hn
  obtain ⟨a, _, hConst⟩ := hhom n hn
  have hfinite s (hs : s ∈ subsetsOfCardinality H n) : s ∈ finiteSubsets κ :=
    sizedSubsets_subset_finiteSubsets hn s (subsetsOfCardinality_mono hHκ s hs)
  by_cases ha : a = 0
  · left
    intro s hs
    rcases hfs s (hfinite s hs) with ⟨hm, _⟩ | ⟨_, hv1⟩
    · exact hm
    · exact (one_ne_zero (hv1.symm.trans ((hConst s hs).trans ha))).elim
  · right
    intro s hs
    have hnot : s ∉ R := by
      rcases hfs s (hfinite s hs) with ⟨_, hv0⟩ | ⟨hh, _⟩
      · exact (ha ((hConst s hs).symm.trans hv0)).elim
      · exact hh
    exact (mem_union_iff.mp (hcover.symm ▸ hfinite s hs)).resolve_left hnot

/-- In ZFC every measurable cardinal is Ramsey. -/
theorem IsMeasurableCardinal.isRamsey {κ : V} (h : IsMeasurableCardinal κ)
    (hAC : HasChoice V) : IsRamseyCardinal κ := by
  obtain ⟨U, hU, hnp, hc, hN⟩ := h.exists_normal_ultrafilter hAC
  exact ⟨h.1, h.1.1.transitive _ h.2.1, hN.hasRamseyProperty hU hc hnp h.1 h.2.1 hAC⟩

end LO.FirstOrder.SetTheory
