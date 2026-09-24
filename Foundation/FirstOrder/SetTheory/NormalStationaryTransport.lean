module

public import Foundation.FirstOrder.SetTheory.OrdinalClubCofinality

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

noncomputable def ordinalPreimage (f μ A : V) : V :=
  sep μ (fun i ↦ f ‘ i ∈ A) (by definability)

@[simp] theorem mem_ordinalPreimage {f μ A i : V} :
    i ∈ ordinalPreimage f μ A ↔ i ∈ μ ∧ f ‘ i ∈ A := mem_sep_iff

instance ordinalPreimage.definable : ℒₛₑₜ-function₃[V] ordinalPreimage := by
  have hd : ℒₛₑₜ-relation₄[V] (fun P f μ A ↦ ∀ i, i ∈ P ↔ i ∈ μ ∧ f ‘ i ∈ A) := by definability
  apply hd.of_iff
  intro v
  change v 0 = ordinalPreimage (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_ordinalPreimage]

theorem IsNormalOrdinalFunction.value_mem_iff {f μ α i j : V}
    (hf : IsNormalOrdinalFunction f μ α) (hi : i ∈ μ) (hj : j ∈ μ) :
    f ‘ i ∈ f ‘ j ↔ i ∈ j := by
  refine ⟨fun h ↦ ?_, hf.2.2.1.2 i hi j hj⟩
  letI := hf.1.of_mem hi
  letI := hf.1.of_mem hj
  rcases IsOrdinal.mem_trichotomy (α := i) (β := j) with hh | hh | hh
  · exact hh
  · exact (mem_irrefl (f ‘ j) (hh ▸ h)).elim
  · have ho := hf.2.1.of_mem (range_subset_of_mem_function hf.2.2.1.1 _
      (value_mem_range hf.2.2.1.1 hi))
    exact (mem_irrefl (f ‘ i) (ho.transitive _ (hf.2.2.1.2 j hj i hi hh) _ h)).elim

theorem IsNormalOrdinalFunction.club_image {f μ α C : V}
    (hf : IsNormalOrdinalFunction f μ α) (hcof : IsCofinal (range f) α)
    (hC : IsClubInOrdinal C μ) : IsClubInOrdinal (f “ C) α := by
  have hFun := hf.2.2.1.1
  have hv (i : V) (hi : i ∈ μ) : f ‘ i ∈ α :=
    range_subset_of_mem_function hFun _ (value_mem_range hFun hi)
  have hSub : (f “ C) ⊆ α := image_subset_of_mem_function hFun
  have hClosed : IsClosedInOrdinal (f “ C) α := by
    refine ⟨hf.2.1, hSub, ?_⟩
    intro δ hδ hl
    have hδr := (hf.closed_range hcof).2.2 δ hδ
      (hl.mono (fun x hx ↦ by
        obtain ⟨i, _, hix⟩ := mem_image_iff.mp hx
        exact mem_range_iff.mpr ⟨i, hix⟩))
    obtain ⟨i, hiδ⟩ := mem_range_iff.mp hδr
    have hi := (mem_of_mem_functions hFun hiδ).1
    have he := value_eq_of_kpair_mem hFun hiδ
    have hbelow {y : V} (hy : y ∈ (f “ C) ∩ δ) :
        ∃ j ∈ C ∩ i, f ‘ j = y := by
      obtain ⟨j, hjC, hjy⟩ := mem_image_iff.mp (mem_inter_iff.mp hy).1
      have hj := hC.1.2.1 j hjC
      have hjv := value_eq_of_kpair_mem hFun hjy
      have hji : j ∈ i := (hf.value_mem_iff hj hi).mp
        (by rw [hjv, he]; exact (mem_inter_iff.mp hy).2)
      exact ⟨j, mem_inter_iff.mpr ⟨hjC, hji⟩, hjv⟩
    have hin : i ≠ 0 := by
      intro hz
      obtain ⟨x, hx⟩ := ne_empty_iff_isNonempty.mp (show δ ≠ ∅ by simpa [zero_def] using hl.2.1)
      obtain ⟨y, hy, _⟩ := mem_sUnion_iff.mp (hl.2.2.symm ▸ hx)
      obtain ⟨j, hj, _⟩ := hbelow hy
      exact not_mem_empty (hz ▸ (mem_inter_iff.mp hj).2)
    have hli : IsOrdinalLimitPoint C i := by
      refine ⟨hf.1.of_mem hi, hin, subset_antisymm ?_ ?_⟩
      · intro x hx
        obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
        exact (hf.1.of_mem hi).transitive y (mem_inter_iff.mp hy).2 x hxy
      · intro j hji
        have hj := hf.1.transitive i hi j hji
        have hfjδ : f ‘ j ∈ δ := he ▸ hf.2.2.1.2 j hj i hi hji
        obtain ⟨y, hy, hfy⟩ := mem_sUnion_iff.mp (hl.2.2.symm ▸ hfjδ)
        obtain ⟨k, hk, hky⟩ := hbelow hy
        have hkμ := hC.1.2.1 k (mem_inter_iff.mp hk).1
        exact mem_sUnion_iff.mpr ⟨k, hk, (hf.value_mem_iff hj hkμ).mp (hky.symm ▸ hfy)⟩
    exact mem_image_iff.mpr ⟨i, hC.1.2.2 i hi hli, hiδ⟩
  refine ⟨hClosed, hf.2.1, hSub, subset_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
    exact hf.2.1.transitive y (hSub y hy) x hxy
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp (hcof.2.symm ▸ hx)
    obtain ⟨i, hiy⟩ := mem_range_iff.mp hy
    have hi := (mem_of_mem_functions hFun hiy).1
    obtain ⟨j, hjC, hij⟩ := mem_sUnion_iff.mp (hC.2.2.2.symm ▸ hi)
    have hj := hC.1.2.1 j hjC
    have hxfj := (hf.2.1.of_mem (hv j hj)).transitive _ (hf.2.2.1.2 i hi j hj hij) _
      ((value_eq_of_kpair_mem hFun hiy).symm ▸ hxy)
    exact mem_sUnion_iff.mpr ⟨f ‘ j, ordinal_function_value_mem_image hFun hj hjC, hxfj⟩

theorem IsNormalOrdinalFunction.closed_preimage {f μ α C : V}
    (hf : IsNormalOrdinalFunction f μ α) (hC : IsClosedInOrdinal C α) :
    IsClosedInOrdinal (ordinalPreimage f μ C) μ := by
  have hFun := hf.2.2.1.1
  have hv (i : V) (hi : i ∈ μ) : f ‘ i ∈ α :=
    range_subset_of_mem_function hFun _ (value_mem_range hFun hi)
  refine ⟨hf.1, sep_subset, ?_⟩
  intro δ hδ hl
  have hlf := hf.isLimitOrdinal_value hδ hl.isLimitOrdinal
  apply mem_ordinalPreimage.mpr
  refine ⟨hδ, hC.2.2 _ (hv δ hδ) ⟨hlf.1, hlf.2.1, subset_antisymm ?_ ?_⟩⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
    exact hlf.1.transitive y (mem_inter_iff.mp hy).2 x hxy
  · intro x hx
    rw [hf.2.2.2 δ hδ hl.isLimitOrdinal] at hx
    obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
    obtain ⟨j, hjδ, hjy⟩ := mem_image_iff.mp hy
    have hj := hf.1.transitive δ hδ j hjδ
    obtain ⟨k, hk, hjk⟩ := mem_sUnion_iff.mp (hl.2.2.symm ▸ hjδ)
    have hkδ := (mem_inter_iff.mp hk).2
    have hkP := mem_ordinalPreimage.mp (mem_inter_iff.mp hk).1
    have hxfk := (hf.2.1.of_mem (hv k hkP.1)).transitive _
      (hf.2.2.1.2 j hj k hkP.1 hjk) _ ((value_eq_of_kpair_mem hFun hjy).symm ▸ hxy)
    exact mem_sUnion_iff.mpr ⟨f ‘ k,
      mem_inter_iff.mpr ⟨hkP.2, hf.2.2.1.2 k hkP.1 δ hδ hkδ⟩, hxfk⟩

theorem IsNormalOrdinalFunction.club_preimage {f μ α C : V}
    (hf : IsNormalOrdinalFunction f μ α) (hcof : IsCofinal (range f) α)
    (hα : IsLimitOrdinal α) (hω : (ω : V) ∈ cofinality α)
    (hC : IsClubInOrdinal C α) : IsClubInOrdinal (ordinalPreimage f μ C) μ := by
  have hFun := hf.2.2.1.1
  have hR : IsClubInOrdinal (range f) α := ⟨hf.closed_range hcof, hf.2.1, hcof⟩
  have hI := hC.inter_of_cofinality hR hα hω
  have hClosed := hf.closed_preimage hC.1
  refine ⟨hClosed, hf.1, hClosed.2.1, subset_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
    exact hf.1.transitive y (mem_ordinalPreimage.mp hy).1 x hxy
  · intro i hi
    have hfi := range_subset_of_mem_function hFun _ (value_mem_range hFun hi)
    obtain ⟨y, hy, hfy⟩ := mem_sUnion_iff.mp (hI.2.2.2.symm ▸ hfi)
    obtain ⟨j, hjy⟩ := mem_range_iff.mp (mem_inter_iff.mp hy).2
    have hj := (mem_of_mem_functions hFun hjy).1
    have he := value_eq_of_kpair_mem hFun hjy
    exact mem_sUnion_iff.mpr ⟨j, mem_ordinalPreimage.mpr ⟨hj, he.symm ▸ (mem_inter_iff.mp hy).1⟩,
      (hf.value_mem_iff hi hj).mp (he.symm ▸ hfy)⟩

/-- Pullback needs no uncountable-cofinality assumption. -/
theorem IsNormalOrdinalFunction.stationary_preimage {f μ α S : V}
    (hf : IsNormalOrdinalFunction f μ α) (hcof : IsCofinal (range f) α)
    (hS : IsStationaryInOrdinal S α) : IsStationaryInOrdinal (ordinalPreimage f μ S) μ := by
  refine ⟨hf.1, sep_subset, fun C hC ↦ ?_⟩
  obtain ⟨y, hy⟩ := hS.2.2 _ (hf.club_image hcof hC)
  obtain ⟨i, hiC, hiy⟩ := mem_image_iff.mp (mem_inter_iff.mp hy).2
  have he := value_eq_of_kpair_mem hf.2.2.1.1 hiy
  exact ⟨i, mem_inter_iff.mpr ⟨mem_ordinalPreimage.mpr
    ⟨hC.1.2.1 i hiC, he.symm ▸ (mem_inter_iff.mp hy).1⟩, hiC⟩⟩

/-- Forward transport needs the club intersection property in the target. -/
theorem IsNormalOrdinalFunction.stationary_image {f μ α S : V}
    (hf : IsNormalOrdinalFunction f μ α) (hcof : IsCofinal (range f) α)
    (hα : IsLimitOrdinal α) (hω : (ω : V) ∈ cofinality α)
    (hS : IsStationaryInOrdinal S μ) : IsStationaryInOrdinal (f “ S) α := by
  refine ⟨hf.2.1, image_subset_of_mem_function hf.2.2.1.1, fun C hC ↦ ?_⟩
  obtain ⟨i, hi⟩ := hS.2.2 _ (hf.club_preimage hcof hα hω hC)
  obtain ⟨hiμ, hfi⟩ := mem_ordinalPreimage.mp (mem_inter_iff.mp hi).2
  exact ⟨f ‘ i, mem_inter_iff.mpr
    ⟨ordinal_function_value_mem_image hf.2.2.1.1 hiμ (mem_inter_iff.mp hi).1, hfi⟩⟩

end LO.FirstOrder.SetTheory
