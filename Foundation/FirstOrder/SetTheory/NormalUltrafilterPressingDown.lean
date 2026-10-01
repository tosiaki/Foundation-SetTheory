module

public import Foundation.FirstOrder.SetTheory.NormalIdealPressingDown
public import Foundation.FirstOrder.SetTheory.Ultrafilter

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- For an ultrafilter, positivity for the dual ideal is membership. -/
theorem IsUltrafilterOn.not_mem_dual_iff {U α S : V} (hU : IsUltrafilterOn U α)
    (hS : S ⊆ α) : S ∉ dualSetIdeal U α ↔ S ∈ U := by
  rw [mem_dualSetIdeal, and_iff_right hS, hU.complement_mem_iff hS]
  exact not_not

theorem IsNormalFilterOn.pressingDown_ultrafilter {U α : V}
    (h : IsNormalFilterOn U α) (hU : IsUltrafilterOn U α)
    {S f : V} (hS : S ∈ U) (hf : IsRegressiveOn f S α) :
    ∃ β ∈ α, functionLevelSet f S β ∈ U := by
  have hSα := hU.1.subset_space S hS
  obtain ⟨β, hβ, hp⟩ := h.dual_isNormalIdeal.pressingDown S hSα
    ((hU.not_mem_dual_iff hSα).mpr hS) f hf
  exact ⟨β, hβ, (hU.not_mem_dual_iff (subset_trans sep_subset hSα)).mp hp⟩

/-- The pressing-down criterion for a normal ultrafilter, without AC. -/
theorem IsUltrafilterOn.isNormal_of_pressingDown {U α : V}
    (hU : IsUltrafilterOn U α) (hα : IsOrdinal α)
    (hp : ∀ S ∈ U, ∀ f, IsRegressiveOn f S α →
      ∃ β ∈ α, functionLevelSet f S β ∈ U) : IsNormalFilterOn U α := by
  refine ⟨hα, hU.1, ?_⟩
  intro D hD
  by_contra hn
  let S := α \ diagonalIntersection D α
  have hS : S ∈ U := (hU.complement_mem_iff
    (fun x hx ↦ (mem_diagonalIntersection.mp hx).1)).mpr hn
  obtain ⟨E, hE, hEg⟩ := graph_exists_mem_function_of_definableFunction α (℘ α)
    (fun i ↦ α \ (D ‘ i)) (by definability)
    (fun _ _ ↦ mem_power_iff.mpr (fun x hx ↦ (mem_sdiff_iff.mp hx).1))
  have hEv i (hi : i ∈ α) : E ‘ i = α \ (D ‘ i) :=
    value_eq_of_kpair_mem hE ((hEg i hi _).mpr rfl)
  have hSdiag (x : V) (hx : x ∈ S) : x ∈ diagonalUnion E α := by
    obtain ⟨hxα, hnot⟩ := mem_sdiff_iff.mp hx
    have hex : ∃ i ∈ x, x ∉ D ‘ i := by
      by_contra hh
      push_neg at hh
      exact hnot (mem_diagonalIntersection.mpr ⟨hxα, hh⟩)
    obtain ⟨i, hix, hxi⟩ := hex
    exact mem_diagonalUnion.mpr ⟨hxα, i, hix,
      (hEv i (hα.transitive x hxα i hix)).symm ▸ mem_sdiff_iff.mpr ⟨hxα, hxi⟩⟩
  obtain ⟨f, hf, hfg⟩ := graph_exists_mem_function_of_definableFunction S α
    (diagonalWitnessIndex E) (by definability) (fun x hx ↦
      hα.transitive x (hU.1.subset_space S hS x hx) _
        (diagonalWitnessIndex_spec hα (hSdiag x hx)).1)
  have hfv x (hx : x ∈ S) : f ‘ x = diagonalWitnessIndex E x :=
    value_eq_of_kpair_mem hf ((hfg x hx _).mpr rfl)
  obtain ⟨β, hβ, hlevel⟩ := hp S hS f ⟨hf, fun x hx ↦
    (hfv x hx).symm ▸ (diagonalWitnessIndex_spec hα (hSdiag x hx)).1⟩
  apply hU.1.complement_not_mem (range_subset_of_mem_function hD _ (value_mem_range hD hβ))
  apply hU.1.upward _ hlevel _ _ (fun x hx ↦ (mem_sdiff_iff.mp hx).1)
  intro x hx
  obtain ⟨hxS, hfx⟩ := mem_functionLevelSet.mp hx
  have hh := (diagonalWitnessIndex_spec hα (hSdiag x hxS)).2
  rw [← hfv x hxS, hfx, hEv β hβ] at hh
  exact hh

theorem isNormalFilterOn_iff_ultrafilter_pressingDown {U α : V}
    (hU : IsUltrafilterOn U α) (hα : IsOrdinal α) :
    IsNormalFilterOn U α ↔ ∀ S ∈ U, ∀ f, IsRegressiveOn f S α →
      ∃ β ∈ α, functionLevelSet f S β ∈ U :=
  ⟨fun h _ hS _ hf ↦ h.pressingDown_ultrafilter hU hS hf,
    hU.isNormal_of_pressingDown hα⟩

end LO.FirstOrder.SetTheory
