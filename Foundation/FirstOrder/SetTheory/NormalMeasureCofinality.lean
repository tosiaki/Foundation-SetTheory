module

public import Foundation.FirstOrder.SetTheory.NormalUltrafilterPressingDown
public import Foundation.FirstOrder.SetTheory.MeasurableUniform
public import Foundation.FirstOrder.SetTheory.StationaryCofinalMatrix

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A normal measure cannot contain a family of ordinals with cofinal
sequences of one fixed length below its completeness cardinal. -/
theorem IsNormalFilterOn.no_fixed_cofinal_matrix {U κ S μ F : V}
    (hn : IsNormalFilterOn U κ) (hU : IsUltrafilterOn U κ)
    (hc : IsCardinalCompleteFilterOn U κ κ) (hnp : ¬ IsPrincipalFilterOn U κ)
    (hκ : IsCardinal κ) (hAC : HasChoice V) (hμ : μ ∈ κ) (hS : S ∈ U)
    (hF : F ∈ (κ ^ μ) ^ S) (hcf : ∀ x ∈ S, IsCofinalFunction (F ‘ x) μ x) : False := by
  have hSκ := hU.1.subset_space S hS
  have hex : ∀ i ∈ μ, ∃ A ∈ U, A ⊆ S ∧
      ∃ β ∈ κ, ∀ x ∈ A, (F ‘ x) ‘ i = β := by
    intro i hi
    obtain ⟨g, hg, hgg⟩ := graph_exists_mem_function_of_definableFunction S κ
      (fun x ↦ (F ‘ x) ‘ i) (by definability) (fun x hx ↦
        hκ.1.transitive x (hSκ x hx) _
          (range_subset_of_mem_function (hcf x hx).mem_function _
            (value_mem_range (hcf x hx).mem_function hi)))
    have hgv x (hx : x ∈ S) : g ‘ x = (F ‘ x) ‘ i :=
      value_eq_of_kpair_mem hg ((hgg x hx _).mpr rfl)
    obtain ⟨β, hβ, hlevel⟩ := hn.pressingDown_ultrafilter hU hS
      ⟨hg, fun x hx ↦ (hgv x hx).symm ▸
        range_subset_of_mem_function (hcf x hx).mem_function _
          (value_mem_range (hcf x hx).mem_function hi)⟩
    exact ⟨functionLevelSet g S β, hlevel, sep_subset, β, hβ,
      fun x hx ↦ (hgv x (mem_functionLevelSet.mp hx).1).symm.trans
        (mem_functionLevelSet.mp hx).2⟩
  obtain ⟨D, hD, hDs⟩ := hAC.select_definable_relation μ U
    (fun i A ↦ A ⊆ S ∧ ∃ β ∈ κ, ∀ x ∈ A, (F ‘ x) ‘ i = β)
    (by definability) hex
  have hle := hAC.range_cardLE hD
  have hmκ := cardLE_of_subset (hκ.1.transitive _ hμ)
  have hiU := hc.2 (range D) (range_subset_of_mem_function hD)
    ⟨hle.trans hmκ, fun hh ↦ hκ.2 μ hμ ⟨hmκ, hh.trans hle⟩⟩
  let J := S ∩ intersectionWithin κ (range D)
  have hJ : J ∈ U := hU.1.inter_mem _ hS _ hiU
  obtain ⟨x, hx⟩ := hU.1.member_nonempty hJ
  have hxS := (mem_inter_iff.mp hx).1
  have hFn y (hy : y ∈ S) : F ‘ y ∈ κ ^ μ :=
    range_subset_of_mem_function hF _ (value_mem_range hF hy)
  have hsingle : J ⊆ ({x} : V) := by
    intro y hy
    have hyS := (mem_inter_iff.mp hy).1
    have heval i (hi : i ∈ μ) : (F ‘ y) ‘ i = (F ‘ x) ‘ i := by
      obtain ⟨_, β, _, hconst⟩ := hDs i hi
      have hxD := (mem_intersectionWithin.mp (mem_inter_iff.mp hx).2).2 _ (value_mem_range hD hi)
      have hyD := (mem_intersectionWithin.mp (mem_inter_iff.mp hy).2).2 _ (value_mem_range hD hi)
      exact (hconst y hyD).trans (hconst x hxD).symm
    have hxy : F ‘ y = F ‘ x := by
      apply function_ext (hFn y hyS) (hFn x hxS)
      intro i hi z _ hiz
      obtain ⟨t, _, hit⟩ := exists_of_mem_function (hFn x hxS) i hi
      have hzt : z = t := (value_eq_of_kpair_mem (hFn y hyS) hiz).symm.trans
        ((heval i hi).trans (value_eq_of_kpair_mem (hFn x hxS) hit))
      exact hzt.symm ▸ hit
    apply mem_singleton_iff.mpr
    calc
      y = ⋃ˢ range (F ‘ y) := (hcf y hyS).isCofinal.2.symm
      _ = ⋃ˢ range (F ‘ x) := by rw [hxy]
      _ = x := (hcf x hxS).isCofinal.2
  have hsing := hU.1.upward _ hJ ({x} : V) hsingle
    (fun z hz ↦ (mem_singleton_iff.mp hz).symm ▸ hSκ x hxS)
  exact hnp (hU.isPrincipal_iff_singleton_mem.mpr ⟨x, hSκ x hxS, hsing⟩)

end LO.FirstOrder.SetTheory
