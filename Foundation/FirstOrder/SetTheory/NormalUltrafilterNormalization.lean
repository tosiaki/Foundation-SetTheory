module

public import Foundation.FirstOrder.SetTheory.UltrafilterFunctionMinimum
public import Foundation.FirstOrder.SetTheory.UltrafilterUnboundedFunctions
public import Foundation.FirstOrder.SetTheory.UltrafilterCardinalPushforward
public import Foundation.FirstOrder.SetTheory.CardinalProduct

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Normalize a nonprincipal, kappa-complete ultrafilter by a minimal
unbounded self-map. The original ultrafilter need not be normal. -/
theorem IsUltrafilterOn.exists_normal_pushforward {U κ : V}
    (hU : IsUltrafilterOn U κ) (hc : IsCardinalCompleteFilterOn U κ κ)
    (hnp : ¬ IsPrincipalFilterOn U κ) (hκ : IsCardinal κ)
    (hω : (ω : V) ∈ κ) (hAC : HasChoice V) :
    ∃ f ∈ κ ^ κ, IsUltrafilterOn (filterPushforward U f κ κ) κ ∧
      ¬ IsPrincipalFilterOn (filterPushforward U f κ κ) κ ∧
      IsCardinalCompleteFilterOn (filterPushforward U f κ κ) κ κ ∧
      IsNormalFilterOn (filterPushforward U f κ κ) κ := by
  have hωsub := hκ.1.transitive _ hω
  have hzero : (0 : V) ∈ κ := hωsub _ zero_mem_ω
  let H := {f ∈ κ ^ κ; IsUnboundedModulo f U κ}
  have hne : IsNonempty H := ⟨identity κ, mem_sep_iff.mpr
    ⟨identity_mem_function κ, hU.identity_unbounded hc hnp hκ hωsub hAC⟩⟩
  obtain ⟨f, hfH, hmin⟩ := exists_ultrafilter_minimal_function hAC hκ hω hc
    (show H ⊆ κ ^ κ from sep_subset) hne
  obtain ⟨hf, hfu⟩ := mem_sep_iff.mp hfH
  let W := filterPushforward U f κ κ
  have hW : IsUltrafilterOn W κ := hU.pushforward hf
  have hWnp : ¬ IsPrincipalFilterOn W κ := by
    apply hU.pushforward_nonprincipal hf
    intro β hβ hsing
    obtain ⟨x, hx⟩ := hU.1.member_nonempty (hU.1.inter_mem _ hsing _ (hfu.2 β hβ))
    obtain ⟨hxs, hxt⟩ := mem_inter_iff.mp hx
    have he := mem_singleton_iff.mp (mem_filterPreimage.mp hxs).2
    exact mem_irrefl β (he ▸ (mem_ordinalFunctionTail.mp hxt).2)
  refine ⟨f, hf, hW, hWnp, hU.pushforward_cardinalComplete hc hf hAC, ?_⟩
  apply hW.isNormal_of_pressingDown hκ.1
  intro S hS r hr
  have hA : filterPreimage f κ S ∈ U := (mem_filterPushforward.mp hS).2
  obtain ⟨g, hg, hgg⟩ := graph_exists_mem_function_of_definableFunction κ κ
    (fun i ↦ productClamp κ (r ‘ (f ‘ i))) (by definability)
    (fun _ _ ↦ productClamp_mem hzero)
  have hgv i (hi : i ∈ filterPreimage f κ S) : g ‘ i = r ‘ (f ‘ i) := by
    obtain ⟨hiκ, hfiS⟩ := mem_filterPreimage.mp hi
    have hrval := range_subset_of_mem_function hr.1 _ (value_mem_range hr.1 hfiS)
    rw [value_eq_of_kpair_mem hg ((hgg i hiκ _).mpr rfl), productClamp_of_mem hrval]
  have hgf : ordinalComparisonSet g f κ ∈ U := by
    apply hU.1.upward _ hA _ _ (fun i hi ↦ (mem_ordinalComparisonSet.mp hi).1)
    intro i hi
    obtain ⟨hiκ, hfiS⟩ := mem_filterPreimage.mp hi
    exact mem_ordinalComparisonSet.mpr ⟨hiκ,
      (hgv i (mem_filterPreimage.mpr ⟨hiκ, hfiS⟩)).symm ▸ hr.2 _ hfiS⟩
  have hgn : ¬ IsUnboundedModulo g U κ :=
    fun hgu ↦ hmin g (mem_sep_iff.mpr ⟨hg, hgu⟩) hgf
  obtain ⟨β, hβ, hlevel⟩ := hU.constant_of_not_unbounded hc hκ hωsub hAC hg hgn
  refine ⟨β, hβ, mem_filterPushforward.mpr ⟨?_, ?_⟩⟩
  · exact subset_trans sep_subset (hW.1.subset_space S hS)
  · apply hU.1.upward _ (hU.1.inter_mem _ hA _ hlevel) _ _
      (fun i hi ↦ (mem_filterPreimage.mp hi).1)
    intro i hi
    obtain ⟨hiA, hiL⟩ := mem_inter_iff.mp hi
    obtain ⟨hiκ, hfiS⟩ := mem_filterPreimage.mp hiA
    exact mem_filterPreimage.mpr ⟨hiκ, mem_functionLevelSet.mpr
      ⟨hfiS, (hgv i hiA).symm.trans (mem_functionLevelSet.mp hiL).2⟩⟩

theorem IsMeasurableCardinal.exists_normal_ultrafilter {κ : V}
    (h : IsMeasurableCardinal κ) (hAC : HasChoice V) :
    ∃ W, IsUltrafilterOn W κ ∧ ¬ IsPrincipalFilterOn W κ ∧
      IsCardinalCompleteFilterOn W κ κ ∧ IsNormalFilterOn W κ := by
  obtain ⟨U, hU, hnp, hc⟩ := h.2.2
  obtain ⟨f, _, hw⟩ := hU.exists_normal_pushforward hc hnp h.1 h.2.1 hAC
  exact ⟨filterPushforward U f κ κ, hw⟩

end LO.FirstOrder.SetTheory
