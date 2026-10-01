module

public import Foundation.FirstOrder.SetTheory.StationaryUltrafilterOrder
public import Foundation.FirstOrder.SetTheory.FilterCompleteness
public import Foundation.FirstOrder.SetTheory.StationaryCofinalMatrix

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Countable completeness excludes descending ordinal-valued functions modulo U. -/
theorem no_ultrafilter_function_descent {U κ F : V} (hAC : HasChoice V)
    (hκ : IsCardinal κ) (hω : (ω : V) ∈ κ)
    (hc : IsCardinalCompleteFilterOn U κ κ)
    (hF : F ∈ (κ ^ κ) ^ (ω : V))
    (hdesc : ∀ n ∈ (ω : V), ordinalComparisonSet (F ‘ (succ n)) (F ‘ n) κ ∈ U) : False := by
  obtain ⟨q, hq, hg⟩ := graph_exists_mem_function_of_definableFunction ω U
    (fun n ↦ ordinalComparisonSet (F ‘ (succ n)) (F ‘ n) κ) (by definability) hdesc
  have hle := hAC.range_cardLE hq
  have hwle := cardLE_of_subset (hκ.1.transitive _ hω)
  have hsmall : range q <# κ := ⟨hle.trans hwle,
    fun hh ↦ hκ.2 ω hω ⟨hwle, hh.trans hle⟩⟩
  obtain ⟨x, hx⟩ := hc.1.member_nonempty
    (hc.2 (range q) (range_subset_of_mem_function hq) hsmall)
  obtain ⟨hxκ, hxall⟩ := mem_intersectionWithin.mp hx
  have hFn n (hn : n ∈ (ω : V)) : F ‘ n ∈ κ ^ κ :=
    range_subset_of_mem_function hF _ (value_mem_range hF hn)
  obtain ⟨v, hv, hvg⟩ := graph_exists_mem_function_of_definableFunction ω κ
    (fun n ↦ (F ‘ n) ‘ x) (by definability) (fun n hn ↦
      range_subset_of_mem_function (hFn n hn) _ (value_mem_range (hFn n hn) hxκ))
  have hvv n (hn : n ∈ (ω : V)) : v ‘ n = (F ‘ n) ‘ x :=
    value_eq_of_kpair_mem hv ((hvg n hn _).mpr rfl)
  have hn : IsNonempty (range v) := ⟨v ‘ 0, value_mem_range hv zero_mem_ω⟩
  letI := hn
  have hmin : ⋂ˢ range v ∈ range v := IsOrdinal.sInter_mem
    (fun y hy ↦ hκ.1.of_mem (range_subset_of_mem_function hv y hy))
  obtain ⟨n, hnv⟩ := mem_range_iff.mp hmin
  have hnω := (mem_of_mem_functions hv hnv).1
  have he := value_eq_of_kpair_mem hv hnv
  have hlt : v ‘ (succ n) ∈ v ‘ n := by
    rw [hvv _ (ω_succ_closed hnω), hvv _ hnω]
    exact (mem_ordinalComparisonSet.mp
      (hxall _ (mem_range_of_kpair_mem ((hg n hnω _).mpr rfl)))).2
  have hsub : ⋂ˢ range v ⊆ v ‘ (succ n) :=
    sInter_subset_of_mem_of_nonempty (value_mem_range hv (ω_succ_closed hnω))
  exact mem_irrefl _ (hsub _ (he ▸ hlt))

/-- Every nonempty family of self-maps has a strict-comparison-minimal member.
No total order on raw functions is asserted. -/
theorem exists_ultrafilter_minimal_function {U κ H : V} (hAC : HasChoice V)
    (hκ : IsCardinal κ) (hω : (ω : V) ∈ κ)
    (hc : IsCardinalCompleteFilterOn U κ κ) (hH : H ⊆ κ ^ κ) (hne : IsNonempty H) :
    ∃ f ∈ H, ∀ g ∈ H, ordinalComparisonSet g f κ ∉ U := by
  by_contra hmin
  have hnext : ∀ f ∈ H, ∃ g ∈ H, ordinalComparisonSet g f κ ∈ U := by
    intro f hf
    by_contra hh
    apply hmin
    exact ⟨f, hf, fun g hg hgf ↦ hh ⟨g, hg, hgf⟩⟩
  obtain ⟨q, hq, hqs⟩ := hAC.select_definable_relation H H
    (fun f g ↦ ordinalComparisonSet g f κ ∈ U) (by definability) hnext
  obtain ⟨f, hf⟩ := hne
  obtain ⟨F, hF, _, hstep⟩ := exists_bounded_omega_iteration (fun f ↦ q ‘ f)
    (by definability) hf (fun g hg ↦ range_subset_of_mem_function hq _ (value_mem_range hq hg))
  apply no_ultrafilter_function_descent hAC hκ hω hc
    (mem_function_of_mem_function_of_subset hF hH)
  intro n hn
  rw [hstep n hn]
  exact hqs _ (range_subset_of_mem_function hF _ (value_mem_range hF hn))

end LO.FirstOrder.SetTheory
