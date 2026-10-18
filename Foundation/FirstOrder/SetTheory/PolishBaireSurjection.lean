module

public import Foundation.FirstOrder.SetTheory.MetricBaireCover
public import Foundation.FirstOrder.SetTheory.BaireSchemeSurjectivity

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Every nonempty closed subset of a Polish metric space is a continuous
Baire image. Countable basis codes make the entire construction choice-free. -/
theorem IsPolishMetricOn.exists_continuous_baireMap_closed {d X A : V}
    (hd : IsPolishMetricOn d X) (hA : IsClosed (metricTopologicalSpace d X) A)
    (hNe : IsNonempty A) :
    ∃ F, IsContinuousMap F (baireSpace : V) (metricTopologicalSpace d X) ∧ range F = A := by
  let T := metricTopologicalSpace d X
  let H := perfectActiveBasis A (Topology.topology T)
  have hT := metricTopologicalSpace_isTopologicalSpace hd.isMetricOn
  obtain ⟨B, ⟨e, he, hei⟩, hB⟩ := hd.secondCountable.exists_countable_basis
  obtain ⟨D, ⟨k, hk, hki⟩, hDense⟩ := hd.separable.exists_countable_dense
  have hH : ∀ W ∈ H, W ⊆ X ∧ IsNonempty (W ∩ A) := by
    intro W hW
    obtain ⟨hWopen, hMeet⟩ := mem_perfectActiveBasis.mp hW
    exact ⟨by simpa only [space_metricTopologicalSpace] using hT.member_subset_space hWopen, hMeet⟩
  have hU : X ∈ H := by
    apply mem_perfectActiveBasis.mpr
    refine ⟨by simpa only [space_metricTopologicalSpace] using hT.space_mem_topology, ?_⟩
    obtain ⟨a, ha⟩ := hNe
    exact ⟨a, mem_inter_iff.mpr ⟨by simpa only [space_metricTopologicalSpace] using hA.1 a ha, ha⟩⟩
  obtain ⟨g, hg, hSelect⟩ := exists_densePointSelector hT hDense hk hki (H := H) (by
    intro W hW
    obtain ⟨hWopen, x, hx⟩ := mem_perfectActiveBasis.mp hW
    exact ⟨hWopen, x, (mem_inter_iff.mp hx).1⟩)
  obtain ⟨ε, hPositive, hScale⟩ := exists_positive_shrinking_scale (V := V)
  obtain ⟨f, hf, hCover⟩ := exists_metricBaireCoverSelector (A := A) hd.isMetricOn hB he hei hPositive
  have hD : D ⊆ X := by simpa only [space_metricTopologicalSpace] using hDense.subset_space
  obtain ⟨F, hF, hFA, hPoints⟩ := exists_baireSchemeLimitMap hd.complete hA hU hH hD hg hSelect hf hScale
  have hFun : F ∈ X ^ ((ω : V) ^ (ω : V)) := by
    simpa only [baireSpace_carrier_eq, space_metricTopologicalSpace] using hF.1
  refine ⟨F, hF, subset_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨c, hcx⟩ := mem_range_iff.mp hx
    have hc := (mem_of_mem_functions hFun hcx).1
    simpa only [value_eq_of_kpair_mem hFun hcx] using hFA c hc
  · intro x hx
    have hxX : x ∈ X := by simpa only [space_metricTopologicalSpace] using hA.1 x hx
    obtain ⟨c, hc, hThrough⟩ := exists_baireSchemeBranch_through hU hxX
      (fun n hn W hW k hk ↦ (hf n hn W hW k hk).1)
      (fun n hn W hW hxW ↦ hCover n hn W hW x (mem_inter_iff.mpr ⟨hxW, hx⟩))
    have hUnique := existsUnique_baireSchemePoint hd.complete hA hU hc hH hD hg hSelect hf hScale
    have hxC : ∀ n ∈ (ω : V), x ∈ closure T (baireSchemeNode f X c n) := by
      intro n hn
      apply hT.subset_closure
      exact mem_inter_iff.mpr ⟨hThrough n hn, by simpa only [space_metricTopologicalSpace] using hxX⟩
    have hEq : F ‘ c = x := hUnique.unique ⟨hFA c hc, hPoints c hc⟩ ⟨hx, hxC⟩
    rw [← hEq]
    exact value_mem_range hFun hc

/-- Every nonempty Polish metric space is a continuous surjective image of
Baire space, in ZF. -/
theorem IsPolishMetricOn.exists_continuous_baire_surjection {d X : V}
    (hd : IsPolishMetricOn d X) (hNe : IsNonempty X) :
    ∃ F, IsContinuousMap F (baireSpace : V) (metricTopologicalSpace d X) ∧ range F = X := by
  have hT := metricTopologicalSpace_isTopologicalSpace hd.isMetricOn
  apply hd.exists_continuous_baireMap_closed (A := X) ?_ hNe
  refine ⟨by simp only [space_metricTopologicalSpace, subset_refl], ?_⟩
  have heq : X \ X = (∅ : V) := by ext x; simp [mem_sdiff_iff]
  simpa only [space_metricTopologicalSpace, heq] using hT.empty_mem_topology

theorem IsPolishMetricSpace.exists_continuous_baire_surjection {M : V}
    (hM : IsPolishMetricSpace M) (hNe : IsNonempty (Metric.space M)) :
    ∃ F, IsContinuousMap F (baireSpace : V) (Metric.topologicalSpace M) ∧
      range F = Metric.space M :=
  IsPolishMetricOn.exists_continuous_baire_surjection hM hNe

theorem IsPolishMetricSpace.exists_continuous_baireMap_closed {M A : V}
    (hM : IsPolishMetricSpace M) (hA : IsClosed (Metric.topologicalSpace M) A)
    (hNe : IsNonempty A) :
    ∃ F, IsContinuousMap F (baireSpace : V) (Metric.topologicalSpace M) ∧ range F = A :=
  IsPolishMetricOn.exists_continuous_baireMap_closed hM hA hNe

end LO.FirstOrder.SetTheory
