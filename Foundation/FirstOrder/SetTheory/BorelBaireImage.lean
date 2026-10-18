module

public import Foundation.FirstOrder.SetTheory.BorelClosedProjection
public import Foundation.FirstOrder.SetTheory.BaireProductParameterization
public import Foundation.FirstOrder.SetTheory.PolishBaireSurjection

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A nonempty closed Baire projection in a Polish space is a continuous
Baire image. Pulling the closed relation back to Baire space avoids making
any choice of a point in its vertical sections. -/
theorem IsPolishMetricOn.closedProjection_exists_continuous_baireMap {d X A : V}
    (hd : IsPolishMetricOn d X) (hA : IsClosedBaireProjection (metricTopologicalSpace d X) A)
    (hNe : IsNonempty A) :
    ∃ J, IsContinuousMap J (baireSpace : V) (metricTopologicalSpace d X) ∧ range J = A := by
  let T := metricTopologicalSpace d X
  let N := Topology.space (baireSpace : V)
  obtain ⟨a, ha⟩ := hNe
  have haX : a ∈ X := by simpa only [space_metricTopologicalSpace] using hA.subset_space a ha
  obtain ⟨f, hf, hfRange⟩ := hd.exists_continuous_baire_surjection ⟨a, haX⟩
  obtain ⟨L, M, hL, hM, hGRange⟩ := hf.exists_baire_product_parameterization
    (by simpa only [space_metricTopologicalSpace] using hfRange)
  let G := binaryPairMap N (Topology.space T) N L M
  have hG : IsContinuousMap G (baireSpace : V) (binaryProductSpace T (baireSpace : V)) :=
    hL.pair_continuous hM baireSpace_isTopologicalSpace
  obtain ⟨C, hC, hCA⟩ := hA
  let E := filterPreimage G N C
  have hE : IsClosed (baireSpace : V) E := hG.closed_preimage hC
  have hENe : IsNonempty E := by
    have haP : a ∈ firstProjection C (Topology.space T) N := by rwa [hCA]
    obtain ⟨_, y, hy, hayC⟩ := mem_firstProjection.mp haP
    have hayR : ⟨a, y⟩ₖ ∈ range G := by
      rw [hGRange]
      exact kpair_mem_iff.mpr ⟨by simpa only [space_metricTopologicalSpace] using haX, hy⟩
    obtain ⟨u, hu⟩ := mem_range_iff.mp hayR
    exact ⟨u, mem_filterPreimage.mpr ⟨(mem_of_mem_functions hG.1 hu).1,
      by simpa only [value_eq_of_kpair_mem hG.1 hu] using hayC⟩⟩
  have hEMetric : IsClosed (Metric.topologicalSpace (baireMetricSpace : V)) E := by
    simpa only [baireMetricSpace_topologicalSpace_eq] using hE
  obtain ⟨H, hHMetric, hHRange⟩ :=
    baireMetricSpace_isPolishMetricSpace.exists_continuous_baireMap_closed hEMetric hENe
  have hH : IsContinuousMap H (baireSpace : V) baireSpace := by
    simpa only [baireMetricSpace_topologicalSpace_eq] using hHMetric
  let J := compose H L
  have hJ : IsContinuousMap J (baireSpace : V) T := hH.comp hL
  refine ⟨J, hJ, subset_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨c, hcx⟩ := mem_range_iff.mp hx
    have hc := (mem_of_mem_functions hJ.1 hcx).1
    have hu : H ‘ c ∈ E := by rw [← hHRange]; exact value_mem_range hH.1 hc
    obtain ⟨huN, huC⟩ := mem_filterPreimage.mp hu
    have hJx : L ‘ (H ‘ c) = x := by
      rw [← value_compose_eq hH.1 hL.1 hc]
      exact value_eq_of_kpair_mem hJ.1 hcx
    rw [binaryPairMap_value hL.1 hM.1 huN, hJx] at huC
    rw [← hCA]
    exact mem_firstProjection.mpr ⟨(mem_of_mem_functions hJ.1 hcx).2,
      M ‘ (H ‘ c), range_subset_of_mem_function hM.1 _ (value_mem_range hM.1 huN), huC⟩
  · intro x hx
    have hxP : x ∈ firstProjection C (Topology.space T) N := by rwa [hCA]
    obtain ⟨hxT, y, hy, hxyC⟩ := mem_firstProjection.mp hxP
    have hxyR : ⟨x, y⟩ₖ ∈ range G := by rw [hGRange]; exact kpair_mem_iff.mpr ⟨hxT, hy⟩
    obtain ⟨u, hu⟩ := mem_range_iff.mp hxyR
    have huN := (mem_of_mem_functions hG.1 hu).1
    have hGu := value_eq_of_kpair_mem hG.1 hu
    have huE : u ∈ E := mem_filterPreimage.mpr ⟨huN, by rwa [hGu]⟩
    have huR : u ∈ range H := by rwa [hHRange]
    obtain ⟨c, hcu⟩ := mem_range_iff.mp huR
    have hc := (mem_of_mem_functions hH.1 hcu).1
    have hLu : L ‘ u = x := by
      rw [binaryPairMap_value hL.1 hM.1 huN] at hGu
      exact (kpair_inj hGu).1
    have hJc : J ‘ c = x := by
      rw [value_compose_eq hH.1 hL.1 hc, value_eq_of_kpair_mem hH.1 hcu, hLu]
    rw [← hJc]
    exact value_mem_range hJ.1 hc

/-- The closed-projection and continuous-image characterizations agree for
nonempty sets in a Polish space, already in ZF. -/
theorem IsPolishMetricOn.closedProjection_iff_baireImage {d X A : V}
    (hd : IsPolishMetricOn d X) (hNe : IsNonempty A) :
    IsClosedBaireProjection (metricTopologicalSpace d X) A ↔
      ∃ F, IsContinuousMap F (baireSpace : V) (metricTopologicalSpace d X) ∧ range F = A := by
  constructor
  · intro hA; exact hd.closedProjection_exists_continuous_baireMap hA hNe
  · rintro ⟨F, hF, rfl⟩
    exact hF.range_isClosedBaireProjection (metricTopologicalSpace_isTopologicalSpace hd.isMetricOn)
      (metricTopologicalSpace_isHausdorff hd.isMetricOn)

/-- Under countable choice, every nonempty Borel subset of a Polish space
is a continuous image of Baire space. -/
theorem IsPolishMetricOn.borel_exists_continuous_baireMap (hCC : HasCountableChoice V)
    {d X A : V} (hd : IsPolishMetricOn d X)
    (hA : A ∈ borelSets (metricTopologicalSpace d X)) (hNe : IsNonempty A) :
    ∃ F, IsContinuousMap F (baireSpace : V) (metricTopologicalSpace d X) ∧ range F = A :=
  hd.closedProjection_exists_continuous_baireMap (hd.borel_isClosedBaireProjection hCC hA) hNe

theorem IsPolishMetricSpace.borel_exists_continuous_baireMap (hCC : HasCountableChoice V)
    {M A : V} (hM : IsPolishMetricSpace M)
    (hA : A ∈ borelSets (Metric.topologicalSpace M)) (hNe : IsNonempty A) :
    ∃ F, IsContinuousMap F (baireSpace : V) (Metric.topologicalSpace M) ∧ range F = A :=
  IsPolishMetricOn.borel_exists_continuous_baireMap hCC hM hA hNe

theorem IsPolishMetricSpace.closedProjection_iff_baireImage {M A : V}
    (hM : IsPolishMetricSpace M) (hNe : IsNonempty A) :
    IsClosedBaireProjection (Metric.topologicalSpace M) A ↔
      ∃ F, IsContinuousMap F (baireSpace : V) (Metric.topologicalSpace M) ∧ range F = A :=
  IsPolishMetricOn.closedProjection_iff_baireImage hM hNe

end LO.FirstOrder.SetTheory
