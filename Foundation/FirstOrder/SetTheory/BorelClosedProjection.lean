module

public import Foundation.FirstOrder.SetTheory.CountableClosedProjectionFamilies
public import Foundation.FirstOrder.SetTheory.MetricBorelHierarchy

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Simultaneous induction is important: closed projections need not be
closed under complementation, but both a Borel set and its complement have
closed projection representations. -/
theorem IsMetricOn.borelSigma_closedProjections (hCC : HasCountableChoice V)
    {d X α A : V} (hd : IsMetricOn d X)
    (hSecond : IsSecondCountable (metricTopologicalSpace d X))
    (hα : IsOrdinal α) (hA : A ∈ borelSigma (metricTopologicalSpace d X) α) :
    IsClosedBaireProjection (metricTopologicalSpace d X) A ∧
      IsClosedBaireProjection (metricTopologicalSpace d X) (X \ A) := by
  let T := metricTopologicalSpace d X
  have hT := metricTopologicalSpace_isTopologicalSpace hd
  letI := isClosedBaireProjection_definable (V := V) T
  let P : V → Prop := fun α ↦ ∀ A ∈ borelSigma T α,
    IsClosedBaireProjection T A ∧ IsClosedBaireProjection T (X \ A)
  have hP : ℒₛₑₜ-predicate[V] P := by dsimp [P]; definability
  have hall : ∀ α : Ordinal V, P α.val := by
    apply transfinite_induction (P := P) hP
    intro α ih A hA
    by_cases hz : α.val = ∅
    · rw [hz, borelSigma_zero] at hA
      obtain ⟨H, hc, heq, hClosed⟩ := hd.open_eq_countable_union_closed hSecond hA
      refine ⟨?_, ?_⟩
      · rw [heq]
        exact isClosedBaireProjection_sUnion hCC hT hc
          (fun B hB ↦ (hClosed B hB).isClosedBaireProjection hT)
      · simpa only [space_metricTopologicalSpace] using
          (hT.sdiff_isClosed hA).isClosedBaireProjection hT
    · obtain ⟨_, K, hc, heq, hK⟩ := (mem_borelSigma_of_nonzero α.ordinal hz).mp hA
      have hBoth : ∀ B ∈ K, IsClosedBaireProjection T B ∧ IsClosedBaireProjection T (X \ B) := by
        intro B hB
        obtain ⟨β, hβ, hBβ⟩ := hK B hB
        obtain ⟨hBX, hComp⟩ := mem_borelPi.mp hBβ
        have hCompX : X \ B ∈ borelSigma T β := by
          simpa only [T, space_metricTopologicalSpace] using hComp
        have h := ih ⟨β, α.ordinal.of_mem hβ⟩ (Ordinal.lt_def.mpr hβ) _ hCompX
        have hBX' : B ⊆ X := by simpa only [T, space_metricTopologicalSpace] using hBX
        exact ⟨by simpa only [relativeComplement_involutive hBX'] using h.2, h.1⟩
      rw [heq]
      refine ⟨isClosedBaireProjection_sUnion hCC hT hc (fun B hB ↦ (hBoth B hB).1), ?_⟩
      simpa only [space_metricTopologicalSpace] using
        isClosedBaireProjection_complement_sUnion hCC hT hc (fun B hB ↦
          by simpa only [space_metricTopologicalSpace] using (hBoth B hB).2)
  exact hall ⟨α, hα⟩ A hA

/-- Every Borel subset of a second-countable metric space is the first
projection of a closed set in its product with Baire space. -/
theorem IsMetricOn.borel_isClosedBaireProjection (hCC : HasCountableChoice V)
    {d X A : V} (hd : IsMetricOn d X)
    (hSecond : IsSecondCountable (metricTopologicalSpace d X))
    (hA : A ∈ borelSets (metricTopologicalSpace d X)) :
    IsClosedBaireProjection (metricTopologicalSpace d X) A := by
  obtain ⟨α, hα, hAα⟩ :=
    ((metricTopologicalSpace_isTopologicalSpace hd).mem_borelSets_iff_exists_sigma hCC).mp hA
  exact (hd.borelSigma_closedProjections hCC hSecond
    ((hartogs_isOrdinal (ω : V)).of_mem hα) hAα).1

theorem IsPolishMetricOn.borel_isClosedBaireProjection (hCC : HasCountableChoice V)
    {d X A : V} (hd : IsPolishMetricOn d X)
    (hA : A ∈ borelSets (metricTopologicalSpace d X)) :
    IsClosedBaireProjection (metricTopologicalSpace d X) A :=
  hd.isMetricOn.borel_isClosedBaireProjection hCC hd.secondCountable hA

theorem IsPolishMetricSpace.borel_isClosedBaireProjection (hCC : HasCountableChoice V)
    {M A : V} (hM : IsPolishMetricSpace M)
    (hA : A ∈ borelSets (Metric.topologicalSpace M)) :
    IsClosedBaireProjection (Metric.topologicalSpace M) A :=
  IsPolishMetricOn.borel_isClosedBaireProjection hCC hM hA

end LO.FirstOrder.SetTheory
