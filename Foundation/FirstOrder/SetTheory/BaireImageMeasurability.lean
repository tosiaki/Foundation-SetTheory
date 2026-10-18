module

public import Foundation.FirstOrder.SetTheory.BaireImagePrefixClosures
public import Foundation.FirstOrder.SetTheory.BaireSchemeDropouts
public import Foundation.FirstOrder.SetTheory.OuterMeasureNullLevels
public import Foundation.FirstOrder.SetTheory.CountableChoiceSelection

@[expose] public section
namespace LO.FirstOrder.SetTheory
open Classical
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A prefix image has a measurable envelope inside its canonical closed
prefix image. Intersecting an envelope with that closure preserves its
minimality against measurable subsets of the excess. Countable choice
selects these envelopes only on the countable finite-prefix parameter set. -/
theorem IsContinuousMap.exists_measurable_prefix_envelope_scheme {f T ν : V}
    (hf : IsContinuousMap f (baireSpace : V) T) (hT : IsTopologicalSpace T)
    (hν : IsOuterMeasureOn ν (Topology.space T)) (hCC : HasCountableChoice V)
    (hClosedMeas : ∀ C, IsClosed T C → IsOuterMeasureMeasurable ν (Topology.space T) C)
    (hEnvelope : ∀ A ⊆ Topology.space T, ∃ U, A ⊆ U ∧
      IsOuterMeasureMeasurable ν (Topology.space T) U ∧
      ∀ D, IsOuterMeasureMeasurable ν (Topology.space T) D → D ⊆ U \ A → ν ‘ D = realZero) :
    ∃ G ∈ (℘ (Topology.space T)) ^ (denseSequencePrefixParameters : V),
      (∀ p ∈ (denseSequencePrefixParameters : V),
        IsOuterMeasureMeasurable ν (Topology.space T) (G ‘ p)) ∧
      (∀ p ∈ (denseSequencePrefixParameters : V), bairePrefixImage f p ⊆ G ‘ p) ∧
      (∀ p ∈ (denseSequencePrefixParameters : V),
        G ‘ p ⊆ closure T (bairePrefixImage f p)) ∧
      ∀ p ∈ (denseSequencePrefixParameters : V), ∀ D,
        IsOuterMeasureMeasurable ν (Topology.space T) D →
        D ⊆ (G ‘ p) \ bairePrefixImage f p → ν ‘ D = realZero := by
  let R : V → V → Prop := fun p U ↦ bairePrefixImage f p ⊆ U ∧
    U ⊆ closure T (bairePrefixImage f p) ∧
    ∀ D, IsOuterMeasureMeasurable ν (Topology.space T) D →
      D ⊆ U \ bairePrefixImage f p → ν ‘ D = realZero
  have hR : ℒₛₑₜ-relation[V] R := by
    dsimp [R]
    definability
  have hImageSpace p : bairePrefixImage f p ⊆ Topology.space T :=
    image_subset_of_mem_function hf.1
  obtain ⟨G, hGMeas, hChosen⟩ := hCC.select_definable_relation
    (Y := outerMeasureMeasurableSets ν (Topology.space T))
    denseSequencePrefixParameters_cardLE_omega R hR (by
      intro p _hp
      obtain ⟨U, hAU, hU, hMinimal⟩ := hEnvelope _ (hImageSpace p)
      refine ⟨U ∩ closure T (bairePrefixImage f p),
        mem_outerMeasureMeasurableSets.mpr
          (hU.inter hν (hClosedMeas _ hT.closure_isClosed)), ?_, ?_, ?_⟩
      · intro x hx
        exact mem_inter_iff.mpr ⟨hAU x hx,
          hT.subset_closure x (mem_inter_iff.mpr ⟨hx, hImageSpace p x hx⟩)⟩
      · exact fun _x hx ↦ (mem_inter_iff.mp hx).2
      · intro D hD hSub
        apply hMinimal D hD
        intro x hx
        obtain ⟨hxU, hxNot⟩ := mem_sdiff_iff.mp (hSub x hx)
        exact mem_sdiff_iff.mpr ⟨(mem_inter_iff.mp hxU).1, hxNot⟩)
  have hG : G ∈ (℘ (Topology.space T)) ^ (denseSequencePrefixParameters : V) :=
    mem_function_of_mem_function_of_subset hGMeas (fun U hU ↦
      mem_power_iff.mpr (mem_outerMeasureMeasurableSets.mp hU).1)
  exact ⟨G, hG,
    fun p hp ↦ mem_outerMeasureMeasurableSets.mp
      (range_subset_of_mem_function hGMeas _ (value_mem_range hGMeas hp)),
    fun p hp ↦ (hChosen p hp).1,
    fun p hp ↦ (hChosen p hp).2.1,
    fun p hp ↦ (hChosen p hp).2.2⟩


/-- A measurable scheme has measurable child unions and dropouts. The
child family is the definable natural-number family, not selected data. -/
theorem IsOuterMeasureOn.baireSchemeDropout_measurable {ν X G p : V}
    (hν : IsOuterMeasureOn ν X)
    (hG : G ∈ (℘ X) ^ (denseSequencePrefixParameters : V))
    (hMeas : ∀ q ∈ (denseSequencePrefixParameters : V), IsOuterMeasureMeasurable ν X (G ‘ q))
    (hp : p ∈ (denseSequencePrefixParameters : V)) :
    IsOuterMeasureMeasurable ν X (baireSchemeDropout X G p) := by
  obtain ⟨c, hc, hValue, hUnion⟩ := exists_baireSchemeChild_family hG hp
  have hUnionMeas : IsOuterMeasureMeasurable ν X (⋃ˢ range c) := by
    apply mem_outerMeasureMeasurableSets.mp
    apply hν.measurableSets_isSigmaAlgebra.2 (range c) ?_
      (range_cardLE_omega_of_mem_function_of_cardLE_omega (CardLE.refl (ω : V)) hc)
    intro C hC
    obtain ⟨k, hkC⟩ := mem_range_iff.mp hC
    have hk := (mem_of_mem_functions hc hkC).1
    rw [← value_eq_of_kpair_mem hc hkC, hValue k hk]
    exact mem_outerMeasureMeasurableSets.mpr (hMeas _ (baireSchemeChild_mem hp hk))
  rw [hUnion] at hUnionMeas
  exact mem_outerMeasureMeasurableSets.mp (hν.measurableSets_isAlgebra.diff_mem
    (mem_outerMeasureMeasurableSets.mpr (hMeas p hp))
    (mem_outerMeasureMeasurableSets.mpr hUnionMeas))

/-- A measurable countable-prefix scheme with outer-null dropouts has a
measurable Suslin operation. The deterministic branch theorem puts the
operation between the measurable root minus a countable null union and
the measurable root. No monotonicity of the scheme is assumed. -/
theorem IsOuterMeasureOn.measurable_suslin_of_null_dropouts {ν X G : V}
    (hν : IsOuterMeasureOn ν X)
    (hG : G ∈ (℘ X) ^ (denseSequencePrefixParameters : V))
    (hMeas : ∀ p ∈ (denseSequencePrefixParameters : V), IsOuterMeasureMeasurable ν X (G ‘ p))
    (hNull : ∀ p ∈ (denseSequencePrefixParameters : V), ν ‘ (baireSchemeDropout X G p) = realZero) :
    IsOuterMeasureMeasurable ν X (suslinOperation X G) := by
  obtain ⟨D, hD, hValue, hUnion⟩ := exists_baireSchemeDropout_family hG
  have hUnionNull : ν ‘ (⋃ˢ range D) = realZero := by
    apply hν.null_countable_sUnion (range_subset_of_mem_function hD)
      (range_cardLE_omega_of_mem_function_of_cardLE_omega denseSequencePrefixParameters_cardLE_omega hD)
    intro C hC
    obtain ⟨p, hpC⟩ := mem_range_iff.mp hC
    have hp := (mem_of_mem_functions hD hpC).1
    rw [← value_eq_of_kpair_mem hD hpC, hValue p hp]
    exact hNull p hp
  have hNNull : ν ‘ (baireSchemeDropoutUnion X G) = realZero := by
    rwa [hUnion] at hUnionNull
  have hNX : baireSchemeDropoutUnion X G ⊆ X := sep_subset
  have hRoot := hMeas _ baireSchemeRoot_mem
  have hNMeas := hν.measurable_of_value_zero hNX hNNull
  have hLowerMeas : IsOuterMeasureMeasurable ν X
      ((G ‘ (baireSchemeRoot : V)) \ baireSchemeDropoutUnion X G) :=
    mem_outerMeasureMeasurableSets.mp (hν.measurableSets_isAlgebra.diff_mem
      (mem_outerMeasureMeasurableSets.mpr hRoot)
      (mem_outerMeasureMeasurableSets.mpr hNMeas))
  have hBelow : (G ‘ (baireSchemeRoot : V)) \ baireSchemeDropoutUnion X G ⊆ suslinOperation X G := by
    intro x hx
    obtain ⟨hxRoot, hxNot⟩ := mem_sdiff_iff.mp hx
    by_contra hxNotSuslin
    exact hxNot (baireScheme_root_sdiff_suslin_subset_dropouts hG x
      (mem_sdiff_iff.mpr ⟨hxRoot, hxNotSuslin⟩))
  have hAbove : suslinOperation X G ⊆ G ‘ (baireSchemeRoot : V) := by
    intro x hx
    obtain ⟨_, c, _, hAlong⟩ := mem_sep_iff.mp hx
    have hZero : c ↾ (0 : V) = ∅ := by
      ext z
      simp only [mem_restrict_iff, zero_def, not_mem_empty, false_and, exists_false, and_false]
    simpa only [baireSchemeRoot, hZero] using hAlong 0 zero_mem_ω
  apply hν.measurable_of_null_sandwich hLowerMeas hRoot.1 hBelow hAbove
  apply hν.value_zero_of_subset_null hNX ?_ hNNull
  intro x hx
  obtain ⟨hxRoot, hxNotLower⟩ := mem_sdiff_iff.mp hx
  by_contra hxNotN
  exact hxNotLower (mem_sdiff_iff.mpr ⟨hxRoot, hxNotN⟩)

/-- Continuous Baire-space images are measurable for any outer measure
whose closed sets are measurable and whose arbitrary carrier subsets admit
measurable envelopes. Countable choice is used only for the prefix
envelopes; neither full choice nor dependent choice is assumed. -/
theorem IsContinuousMap.measurable_range_of_measurable_envelopes {f T ν : V}
    (hf : IsContinuousMap f (baireSpace : V) T)
    (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T)
    (hν : IsOuterMeasureOn ν (Topology.space T)) (hCC : HasCountableChoice V)
    (hClosedMeas : ∀ C, IsClosed T C → IsOuterMeasureMeasurable ν (Topology.space T) C)
    (hEnvelope : ∀ A ⊆ Topology.space T, ∃ U, A ⊆ U ∧
      IsOuterMeasureMeasurable ν (Topology.space T) U ∧
      ∀ D, IsOuterMeasureMeasurable ν (Topology.space T) D → D ⊆ U \ A → ν ‘ D = realZero) :
    IsOuterMeasureMeasurable ν (Topology.space T) (range f) := by
  obtain ⟨G, hG, hMeas, hLower, hUpper, hMinimal⟩ :=
    hf.exists_measurable_prefix_envelope_scheme hT hν hCC hClosedMeas hEnvelope
  have hFun : f ∈ (Topology.space T) ^ ((ω : V) ^ (ω : V)) := by
    simpa only [baireSpace_carrier_eq] using hf.1
  have hNull : ∀ p ∈ (denseSequencePrefixParameters : V),
      ν ‘ (baireSchemeDropout (Topology.space T) G p) = realZero := by
    intro p hp
    apply hMinimal p hp _ (hν.baireSchemeDropout_measurable hG hMeas hp)
    intro x hx
    obtain ⟨hxG, hxNotChild⟩ := mem_sdiff_iff.mp hx
    exact mem_sdiff_iff.mpr ⟨hxG, fun hxImage ↦
      hxNotChild (bairePrefixImage_subset_childUnion hFun hp hLower x hxImage)⟩
  have hMeasSuslin := hν.measurable_suslin_of_null_dropouts hG hMeas hNull
  have hEq := hf.suslinOperation_eq_range_of_prefix_images hT hHaus hG hLower hUpper
  exact hEq ▸ hMeasSuslin

end LO.FirstOrder.SetTheory
