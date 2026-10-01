module

public import Foundation.FirstOrder.SetTheory.PositiveSummableBudget
public import Foundation.FirstOrder.SetTheory.MeasureCoordinateCutoffs
public import Foundation.FirstOrder.SetTheory.DominatingScaleMeasure

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A positive finite measure gives positive mass to a pointwise-bounded
subfamily of any internally indexed family of natural-valued sequences. -/
theorem IsMeasureOn.exists_positive_bounded_subfamily {μ X F : V}
    (h : IsMeasureOn μ (℘ X) X) (hpos : μ ‘ X ≠ realZero)
    (hF : F ∈ ((ω : V) ^ (ω : V)) ^ X) (hAC : HasChoice V) :
    ∃ g ∈ (ω : V) ^ (ω : V), μ ‘ (scaleBoundedIndices F X g) ≠ realZero := by
  have htotal := (h.positive_iff_ne_zero (mem_power_iff.mpr (subset_refl X))).mpr hpos
  obtain ⟨a, _, s, hsum, hlt, ha⟩ := hAC.exists_positive_summable_budget htotal
  obtain ⟨g, hg, hcuts⟩ := h.exists_coordinate_cutoffs hF ha hAC
  obtain ⟨e, he, hgraph⟩ := graph_exists_mem_function_of_definableFunction (ω : V) (℘ X)
    (fun n ↦ natCoordinateTail F X n (g ‘ n)) (by definability)
    (fun _ _ ↦ mem_power_iff.mpr (fun _ hx ↦ (mem_natCoordinateTail.mp hx).1))
  have hev (n : V) (hn : n ∈ (ω : V)) : e ‘ n = natCoordinateTail F X n (g ‘ n) :=
    value_eq_of_kpair_mem he ((hgraph n hn _).mpr rfl)
  have hpositive : μ ‘ (X \ ⋃ˢ (range e)) ≠ realZero :=
    h.positive_outside_summable_union he hsum (by
      intro n hn
      rw [hev n hn]
      exact realLE_of_realLT (hcuts n hn)) hlt
  refine ⟨g, hg, ?_⟩
  intro hzero
  apply hpositive
  apply h.null_of_subset
    (mem_power_iff.mpr (show scaleBoundedIndices F X g ⊆ X from
      fun _ hx ↦ (mem_scaleBoundedIndices.mp hx).1))
    (mem_power_iff.mpr (show X \ ⋃ˢ (range e) ⊆ X from fun _ hx ↦ (mem_sdiff_iff.mp hx).1))
    ?_ hzero
  intro x hx
  obtain ⟨hxX, hxout⟩ := mem_sdiff_iff.mp hx
  apply mem_scaleBoundedIndices.mpr
  refine ⟨hxX, ?_⟩
  intro n hn
  have hmem : (F ‘ x) ‘ n ∈ g ‘ n := by
    classical
    by_contra hh
    have htail := mem_natCoordinateTail.mpr ⟨hxX, hh⟩
    exact hxout (mem_sUnion_iff.mpr ⟨e ‘ n, value_mem_range he hn, (hev n hn).symm ▸ htail⟩)
  have hgn := range_subset_of_mem_function hg _ (value_mem_range hg hn)
  exact (IsOrdinal.ω.of_mem hgn).transitive _ hmem

theorem IsNatDominatingScale.not_realValuedMeasurable {F κ : V}
    (h : IsNatDominatingScale F κ) (hAC : HasChoice V) :
    ¬ IsRealValuedMeasurableCardinal κ := by
  intro hm
  obtain ⟨μ, hp, hn, hc⟩ := hm.2.2
  have hpos : μ ‘ κ ≠ realZero := by rw [hp.2]; exact realOne_ne_realZero
  obtain ⟨g, hg, hpositive⟩ := hp.1.exists_positive_bounded_subfamily hpos h.1 hAC
  exact hpositive (h.bounded_indices_measure_zero hm.1 (hm.1.1.transitive _ hm.2.1) hp hn hc hg hAC)

end LO.FirstOrder.SetTheory
