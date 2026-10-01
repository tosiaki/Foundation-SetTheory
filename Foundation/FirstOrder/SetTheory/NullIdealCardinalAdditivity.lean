module

public import Foundation.FirstOrder.SetTheory.CardinalAdditiveMeasure
public import Foundation.FirstOrder.SetTheory.CountableMeasureSubfamily
public import Foundation.FirstOrder.SetTheory.MeasurePositiveSupport
public import Foundation.FirstOrder.SetTheory.LeastProbabilityMeasure
public import Foundation.FirstOrder.SetTheory.ProbabilityMeasureUncountable

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- For full-power-set finite measures, completeness of the null ideal gives
cardinal additivity. Small index sets are already well-orderable, so no
object-level choice is required. -/
theorem IsMeasureOn.cardinalAdditive_of_nullIdeal_complete {μ X κ : V}
    (h : IsMeasureOn μ (℘ X) X) (hκ : IsCardinal κ)
    (hc : IsCardinalCompleteIdealOn (measureNullIdeal μ X) X κ) :
    IsCardinalAdditiveMeasureOn μ (℘ X) X κ := by
  refine ⟨h, ?_⟩
  intro I hsmall f hf hd
  let A := ⋃ˢ (range f)
  let P := measurePositiveSupport μ f I
  let N := I \ P
  let C := ⋃ˢ (f “ P)
  have hPI : P ⊆ I := fun i hi ↦ (mem_measurePositiveSupport.mp hi).1
  have hNI : N ⊆ I := fun i hi ↦ (mem_sdiff_iff.mp hi).1
  have hAX : A ⊆ X := by
    intro x hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
    exact mem_power_iff.mp (range_subset_of_mem_function hf D hD) x hxD
  have himg (J : V) : ⋃ˢ (f “ J) ⊆ A := by
    intro x hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
    obtain ⟨i, _, hiD⟩ := mem_image_iff.mp hD
    exact mem_sUnion_iff.mpr ⟨D, mem_range_iff.mpr ⟨i, hiD⟩, hxD⟩
  have hCA : C ⊆ A := himg P
  have hCX : C ⊆ X := subset_trans hCA hAX
  obtain ⟨a, ha, hgraph⟩ := graph_exists_mem_function_of_definableFunction I reals
    (fun i ↦ μ ‘ (f ‘ i)) (by definability) (by
      intro i hi
      exact range_subset_of_mem_function h.2.1 _ (value_mem_range h.2.1
        (range_subset_of_mem_function hf _ (value_mem_range hf hi))))
  have hav (i : V) (hi : i ∈ I) : a ‘ i = μ ‘ (f ‘ i) :=
    value_eq_of_kpair_mem ha ((hgraph i hi _).mpr rfl)
  obtain ⟨s, hs⟩ := h.exists_indexedRealSum hf ha hav hd
  have hCsum : realLE (μ ‘ C) s := h.countable_subfamily_le_sum hf hav hd hs hPI
    (h.positiveSupport_countable hf hd hκ.1 hsmall.1)
  have hNle : N ≤# I := cardLE_of_subset hNI
  obtain ⟨R, hR⟩ := isWellOrderable_of_cardLE_ordinal hκ.1 (hNle.trans hsmall.1)
  have hfn := restrict_mem_function_of_subset hf hNI
  have hHle : (f “ N) ≤# N := hR.cardLE_of_surjective (mem_function_range_of_mem_function hfn) rfl
  have hHsmall : (f “ N) <# κ := ⟨hHle.trans (hNle.trans hsmall.1),
    fun hh ↦ hsmall.2 (hh.trans (hHle.trans hNle))⟩
  have hHnull : (f “ N) ⊆ measureNullIdeal μ X := by
    intro D hD
    obtain ⟨i, hi, hiD⟩ := mem_image_iff.mp hD
    obtain ⟨hiI, hiP⟩ := mem_sdiff_iff.mp hi
    have hDval := value_eq_of_kpair_mem hf hiD
    refine mem_measureNullIdeal.mpr ⟨mem_power_iff.mp (mem_of_mem_functions hf hiD).2, ?_⟩
    by_contra hz
    exact hiP (mem_measurePositiveSupport.mpr ⟨hiI, hDval.symm ▸ hz⟩)
  have hzero : μ ‘ (⋃ˢ (f “ N)) = realZero :=
    (mem_measureNullIdeal.mp (hc.2 _ hHnull hHsmall)).2
  have hdiff : A \ C ⊆ ⋃ˢ (f “ N) := by
    intro x hx
    obtain ⟨hxA, hxC⟩ := mem_sdiff_iff.mp hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hxA
    obtain ⟨i, hiD⟩ := mem_range_iff.mp hD
    have hiI := (mem_of_mem_functions hf hiD).1
    have hiN : i ∈ N := mem_sdiff_iff.mpr ⟨hiI, fun hiP ↦ hxC
      (mem_sUnion_iff.mpr ⟨D, mem_image_iff.mpr ⟨i, hiP, hiD⟩, hxD⟩)⟩
    exact mem_sUnion_iff.mpr ⟨D, mem_image_iff.mpr ⟨i, hiN, hiD⟩, hxD⟩
  have hdiff0 := h.null_of_subset (mem_power_iff.mpr (subset_trans (himg N) hAX))
    (mem_power_iff.mpr (fun x hx ↦ hAX x (mem_sdiff_iff.mp hx).1)) hdiff hzero
  have hmass : μ ‘ C = μ ‘ A := by
    have hh := (h.conull_iff_full_inter hAX).mp hdiff0
    have hi : C ∩ A = C := by
      apply mem_ext_iff.mpr
      intro x
      exact ⟨fun hx ↦ (mem_inter_iff.mp hx).1, fun hx ↦ mem_inter_iff.mpr ⟨hx, hCA x hx⟩⟩
    simpa only [hi] using hh
  have hsumA : realLE s (μ ‘ A) := by
    apply hs.2.2
    refine ⟨range_subset_of_mem_function h.2.1 _ (value_mem_range h.2.1 (mem_power_iff.mpr hAX)), ?_⟩
    intro r hr
    exact h.finiteIndexedSubsum_le hf hav hd hAX
      (fun i hi x hx ↦ mem_sUnion_iff.mpr ⟨f ‘ i, value_mem_range hf hi, hx⟩)
      (mem_finiteRealSubsums.mp hr).2
  have heq : s = μ ‘ A := realLE_antisymm hsumA (hmass ▸ hCsum)
  exact ⟨mem_power_iff.mpr hAX, a, ha, hav, heq ▸ hs⟩

theorem IsProbabilityMeasureOn.cardinalAdditive_iff_nullIdeal_complete {μ X κ : V}
    (hp : IsProbabilityMeasureOn μ (℘ X) X) (hκ : IsCardinal κ) :
    IsCardinalAdditiveMeasureOn μ (℘ X) X κ ↔
      IsCardinalCompleteIdealOn (measureNullIdeal μ X) X κ := by
  constructor
  · intro h
    exact h.nullIdeal_cardinalComplete hκ (fun hz ↦ realOne_ne_realZero (hp.2.symm.trans hz))
  · exact hp.1.cardinalAdditive_of_nullIdeal_complete hκ

theorem IsLeastProbabilityMeasureCardinal.cardinalAdditive {κ μ : V}
    (hκ : IsLeastProbabilityMeasureCardinal κ) (hp : IsProbabilityMeasureOn μ (℘ κ) κ) :
    IsCardinalAdditiveMeasureOn μ (℘ κ) κ κ :=
  hp.1.cardinalAdditive_of_nullIdeal_complete hκ.1 (hκ.nullIdeal_cardinalComplete hp)

/-- The least cardinal supporting a singleton-null probability measure is
real-valued measurable, conditionally on its existence, in ZF. -/
theorem IsLeastProbabilityMeasureCardinal.isRealValuedMeasurable {κ : V}
    (hκ : IsLeastProbabilityMeasureCardinal κ) : IsRealValuedMeasurableCardinal κ := by
  obtain ⟨μ, hp, hn⟩ := hκ.2.1
  exact ⟨hκ.1, hκ.uncountable, μ, hp, hn, hκ.cardinalAdditive hp⟩

end LO.FirstOrder.SetTheory
