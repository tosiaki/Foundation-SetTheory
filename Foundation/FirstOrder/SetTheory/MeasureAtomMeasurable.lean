module

public import Foundation.FirstOrder.SetTheory.MeasureAtoms
public import Foundation.FirstOrder.SetTheory.NullIdealCardinalAdditivity
public import Foundation.FirstOrder.SetTheory.MeasurableCardinal

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsMeasureOn.conullFilter_cardinalComplete {μ X A κ : V}
    (h : IsMeasureOn μ (℘ X) X) (hA : A ⊆ X) (hpos : μ ‘ A ≠ realZero)
    (hκ : IsCardinal κ) (hc : IsCardinalCompleteIdealOn (measureNullIdeal μ X) X κ) :
    IsCardinalCompleteFilterOn (measureConullFilter μ X A) X κ := by
  refine ⟨(h.conullFilter_sigmaComplete hA hpos).1, ?_⟩
  intro H hH hsmall
  obtain ⟨R, hR⟩ := isWellOrderable_of_cardLE_ordinal hκ.1 hsmall.1
  obtain ⟨f, hf, hg⟩ := graph_exists_mem_function_of_definableFunction H (measureNullIdeal μ X)
    (fun C ↦ A \ C) (by definability) (by
      intro C hC
      exact mem_measureNullIdeal.mpr ⟨fun x hx ↦ hA x (mem_sdiff_iff.mp hx).1,
        (mem_measureConullFilter.mp (hH C hC)).2⟩)
  have hv (C : V) (hC : C ∈ H) : f ‘ C = A \ C :=
    value_eq_of_kpair_mem hf ((hg C hC _).mpr rfl)
  have hrle := hR.cardLE_of_surjective (mem_function_range_of_mem_function hf) rfl
  have hrsmall : range f <# κ := ⟨hrle.trans hsmall.1, fun hh ↦ hsmall.2 (hh.trans hrle)⟩
  have hu : ⋃ˢ (range f) = A \ intersectionWithin X H := by
    apply mem_ext_iff.mpr
    intro x
    constructor
    · intro hx
      obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
      obtain ⟨C, hCD⟩ := mem_range_iff.mp hD
      have hC := (mem_of_mem_functions hf hCD).1
      rw [← value_eq_of_kpair_mem hf hCD, hv C hC] at hxD
      obtain ⟨hxA, hxC⟩ := mem_sdiff_iff.mp hxD
      exact mem_sdiff_iff.mpr ⟨hxA, fun hh ↦ hxC ((mem_intersectionWithin.mp hh).2 C hC)⟩
    · intro hx
      obtain ⟨hxA, hxI⟩ := mem_sdiff_iff.mp hx
      have hn : ¬ ∀ C ∈ H, x ∈ C := fun hh ↦ hxI (mem_intersectionWithin.mpr ⟨hA x hxA, hh⟩)
      push_neg at hn
      obtain ⟨C, hC, hxC⟩ := hn
      refine mem_sUnion_iff.mpr ⟨f ‘ C, value_mem_range hf hC, ?_⟩
      rw [hv C hC]
      exact mem_sdiff_iff.mpr ⟨hxA, hxC⟩
  apply mem_measureConullFilter.mpr
  refine ⟨fun x hx ↦ (mem_intersectionWithin.mp hx).1, ?_⟩
  rw [← hu]
  exact (mem_measureNullIdeal.mp (hc.2 _ (range_subset_of_mem_function hf) hrsmall)).2

/-- A measure atom in a singleton-null kappa-additive probability space on
kappa gives a nonprincipal kappa-complete ultrafilter on kappa. -/
theorem IsCardinalAdditiveMeasureOn.measurable_of_atom {μ κ A : V}
    (h : IsCardinalAdditiveMeasureOn μ (℘ κ) κ κ) (hκ : IsCardinal κ)
    (hω : (ω : V) ∈ κ) (hn : IsNontrivialMeasureOn μ (℘ κ) κ)
    (ha : IsMeasureAtom μ (℘ κ) A) : IsMeasurableCardinal κ := by
  have hA := mem_power_iff.mp ha.1
  obtain ⟨hU, _⟩ := h.1.atom_conull_ultrafilter ha
  have htop : μ ‘ κ ≠ realZero := fun hz ↦ ha.2.1 (h.1.eq_zero_of_total_eq_zero hz ha.1)
  refine ⟨hκ, hω, measureConullFilter μ κ A, hU, ?_,
    h.1.conullFilter_cardinalComplete hA ha.2.1 hκ (h.nullIdeal_cardinalComplete hκ htop)⟩
  intro hpr
  obtain ⟨x, hx, hsing⟩ := hU.isPrincipal_iff_singleton_mem.mp hpr
  have hfull := (h.1.conull_iff_full_inter hA).mp (mem_measureConullFilter.mp hsing).2
  have hzero := h.1.null_of_subset (hn.2 x hx).1
    (mem_power_iff.mpr (fun y hy ↦ hA y (mem_inter_iff.mp hy).2))
    (fun y hy ↦ (mem_inter_iff.mp hy).1) (hn.2 x hx).2
  exact ha.2.1 (hfull.symm.trans hzero)

/-- The atomic case of the real-valued measurable dichotomy is already
measurable; only an atomless witness remains for the continuum reduction. -/
theorem IsRealValuedMeasurableCardinal.measurable_or_atomless {κ : V}
    (hκ : IsRealValuedMeasurableCardinal κ) :
    IsMeasurableCardinal κ ∨ ∃ μ,
      IsProbabilityMeasureOn μ (℘ κ) κ ∧ IsNontrivialMeasureOn μ (℘ κ) κ ∧
      IsCardinalAdditiveMeasureOn μ (℘ κ) κ κ ∧ IsAtomlessMeasureOn μ (℘ κ) κ := by
  classical
  obtain ⟨μ, hp, hn, hc⟩ := hκ.2.2
  by_cases ha : ∃ A, IsMeasureAtom μ (℘ κ) A
  · obtain ⟨A, hA⟩ := ha
    exact Or.inl (hc.measurable_of_atom hκ.1 hκ.2.1 hn hA)
  · exact Or.inr ⟨μ, hp, hn, hc, hp.1, fun A _ hA ↦ ha ⟨A, hA⟩⟩

end LO.FirstOrder.SetTheory
