module

public import Foundation.FirstOrder.SetTheory.IdealPushforward
public import Foundation.FirstOrder.SetTheory.NullIdealCardinalAdditivity

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A positive set cannot be mapped into fewer than kappa values with every
fiber null for a kappa-complete ideal. The small target is well-orderable,
so bounding the family of fibers does not need AC. -/
theorem IsCardinalCompleteIdealOn.not_small_null_fiber_target {I X A Y f κ : V}
    (h : IsCardinalCompleteIdealOn I X κ) (hκ : IsCardinal κ)
    (hpos : A ∉ I) (hf : f ∈ Y ^ A)
    (hfib : ∀ y ∈ Y, filterPreimage f A {y} ∈ I) : ¬ Y <# κ := by
  intro hsmall
  obtain ⟨R, hR⟩ := isWellOrderable_of_cardLE_ordinal hκ.1 hsmall.1
  obtain ⟨g, hg, hgraph⟩ := graph_exists_mem_function_of_definableFunction Y I
    (fun y ↦ filterPreimage f A {y}) (by definability) hfib
  have hv (y : V) (hy : y ∈ Y) : g ‘ y = filterPreimage f A {y} :=
    value_eq_of_kpair_mem hg ((hgraph y hy _).mpr rfl)
  have hrle := hR.cardLE_of_surjective (mem_function_range_of_mem_function hg) rfl
  have hrsmall : range g <# κ := ⟨hrle.trans hsmall.1, fun hh ↦ hsmall.2 (hh.trans hrle)⟩
  have hu : ⋃ˢ (range g) = A := by
    apply mem_ext_iff.mpr
    intro x
    constructor
    · intro hx
      obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
      obtain ⟨y, hyC⟩ := mem_range_iff.mp hC
      have hy := (mem_of_mem_functions hg hyC).1
      rw [← value_eq_of_kpair_mem hg hyC, hv y hy] at hxC
      exact (mem_filterPreimage.mp hxC).1
    · intro hx
      have hy := range_subset_of_mem_function hf _ (value_mem_range hf hx)
      refine mem_sUnion_iff.mpr ⟨g ‘ (f ‘ x), value_mem_range hg hy, ?_⟩
      rw [hv _ hy]
      exact mem_filterPreimage.mpr ⟨hx, mem_singleton_iff.mpr rfl⟩
  exact hpos (hu ▸ h.2 (range g) (range_subset_of_mem_function hg) hrsmall)

theorem IsCardinalAdditiveMeasureOn.not_small_null_fiber_target {μ X A Y f κ : V}
    (h : IsCardinalAdditiveMeasureOn μ (℘ X) X κ) (hκ : IsCardinal κ)
    (hA : A ⊆ X) (hpos : μ ‘ A ≠ realZero) (hf : f ∈ Y ^ A)
    (hfib : ∀ y ∈ Y, μ ‘ (filterPreimage f A {y}) = realZero) : ¬ Y <# κ := by
  have htop : μ ‘ X ≠ realZero := by
    intro hz
    exact hpos (h.1.eq_zero_of_total_eq_zero hz (mem_power_iff.mpr hA))
  apply (h.nullIdeal_cardinalComplete hκ htop).not_small_null_fiber_target hκ
    (fun hh ↦ hpos (mem_measureNullIdeal.mp hh).2) hf
  intro y hy
  exact mem_measureNullIdeal.mpr ⟨fun x hx ↦ hA x (mem_filterPreimage.mp hx).1, hfib y hy⟩

theorem IsCardinalCompleteIdealOn.cardLE_null_fiber_target (hAC : HasChoice V)
    {I X A Y f κ : V} (h : IsCardinalCompleteIdealOn I X κ) (hκ : IsCardinal κ)
    (hpos : A ∉ I) (hf : f ∈ Y ^ A)
    (hfib : ∀ y ∈ Y, filterPreimage f A {y} ∈ I) : κ ≤# Y := by
  have hno := h.not_small_null_fiber_target hκ hpos hf hfib
  have hy := hAC.card_spec Y
  letI := hκ.1
  letI := hy.1.1
  rcases IsOrdinal.subset_or_supset (α := card Y) (β := κ) with hsub | hsub
  · by_contra hn
    exact hno ⟨hy.2.ge.trans (cardLE_of_subset hsub), hn⟩
  · exact (cardLE_of_subset hsub).trans hy.2.le

theorem IsCardinalAdditiveMeasureOn.cardLE_null_fiber_target (hAC : HasChoice V)
    {μ X A Y f κ : V} (h : IsCardinalAdditiveMeasureOn μ (℘ X) X κ)
    (hκ : IsCardinal κ) (hA : A ⊆ X) (hpos : μ ‘ A ≠ realZero) (hf : f ∈ Y ^ A)
    (hfib : ∀ y ∈ Y, μ ‘ (filterPreimage f A {y}) = realZero) : κ ≤# Y := by
  have htop : μ ‘ X ≠ realZero := fun hz ↦ hpos (h.1.eq_zero_of_total_eq_zero hz (mem_power_iff.mpr hA))
  apply (h.nullIdeal_cardinalComplete hκ htop).cardLE_null_fiber_target hAC hκ
    (fun hh ↦ hpos (mem_measureNullIdeal.mp hh).2) hf
  intro y hy
  exact mem_measureNullIdeal.mpr ⟨fun x hx ↦ hA x (mem_filterPreimage.mp hx).1, hfib y hy⟩

end LO.FirstOrder.SetTheory
