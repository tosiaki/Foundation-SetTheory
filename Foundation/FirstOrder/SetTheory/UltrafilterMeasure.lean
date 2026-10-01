module

public import Foundation.FirstOrder.SetTheory.UltrafilterCountableUnion
public import Foundation.FirstOrder.SetTheory.RealSparseSeries
public import Foundation.FirstOrder.SetTheory.SetMeasure

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The internal real-valued indicator of an ultrafilter (defined for any family). -/
noncomputable def ultrafilterMeasure (U X : V) : V :=
  {p ∈ (℘ X) ×ˢ (reals : V);
    (kpair.π₁ p ∈ U ∧ kpair.π₂ p = realOne) ∨
    (kpair.π₁ p ∉ U ∧ kpair.π₂ p = realZero)}

theorem ultrafilterMeasure_pair_iff {U X C r : V} :
    ⟨C, r⟩ₖ ∈ ultrafilterMeasure U X ↔ C ⊆ X ∧ r ∈ (reals : V) ∧
      ((C ∈ U ∧ r = realOne) ∨ (C ∉ U ∧ r = realZero)) := by
  simp only [ultrafilterMeasure, mem_sep_iff, kpair_mem_iff, mem_power_iff,
    kpair.π₁_kpair, kpair.π₂_kpair]
  tauto

theorem ultrafilterMeasure_function (U X : V) : ultrafilterMeasure U X ∈ (reals : V) ^ (℘ X) := by
  apply mem_function.intro
  · intro p hp; exact (mem_sep_iff.mp hp).1
  · intro C hC
    have hCX := mem_power_iff.mp hC
    by_cases hCU : C ∈ U
    · refine ⟨realOne, ultrafilterMeasure_pair_iff.mpr ⟨hCX, realOne_mem_reals, Or.inl ⟨hCU, rfl⟩⟩, ?_⟩
      intro r hr
      exact ((ultrafilterMeasure_pair_iff.mp hr).2.2.resolve_right (fun hh ↦ hh.1 hCU)).2
    · refine ⟨realZero, ultrafilterMeasure_pair_iff.mpr ⟨hCX, realZero_mem_reals, Or.inr ⟨hCU, rfl⟩⟩, ?_⟩
      intro r hr
      exact ((ultrafilterMeasure_pair_iff.mp hr).2.2.resolve_left (fun hh ↦ hCU hh.1)).2

theorem ultrafilterMeasure_value_of_mem {U X C : V} (hC : C ⊆ X) (hU : C ∈ U) :
    (ultrafilterMeasure U X) ‘ C = realOne :=
  value_eq_of_kpair_mem (ultrafilterMeasure_function U X)
    (ultrafilterMeasure_pair_iff.mpr ⟨hC, realOne_mem_reals, Or.inl ⟨hU, rfl⟩⟩)

theorem ultrafilterMeasure_value_of_not_mem {U X C : V} (hC : C ⊆ X) (hU : C ∉ U) :
    (ultrafilterMeasure U X) ‘ C = realZero :=
  value_eq_of_kpair_mem (ultrafilterMeasure_function U X)
    (ultrafilterMeasure_pair_iff.mpr ⟨hC, realZero_mem_reals, Or.inr ⟨hU, rfl⟩⟩)

instance ultrafilterMeasure.definable : ℒₛₑₜ-function₂[V] ultrafilterMeasure := by
  have hd : ℒₛₑₜ-relation₃[V] (fun m U X ↦ ∀ p,
      p ∈ m ↔ p ∈ (℘ X) ×ˢ (reals : V) ∧
        ((kpair.π₁ p ∈ U ∧ kpair.π₂ p = realOne) ∨
        (kpair.π₁ p ∉ U ∧ kpair.π₂ p = realZero))) := by
    unfold realZero realOne
    definability
  apply hd.of_iff
  intro v
  change v 0 = ultrafilterMeasure (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, ultrafilterMeasure, mem_sep_iff]

/-- The indicator of a sigma-complete ultrafilter is a two-valued probability measure. -/
theorem IsUltrafilterOn.indicator_isMeasure {U X : V}
    (hU : IsUltrafilterOn U X) (hσ : IsSigmaCompleteFilterOn U X) :
    IsProbabilityMeasureOn (ultrafilterMeasure U X) (℘ X) X ∧
      IsTwoValuedMeasureOn (ultrafilterMeasure U X) (℘ X) X := by
  let μ := ultrafilterMeasure U X
  have hm : μ ∈ (reals : V) ^ (℘ X) := ultrafilterMeasure_function U X
  have hmeasure : IsMeasureOn μ (℘ X) X := by
    refine ⟨powerSet_isSigmaAlgebra X, hm,
      ultrafilterMeasure_value_of_not_mem (empty_subset X) hU.1.empty_not_mem, ?_, ?_⟩
    · intro C hC D hD hCD
      have hCX := mem_power_iff.mp hC
      have hDX := mem_power_iff.mp hD
      by_cases hCU : C ∈ U
      · have hDU := hU.1.upward C hCU D hCD hDX
        change realLE ((ultrafilterMeasure U X) ‘ C) ((ultrafilterMeasure U X) ‘ D)
        rw [ultrafilterMeasure_value_of_mem hCX hCU, ultrafilterMeasure_value_of_mem hDX hDU]
        exact realLE_refl realOne_mem_reals
      · change realLE ((ultrafilterMeasure U X) ‘ C) ((ultrafilterMeasure U X) ‘ D)
        rw [ultrafilterMeasure_value_of_not_mem hCX hCU]
        by_cases hDU : D ∈ U
        · rw [ultrafilterMeasure_value_of_mem hDX hDU]; exact realZero_le_realOne
        · rw [ultrafilterMeasure_value_of_not_mem hDX hDU]; exact realLE_refl realZero_mem_reals
    · intro f hf hdisj
      have hfP (n : V) (hn : n ∈ (ω : V)) : f ‘ n ∈ ℘ X :=
        range_subset_of_mem_function hf _ (value_mem_range hf hn)
      have hvals (n : V) (hn : n ∈ (ω : V)) : μ ‘ (f ‘ n) ∈ (reals : V) :=
        range_subset_of_mem_function hm _ (value_mem_range hm (hfP n hn))
      obtain ⟨a, ha, hgraph⟩ := graph_exists_mem_function_of_definableFunction (ω : V) reals
        (fun n ↦ μ ‘ (f ‘ n)) (by definability) hvals
      have hav (n : V) (hn : n ∈ (ω : V)) : a ‘ n = μ ‘ (f ‘ n) :=
        value_eq_of_kpair_mem ha ((hgraph n hn _).mpr rfl)
      refine ⟨a, ha, hav, ?_⟩
      have huX : ⋃ˢ (range f) ⊆ X := by
        intro x hx
        obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
        exact mem_power_iff.mp (range_subset_of_mem_function hf C hC) x hxC
      by_cases hu : ⋃ˢ (range f) ∈ U
      · obtain ⟨k, hk, hkU⟩ := (hU.mem_sequence_union_iff hσ hf).mp hu
        change HasNonnegativeRealSum a ((ultrafilterMeasure U X) ‘ (⋃ˢ (range f)))
        rw [ultrafilterMeasure_value_of_mem huX hu]
        apply hasNonnegativeRealSum_single_one ha hk
        · rw [hav k hk]
          exact ultrafilterMeasure_value_of_mem (mem_power_iff.mp (hfP k hk)) hkU
        · intro n hn hnk
          rw [hav n hn]
          apply ultrafilterMeasure_value_of_not_mem (mem_power_iff.mp (hfP n hn))
          intro hnU
          exact hU.1.empty_not_mem ((hdisj n hn k hk hnk) ▸ hU.1.inter_mem _ hnU _ hkU)
      · change HasNonnegativeRealSum a ((ultrafilterMeasure U X) ‘ (⋃ˢ (range f)))
        rw [ultrafilterMeasure_value_of_not_mem huX hu]
        apply hasNonnegativeRealSum_zero ha
        intro n hn
        rw [hav n hn]
        apply ultrafilterMeasure_value_of_not_mem (mem_power_iff.mp (hfP n hn))
        intro hnU
        exact hu ((hU.mem_sequence_union_iff hσ hf).mpr ⟨n, hn, hnU⟩)
  refine ⟨⟨hmeasure, ultrafilterMeasure_value_of_mem (subset_refl X) hU.1.space_mem⟩, hmeasure, ?_⟩
  intro C hC
  by_cases hh : C ∈ U
  · exact Or.inr (ultrafilterMeasure_value_of_mem (mem_power_iff.mp hC) hh)
  · exact Or.inl (ultrafilterMeasure_value_of_not_mem (mem_power_iff.mp hC) hh)

end LO.FirstOrder.SetTheory
