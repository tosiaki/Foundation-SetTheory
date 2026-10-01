module

public import Foundation.FirstOrder.SetTheory.MeasureConullFilter

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

noncomputable def measureOneSets (μ X : V) : V := {C ∈ ℘ X; μ ‘ C = realOne}

@[simp] theorem mem_measureOneSets {μ X C : V} :
    C ∈ measureOneSets μ X ↔ C ⊆ X ∧ μ ‘ C = realOne := by
  simp only [measureOneSets, mem_sep_iff, mem_power_iff]

instance measureOneSets.definable : ℒₛₑₜ-function₂[V] measureOneSets := by
  have hd : ℒₛₑₜ-relation₃[V] (fun F μ X ↦ ∀ C, C ∈ F ↔ C ⊆ X ∧ μ ‘ C = realOne) := by
    unfold realOne; definability
  apply hd.of_iff
  intro v
  change v 0 = measureOneSets (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_measureOneSets]

theorem IsProbabilityMeasureOn.measureOneSets_eq_conull {μ X : V}
    (h : IsProbabilityMeasureOn μ (℘ X) X) :
    measureOneSets μ X = measureConullFilter μ X X := by
  apply mem_ext_iff.mpr
  intro C
  rw [mem_measureOneSets, h.1.mem_atomFilter_iff (subset_refl X)]
  by_cases hCX : C ⊆ X
  · have he : C ∩ X = C := by
      ext x
      have hh := hCX x
      simp only [mem_inter_iff]
      tauto
    rw [he, h.2]
  · simp only [hCX, false_and]

/-- The measure-one sets of a nonzero two-valued full-power-set measure form
a sigma-complete ultrafilter. No object-level choice is used. -/
theorem IsTwoValuedMeasureOn.measureOneSets_ultrafilter {μ X : V}
    (h : IsTwoValuedMeasureOn μ (℘ X) X)
    (hne : ∃ C ∈ ℘ X, μ ‘ C ≠ realZero) :
    IsUltrafilterOn (measureOneSets μ X) X ∧
      IsSigmaCompleteFilterOn (measureOneSets μ X) X := by
  have hp := h.isProbability_of_nonzero hne
  have hx : μ ‘ X ≠ realZero := by
    intro hz
    obtain ⟨C, hC, hn⟩ := hne
    exact hn (h.1.eq_zero_of_total_eq_zero hz hC)
  have ha : IsMeasureAtom μ (℘ X) X := by
    refine ⟨mem_power_iff.mpr (subset_refl X), hx, ?_⟩
    intro C hC _
    simpa only [hp.2] using h.2 C hC
  rw [hp.measureOneSets_eq_conull]
  exact h.1.atom_conull_ultrafilter ha

end LO.FirstOrder.SetTheory
