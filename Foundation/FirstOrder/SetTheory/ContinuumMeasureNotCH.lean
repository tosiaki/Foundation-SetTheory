module

public import Foundation.FirstOrder.SetTheory.SuccessorMeasureObstruction
public import Foundation.FirstOrder.SetTheory.IdealContinuumCodes
public import Foundation.FirstOrder.SetTheory.MeasurePushforward

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem HasNontrivialProbabilityMeasure.of_cardLE {X Y : V}
    (h : HasNontrivialProbabilityMeasure X) (hXY : X ≤# Y) :
    HasNontrivialProbabilityMeasure Y := by
  classical
  obtain ⟨μ, hp, hn⟩ := h
  obtain ⟨f, hf, hinj⟩ := hXY
  have hpos : μ ‘ X ≠ realZero := by rw [hp.2]; exact realOne_ne_realZero
  apply hp.1.nontrivial_probability_pushforward (subset_refl X) hpos hf
  intro y hy
  by_cases hex : ∃ x, x ∈ filterPreimage f X {y}
  · obtain ⟨x, hx⟩ := hex
    obtain ⟨hxX, hxy⟩ := mem_filterPreimage.mp hx
    have hsub : filterPreimage f X {y} ⊆ ({x} : V) := by
      intro z hz
      obtain ⟨hzX, hzy⟩ := mem_filterPreimage.mp hz
      exact mem_singleton_iff.mpr (function_injective_value hf hinj hzX hxX
        ((mem_singleton_iff.mp hzy).trans (mem_singleton_iff.mp hxy).symm))
    exact hp.1.null_of_subset (hn.2 x hxX).1
      (mem_power_iff.mpr (fun z hz ↦ (mem_filterPreimage.mp hz).1)) hsub (hn.2 x hxX).2
  · have he : filterPreimage f X {y} = ∅ := by
      apply mem_ext_iff.mpr
      intro x
      constructor
      · intro hx; exact (hex ⟨x, hx⟩).elim
      · intro hx; exact (not_mem_empty hx).elim
    rw [he]
    exact hp.1.2.2.1

theorem no_nontrivial_probability_omegaOne (hAC : HasChoice V) :
    ¬ HasNontrivialProbabilityMeasure (hartogs (ω : V)) := by
  intro h
  have hleast : IsLeastProbabilityMeasureCardinal (hartogs (ω : V)) := by
    refine ⟨hartogs_isCardinal _, h, ?_⟩
    intro ν hν _ hm
    exact hm.not_countable (cardLE_of_mem_hartogs hν)
  exact not_realValuedMeasurable_successor isCardinal_ω (subset_refl _) hAC
    hleast.isRealValuedMeasurable

theorem HasNontrivialProbabilityMeasure.continuum_gt_omegaOne
    (h : HasNontrivialProbabilityMeasure ((2 : V) ^ (ω : V))) (hAC : HasChoice V) :
    hartogs (ω : V) <# (2 : V) ^ (ω : V) := by
  refine ⟨hAC.omegaOne_cardLE_continuum, ?_⟩
  intro he
  exact no_nontrivial_probability_omegaOne hAC (h.of_cardLE he)

end LO.FirstOrder.SetTheory
