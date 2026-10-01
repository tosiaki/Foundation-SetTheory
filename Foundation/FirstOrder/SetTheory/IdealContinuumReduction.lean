module

public import Foundation.FirstOrder.SetTheory.AtomlessContinuumReduction

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem IsSigmaCompleteIdealOn.prime_restriction_or_continuum_ideal {I X : V}
    (h : IsSigmaCompleteIdealOn I X) (hcc : HasCountableDisjointPositiveSets I X)
    (hAC : HasChoice V) :
    (∃ A, A ⊆ X ∧ IsPrimeIdealOn (idealRestriction I A) A) ∨
    ∃ J, IsSigmaCompleteIdealOn J ((2 : V) ^ (ω : V)) ∧
      (∀ y ∈ (2 : V) ^ (ω : V), ({y} : V) ∈ J) ∧
      HasCountableDisjointPositiveSets J ((2 : V) ^ (ω : V)) := by
  rcases h.1.prime_restriction_or_atomless with hp | ha
  · exact Or.inl hp
  · obtain ⟨f, hf, hnull⟩ := ha.exists_continuum_null_fiber_map hcc hAC
    refine Or.inr ⟨idealPushforward I f X ((2 : V) ^ (ω : V)),
      h.pushforward (subset_refl X) h.1.space_not_mem hf, ?_,
      hcc.pushforward h.1 (subset_refl X)⟩
    intro y hy
    exact mem_idealPushforward.mpr ⟨fun z hz ↦ (mem_singleton_iff.mp hz).symm ▸ hy, hnull y hy⟩

theorem IsCardinalAdditiveMeasureOn.cardLE_continuum_of_atomless {μ X κ : V}
    (h : IsCardinalAdditiveMeasureOn μ (℘ X) X κ) (hκ : IsCardinal κ)
    (ha : IsAtomlessMeasureOn μ (℘ X) X) (hp : μ ‘ X ≠ realZero)
    (hAC : HasChoice V) : κ ≤# (2 : V) ^ (ω : V) := by
  obtain ⟨f, hf, hnull⟩ := ha.exists_continuum_null_fiber_map hp hAC
  exact h.cardLE_null_fiber_target hAC hκ (subset_refl X) hp hf hnull

theorem IsAtomlessMeasureOn.not_successor_continuum_additive {μ X : V}
    (ha : IsAtomlessMeasureOn μ (℘ X) X) (hp : μ ‘ X ≠ realZero)
    (hAC : HasChoice V) :
    ¬ IsCardinalAdditiveMeasureOn μ (℘ X) X (hartogs ((2 : V) ^ (ω : V))) := by
  intro hc
  exact hartogs_not_cardLE _ (hc.cardLE_continuum_of_atomless (hartogs_isCardinal _) ha hp hAC)

end LO.FirstOrder.SetTheory
