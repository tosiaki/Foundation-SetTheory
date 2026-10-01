module

public import Foundation.FirstOrder.SetTheory.IdealPushforward
public import Foundation.FirstOrder.SetTheory.FirstCoverIndex

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

def HasSingletonCountableChainSigmaIdeal (X : V) : Prop :=
  ∃ I, IsSigmaCompleteIdealOn I X ∧ (∀ x ∈ X, ({x} : V) ∈ I) ∧
    HasCountableDisjointPositiveSets I X

def IsLeastCountableChainIdealCardinal (κ : V) : Prop :=
  IsCardinal κ ∧ HasSingletonCountableChainSigmaIdeal κ ∧
    ∀ ν ∈ κ, IsCardinal ν → ¬ HasSingletonCountableChainSigmaIdeal ν

instance HasSingletonCountableChainSigmaIdeal.definable :
    ℒₛₑₜ-predicate[V] HasSingletonCountableChainSigmaIdeal := by
  unfold HasSingletonCountableChainSigmaIdeal
  definability
instance IsLeastCountableChainIdealCardinal.definable :
    ℒₛₑₜ-predicate[V] IsLeastCountableChainIdealCardinal := by
  unfold IsLeastCountableChainIdealCardinal
  definability

/-- Failure of completeness transports the ideal to a smaller cardinal. -/
theorem IsSigmaCompleteIdealOn.smaller_countableChain_of_failure {I κ H : V}
    (hI : IsSigmaCompleteIdealOn I κ) (hκ : IsCardinal κ)
    (hcc : HasCountableDisjointPositiveSets I κ)
    (hH : H ⊆ I) (hsmall : H <# κ) (hpos : ⋃ˢ H ∉ I) :
    ∃ ν ∈ κ, IsCardinal ν ∧ HasSingletonCountableChainSigmaIdeal ν := by
  obtain ⟨ν, hνκ, hν, e, he⟩ := exists_smaller_cardinal_enumeration hκ hsmall
  obtain ⟨f, hf, hfib⟩ := exists_first_cover_index hν.1 he.mem_function
  rw [he.range_eq] at hf hfib
  have hA : ⋃ˢ H ⊆ κ := by
    intro x hx
    obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
    exact hI.1.subset_space C (hH C hC) x hxC
  refine ⟨ν, hνκ, hν, idealPushforward I f (⋃ˢ H) ν,
    hI.pushforward hA hpos hf, ?_, hcc.pushforward hI.1 hA⟩
  intro i hi
  have hei : e ‘ i ∈ H := range_subset_of_mem_function he.mem_function _ (value_mem_range he.mem_function hi)
  exact mem_idealPushforward.mpr ⟨fun j hj ↦ (mem_singleton_iff.mp hj) ▸ hi,
    hI.1.downward _ (hH _ hei) _ (hfib i hi)⟩

theorem IsLeastCountableChainIdealCardinal.cardinalComplete {κ I : V}
    (h : IsLeastCountableChainIdealCardinal κ) (hI : IsSigmaCompleteIdealOn I κ)
    (hcc : HasCountableDisjointPositiveSets I κ) : IsCardinalCompleteIdealOn I κ κ := by
  refine ⟨hI.1, ?_⟩
  intro H hH hsmall
  by_contra hpos
  obtain ⟨ν, hνκ, hν, hJ⟩ := hI.smaller_countableChain_of_failure h.1 hcc hH hsmall hpos
  exact h.2.2 ν hνκ hν hJ

end LO.FirstOrder.SetTheory
