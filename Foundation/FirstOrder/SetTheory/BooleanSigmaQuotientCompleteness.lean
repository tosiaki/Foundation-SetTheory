module

public import Foundation.FirstOrder.SetTheory.BooleanQuotientCompleteness
public import Foundation.FirstOrder.SetTheory.CountableChoiceSelection

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Countable choice lifts one countable family through an onto internal
function. No section on the whole codomain or full choice is required. -/
theorem HasCountableChoice.exists_countable_preimage (hCC : HasCountableChoice V)
    {f X Y H : V} (hf : f ∈ Y ^ X) (hOnto : range f = Y)
    (hHY : H ⊆ Y) (hCount : H ≤# (ω : V)) :
    ∃ A, A ⊆ X ∧ A ≤# (ω : V) ∧ (f “ A) = H := by
  obtain ⟨g, hg, hChosen⟩ := hCC.select_definable_relation
    (Y := X) hCount (fun y x ↦ f ‘ x = y) (by definability) (by
      intro y hy
      exact function_range_preimage hf (hOnto.symm ▸ hHY y hy))
  refine ⟨range g, range_subset_of_mem_function hg,
    range_cardLE_omega_of_mem_function_of_cardLE_omega hCount hg, ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, hxy⟩ := mem_image_iff.mp hy
    obtain ⟨t, ht, rfl⟩ := function_range_preimage hg hx
    have he : y = t := (value_eq_of_kpair_mem hf hxy).symm.trans (hChosen t ht)
    exact he.symm ▸ ht
  · intro hy
    have hxX := range_subset_of_mem_function hg _ (value_mem_range hg hy)
    obtain ⟨t, _, hxt⟩ := exists_of_mem_function hf (g ‘ y) hxX
    have he : t = y := (value_eq_of_kpair_mem hf hxt).symm.trans (hChosen y hy)
    exact mem_image_iff.mpr ⟨g ‘ y, value_mem_range hg hy, he ▸ hxt⟩

/-- A sigma-complete algebra modulo a sigma-complete kernel has a
sigma-complete onto homomorphic image under countable choice alone.
Existing small-bound preservation remains the choice-free algebraic step. -/
theorem IsBooleanHomomorphism.sigmaComplete_of_surjective
    {f B D j m c z o J M C Z O : V}
    (hf : IsBooleanHomomorphism f B D j m c z o J M C Z O)
    (hCC : HasCountableChoice V)
    (hB : IsSigmaCompleteBooleanAlgebraOn B j m c z o)
    (hD : IsBooleanAlgebraOn D J M C Z O) (hOnto : range f = D)
    (hI : IsSigmaCompleteBooleanIdealOn (booleanKernel f B Z) B j m c z o) :
    IsSigmaCompleteBooleanAlgebraOn D J M C Z O := by
  have hκ : IsCardinal (hartogs (ω : V)) := hartogs_isCardinal _
  have hKernel := isSigmaCompleteBooleanIdealOn_iff_cardinalComplete_omega_one.mp hI
  refine ⟨hD, ?_⟩
  intro H hHD hCount
  obtain ⟨A, hAB, hACount, hImage⟩ :=
    hCC.exists_countable_preimage hf.mem_function hOnto hHD hCount
  have hSmall : A <# hartogs (ω : V) :=
    (cardLT_hartogs_iff_cardLE_of_isCardinal isCardinal_ω).mpr hACount
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := hB.2 A hAB hACount
  exact ⟨⟨f ‘ s, hImage ▸ hf.preserves_small_join hB.1 hD hOnto hκ hKernel hAB hSmall hs⟩,
    ⟨f ‘ t, hImage ▸ hf.preserves_small_meet hB.1 hD hOnto hκ hKernel hAB hSmall ht⟩⟩

end LO.FirstOrder.SetTheory
