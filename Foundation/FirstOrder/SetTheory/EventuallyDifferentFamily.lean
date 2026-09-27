module

public import Foundation.FirstOrder.SetTheory.EventualDifferenceExtension

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A successor-cardinal-sized family of eventually different self-maps of any
infinite cardinal. The cardinal need not be regular. -/
theorem exists_successor_eventuallyDifferentFamily (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ) :
    ∃ H, H ⊆ κ ^ κ ∧ H ≋ hartogs κ ∧ IsAlmostDisjointFamilyOn H κ := by
  let M := κ ^ κ
  let θ := hartogs κ
  have hθ : IsCardinal θ := hartogs_isCardinal _
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hω
  let D := subsetsBelowCardinality M θ
  obtain ⟨g, hg, hgs⟩ := hAC.select_definable_relation D M
    (fun H f ↦ ∀ h ∈ H, AreAlmostDisjointOn f h κ) (by definability) (by
      intro H hH
      have hh := (mem_subsetsBelowCardinality_iff_of_isCardinal hθ).mp hH
      exact exists_eventually_different_extension hAC hκ hh.1 (hAC.cardLE_of_cardLT_hartogs hh.2))
  obtain ⟨F, hF, hInj, hStep⟩ := exists_fresh_cardinal_sequence hAC hθ hg (by
    intro H hH hh
    exact ((hgs H hH _ hh).ne_of_limit hl) rfl)
  have hPairs i (hi : i ∈ θ) j (hj : j ∈ θ) (hij : i ∈ j) :
      AreAlmostDisjointOn (F ‘ j) (F ‘ i) κ := by
    obtain ⟨f, _, hif⟩ := exists_of_mem_function hF i hi
    have hm : F ‘ i ∈ (F “ j) := (value_eq_of_kpair_mem hF hif).symm ▸
      mem_image_iff.mpr ⟨i, hij, hif⟩
    rw [(hStep j hj).2]
    exact hgs _ (hStep j hj).1 _ hm
  refine ⟨range F, range_subset_of_mem_function hF,
    (CardEQ.of_bijective ⟨mem_function_range_of_mem_function hF, hInj, rfl⟩).symm,
    hκ.1, ?_, ?_⟩
  · intro f hf
    exact mem_function_range_of_mem_function (range_subset_of_mem_function hF f hf)
  · intro f hf h hh hfh
    obtain ⟨i, hif⟩ := mem_range_iff.mp hf
    obtain ⟨j, hjh⟩ := mem_range_iff.mp hh
    have hi := (mem_of_mem_functions hF hif).1
    have hj := (mem_of_mem_functions hF hjh).1
    have hvf := value_eq_of_kpair_mem hF hif
    have hvh := value_eq_of_kpair_mem hF hjh
    rcases hθ.1.trichotomy i hi j hj with hij | he | hji
    · simpa only [hvf, hvh] using (hPairs i hi j hj hij).symm
    · exact (hfh (hvf.symm.trans (he ▸ hvh))).elim
    · simpa only [hvf, hvh] using hPairs j hj i hi hji

/-- The requested small-agreement formulation, also valid at singular cardinals. -/
theorem exists_successor_smallAgreementFamily (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ) :
    ∃ H, H ⊆ κ ^ κ ∧ H ≋ hartogs κ ∧
      ∀ f ∈ H, ∀ g ∈ H, f ≠ g → functionAgreementSet f g κ <# κ := by
  obtain ⟨H, hH, hSize, hAD⟩ := exists_successor_eventuallyDifferentFamily hAC hκ hω
  exact ⟨H, hH, hSize, fun f hf g hg hne ↦ (hAD.2.2 f hf g hg hne).agreement_cardLT hκ hω⟩

end LO.FirstOrder.SetTheory
