module

public import Foundation.FirstOrder.SetTheory.IdealCountableCodes
public import Foundation.FirstOrder.SetTheory.CardinalPowerBelow

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem CardLE.countableSubsets_mono {X Y : V} (hXY : X ≤# Y) :
    countableSubsets X ≤# countableSubsets Y := by
  obtain ⟨e, he, hinj⟩ := hXY
  obtain ⟨f, hf, hg⟩ := graph_exists_mem_function_of_definableFunction
    (countableSubsets X) (countableSubsets Y) (fun A ↦ e “ A) (by definability) (by
      intro A hA
      obtain ⟨hAX, hc⟩ := mem_countableSubsets.mp hA
      exact mem_countableSubsets.mpr ⟨image_subset_of_mem_function he,
        (image_cardEQ_of_injective he hinj hAX).le.trans hc⟩)
  refine ⟨f, hf, ?_⟩
  intro A B C hAC hBC
  have hA := (mem_of_mem_functions hf hAC).1
  have hB := (mem_of_mem_functions hf hBC).1
  have heq := ((hg A hA C).mp hAC).symm.trans ((hg B hB C).mp hBC)
  have hsub : ∀ S T : V, S ⊆ X → (e “ S) = (e “ T) → S ⊆ T := by
    intro S T hSX hST x hx
    obtain ⟨y, _, hxy⟩ := exists_of_mem_function he x (hSX x hx)
    have hy : y ∈ e “ T := hST ▸ mem_image_iff.mpr ⟨x, hx, hxy⟩
    obtain ⟨z, hz, hzy⟩ := mem_image_iff.mp hy
    exact (hinj x z y hxy hzy).symm ▸ hz
  exact subset_antisymm (hsub A B (mem_countableSubsets.mp hA).1 heq)
    (hsub B A (mem_countableSubsets.mp hB).1 heq.symm)

theorem countableSubsets_subset_smallSubsets (X : V) :
    countableSubsets X ⊆ subsetsBelowCardinality X (hartogs (ω : V)) := by
  intro A hA
  obtain ⟨hAX, hc⟩ := mem_countableSubsets.mp hA
  apply (mem_subsetsBelowCardinality_iff_of_isCardinal (hartogs_isCardinal (ω : V))).mpr
  have hωH := (hartogs_least_cardinal_above_of_isCardinal (isCardinal_ω (V := V))).2.1
  refine ⟨hAX, hc.trans (cardLE_of_subset ((hartogs_isOrdinal (ω : V)).transitive _ hωH)), ?_⟩
  intro hn
  exact hartogs_not_cardLE (ω : V) (hn.trans hc)

/-- At bases of size at least omega-one, countable subsets are bounded by omega powers. -/
theorem HasChoice.countableSubsets_cardLE_power (hAC : HasChoice V) {X : V}
    (hInf : ¬ IsFinite X) (hX : IsNonempty X) (hH : hartogs (ω : V) ≤# X) :
    countableSubsets X ≤# X ^ (ω : V) := by
  have hωH := (hartogs_least_cardinal_above_of_isCardinal (isCardinal_ω (V := V))).2.1
  have hOne : (1 : V) ∈ hartogs (ω : V) :=
    (hartogs_isOrdinal (ω : V)).transitive _ hωH _ one_mem_ω
  have hb := hAC.subsetsBelow_cardLE_cardinalPowerBelow hInf hOne hH
  rw [hAC.cardinalPowerBelow_hartogs hX isCardinal_ω] at hb
  exact (cardLE_of_subset (countableSubsets_subset_smallSubsets X)).trans
    (hb.trans (hAC.card_spec _).2.le)

end LO.FirstOrder.SetTheory
