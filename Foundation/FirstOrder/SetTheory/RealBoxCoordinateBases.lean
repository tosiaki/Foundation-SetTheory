module

public import Foundation.FirstOrder.SetTheory.FiniteCoordinateBases
public import Foundation.FirstOrder.SetTheory.RealHalfOpenBoxes

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A finite family of half-open intervals admits simultaneous endpoint
tuples. Finite definable selection suffices, including an empty index set. -/
theorem exists_realBox_of_coordinateIntervalFamily {I K : V}
    (hI : IsFinite I) (hK : K ∈ (realHalfOpenIntervals : V) ^ I) :
    ∃ a ∈ realCoordinateSpace I, ∃ b ∈ realCoordinateSpace I,
      coordinateSubsetProduct (reals : V) I K = realHalfOpenBox I a b := by
  let P := fun i p : V ↦ K ‘ i = realHalfOpenInterval (kpair.π₁ p) (kpair.π₂ p)
  have hP : ℒₛₑₜ-relation[V] P := by dsimp [P]; definability
  obtain ⟨f, hf, hValues⟩ := exists_function_on_finite_of_definableRelation
    hI (Y := (reals : V) ×ˢ (reals : V)) hP (by
      intro i hi
      obtain ⟨a, ha, b, hb, hEq⟩ := mem_realHalfOpenIntervals.mp
        (range_subset_of_mem_function hK _ (value_mem_range hK hi))
      refine ⟨⟨a, b⟩ₖ, kpair_mem_iff.mpr ⟨ha, hb⟩, ?_⟩
      simpa only [P, kpair.π₁_kpair, kpair.π₂_kpair] using hEq)
  have hFirst : ∀ i ∈ I, kpair.π₁ (f ‘ i) ∈ (reals : V) := by
    intro i hi
    obtain ⟨a, ha, b, _, hEq⟩ := mem_prod_iff.mp
      (range_subset_of_mem_function hf _ (value_mem_range hf hi))
    simpa only [hEq, kpair.π₁_kpair] using ha
  have hSecond : ∀ i ∈ I, kpair.π₂ (f ‘ i) ∈ (reals : V) := by
    intro i hi
    obtain ⟨a, _, b, hb, hEq⟩ := mem_prod_iff.mp
      (range_subset_of_mem_function hf _ (value_mem_range hf hi))
    simpa only [hEq, kpair.π₂_kpair] using hb
  obtain ⟨a, ha, hAGraph⟩ := graph_exists_mem_function_of_definableFunction
    I reals (fun i ↦ kpair.π₁ (f ‘ i)) (by definability) hFirst
  obtain ⟨b, hb, hBGraph⟩ := graph_exists_mem_function_of_definableFunction
    I reals (fun i ↦ kpair.π₂ (f ‘ i)) (by definability) hSecond
  have hA : ∀ i ∈ I, a ‘ i = kpair.π₁ (f ‘ i) :=
    fun i hi ↦ value_eq_of_kpair_mem ha ((hAGraph i hi _).mpr rfl)
  have hB : ∀ i ∈ I, b ‘ i = kpair.π₂ (f ‘ i) :=
    fun i hi ↦ value_eq_of_kpair_mem hb ((hBGraph i hi _).mpr rfl)
  have hIntervals : ∀ i ∈ I, K ‘ i = realHalfOpenInterval (a ‘ i) (b ‘ i) := by
    intro i hi
    rw [hA i hi, hB i hi]
    exact hValues i hi
  refine ⟨a, ha, b, hb, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨hxFunction, hxValues⟩ := mem_coordinateSubsetProduct.mp hx
    exact mem_realHalfOpenBox.mpr ⟨hxFunction, fun i hi ↦
      hIntervals i hi ▸ hxValues i hi⟩
  · intro hx
    obtain ⟨hxFunction, hxValues⟩ := mem_realHalfOpenBox.mp hx
    exact mem_coordinateSubsetProduct.mpr ⟨hxFunction, fun i hi ↦
      (hIntervals i hi).symm ▸ hxValues i hi⟩

/-- Any finite coordinate-product basis made from half-open intervals is
contained in the native half-open box family. No countable choice is used. -/
theorem coordinateProductBasis_subset_realHalfOpenBoxes {I B : V}
    (hI : IsFinite I) (hB : B ⊆ (realHalfOpenIntervals : V)) :
    coordinateProductBasis (reals : V) I B ⊆ realHalfOpenBoxes I := by
  intro U hU
  obtain ⟨K, hK, rfl⟩ := mem_coordinateProductBasis.mp hU
  have hKIntervals : K ∈ (realHalfOpenIntervals : V) ^ I :=
    mem_function_of_mem_function_of_subset hK hB
  obtain ⟨a, ha, b, hb, hEq⟩ := exists_realBox_of_coordinateIntervalFamily hI hKIntervals
  exact mem_realHalfOpenBoxes.mpr (Or.inr ⟨a, ha, b, hb, hEq⟩)

end LO.FirstOrder.SetTheory
