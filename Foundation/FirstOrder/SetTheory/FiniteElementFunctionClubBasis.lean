module

public import Foundation.FirstOrder.SetTheory.FiniteFunctionTransport

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Countably many finitary outputs can be forced by a single element-valued
operation on every nonempty set. Choice supplies a cardinal presentation. -/
theorem exists_finiteElementFunction_compression (hAC : HasChoice V) {q X : V}
    (hX : IsNonempty X) (hq : q ∈ ((X ^ (ω : V)) ^ (finiteSubsets X))) :
    ∃ f ∈ X ^ (finiteSubsets X), ∀ a ⊆ X,
      IsClosedUnderFiniteElementFunction f a → IsClosedUnderCountableFiniteFunctions q a := by
  by_cases hFin : IsFinite X
  · have hTotal : ∀ t ∈ finiteSubsets X, ∃ y ∈ X, t ≠ X → y ∉ t := by
      intro t ht
      by_cases he : t = X
      · obtain ⟨x, hx⟩ := hX
        exact ⟨x, hx, fun h ↦ (h he).elim⟩
      · have hWitness : ∃ y ∈ X, y ∉ t := by
          by_contra hNo
          apply he
          apply subset_antisymm (mem_finiteSubsets.mp ht).1
          intro y hy
          by_contra hyt
          exact hNo ⟨y,hy,hyt⟩
        obtain ⟨y, hy, hyt⟩ := hWitness
        exact ⟨y, hy, fun _ ↦ hyt⟩
    obtain ⟨f, hf, hRule⟩ := hAC.select_definable_relation (finiteSubsets X) X
      (fun t y ↦ t ≠ X → y ∉ t) (by definability) hTotal
    refine ⟨f, hf, fun a ha hClosed ↦ ?_⟩
    have haFin : a ∈ finiteSubsets X := mem_finiteSubsets.mpr ⟨ha, hFin.of_subset ha⟩
    have he : a = X := by
      by_contra hne
      exact hRule a haFin hne (hClosed a (mem_finiteSubsets.mpr ⟨subset_refl a, hFin.of_subset ha⟩))
    subst a
    intro s hs n hn
    have hEnum := range_subset_of_mem_function hq _ (value_mem_range hq hs)
    exact range_subset_of_mem_function hEnum _ (value_mem_range hEnum hn)
  · obtain ⟨e, he⟩ := (hAC.card_spec X).2.exists_bijective
    exact finiteElementFunction_compression_transport he
      (fun r hr ↦ exists_finiteElementFunction_compression_on_cardinal hAC
        (hAC.card_spec X).1 (hAC.omega_subset_card_of_infinite hFin) hr) hq

/-- Every club on P_{aleph_1}(X), for nonempty X, contains a club defined by
closure under one function from finite subsets of X to elements of X. -/
theorem IsClubInSmallSubsets.exists_finite_element_function_subclub
    (hAC : HasChoice V) {C X : V}
    (hC : IsClubInSmallSubsets C X (hartogs (ω : V))) (hX : IsNonempty X) :
    ∃ f ∈ X ^ (finiteSubsets X),
      finiteElementFunctionClosedSets f X (hartogs (ω : V)) ⊆ C ∧
      IsClubInSmallSubsets (finiteElementFunctionClosedSets f X (hartogs (ω : V)))
        X (hartogs (ω : V)) := by
  obtain ⟨q, hq, hsub, _⟩ := hC.exists_countable_finite_function_subclub hAC hX
  obtain ⟨f, hf, hCompress⟩ := exists_finiteElementFunction_compression hAC hX hq
  refine ⟨f, hf, ?_, finiteElementFunctionClosedSets_club hAC (hartogs_isCardinal _)
    (hAC.hartogs_isRegular isCardinal_ω (subset_refl _))
    (hartogs_least_cardinal_above_of_isCardinal isCardinal_ω).2.1 hf⟩
  intro a ha
  obtain ⟨haP, haClosed⟩ := mem_finiteElementFunctionClosedSets.mp ha
  exact hsub a (mem_countableFiniteFunctionClosedSets.mpr
    ⟨haP, hCompress a (mem_subsetsBelowCardinality.mp haP).1 haClosed⟩)

end LO.FirstOrder.SetTheory
