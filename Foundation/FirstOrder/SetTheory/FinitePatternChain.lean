module

public import Foundation.FirstOrder.SetTheory.FinitePatternRealization

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Any small subset of the union of a regular-length increasing chain is
already contained in one stage. Empty subsets are included. -/
theorem small_subset_captured_by_chain (hAC : HasChoice V) {F θ Y A : V}
    (hθ : IsCardinal θ) (hr : IsRegular θ) (hω : (ω : V) ⊆ θ)
    (hf : F ∈ Y ^ θ)
    (hInc : ∀ i ∈ θ, ∀ j ∈ θ, i ⊆ j → F ‘ i ⊆ F ‘ j)
    (hA : A ⊆ ⋃ˢ range F) (hSmall : A <# θ) :
    ∃ i ∈ θ, A ⊆ F ‘ i := by
  obtain ⟨α,hα,e,he⟩ := exists_small_ordinal_enumeration hθ.1 hSmall
  have hTotal : ∀ a ∈ α, ∃ i ∈ θ, e ‘ a ∈ F ‘ i := by
    intro a ha
    have hx := hA _ (range_subset_of_mem_function he.mem_function _ (value_mem_range he.mem_function ha))
    obtain ⟨B,hB,hxB⟩ := mem_sUnion_iff.mp hx
    obtain ⟨i,hiB⟩ := mem_range_iff.mp hB
    exact ⟨i,(mem_of_mem_functions hf hiB).1,(value_eq_of_kpair_mem hf hiB).symm ▸ hxB⟩
  obtain ⟨g,hg,hgSpec⟩ := hAC.select_definable_relation α θ (fun a i ↦ e ‘ a ∈ F ‘ i)
    (by definability) hTotal
  let δ := ⋃ˢ range g
  have hδ : δ ∈ θ := hr.sup_range_mem hθ hω hα hg
  refine ⟨δ,hδ,fun x hx ↦ ?_⟩
  obtain ⟨a,hax⟩ := mem_range_iff.mp (he.range_eq.symm ▸ hx)
  have ha := (mem_of_mem_functions he.mem_function hax).1
  have hi := range_subset_of_mem_function hg _ (value_mem_range hg ha)
  have hxStage : x ∈ F ‘ (g ‘ a) := value_eq_of_kpair_mem he.mem_function hax ▸ hgSpec a ha
  exact hInc _ hi δ hδ (subset_sUnion_of_mem (value_mem_range hg ha)) x hxStage

/-- Closure under all realizable finite color patterns on small domains,
with a separate small avoidance set. -/
def IsFinitePatternClosed (M X C r c θ : V) : Prop :=
  ∀ A ∈ subsetsBelowCardinality M θ, ∀ B ∈ subsetsBelowCardinality M θ,
    ∀ t ∈ C ^ subsetsOfCardinality A r,
      (∃ z ∈ X, RealizesFinitePattern c r ⟨A,⟨B,t⟩ₖ⟩ₖ z) →
      ∃ x ∈ M, RealizesFinitePattern c r ⟨A,⟨B,t⟩ₖ⟩ₖ x

instance IsFinitePatternClosed.definable (X C r c θ : V) :
    ℒₛₑₜ-predicate[V] (fun M ↦ IsFinitePatternClosed M X C r c θ) := by
  unfold IsFinitePatternClosed
  definability

/-- Successor stages supply witnesses; regularity makes the final union
closed even for domains spread across many stages. -/
theorem finitePatternClosed_union_chain (hAC : HasChoice V) {F θ Y X C r c : V}
    (hθ : IsCardinal θ) (hr : IsRegular θ) (hω : (ω : V) ⊆ θ)
    (hf : F ∈ Y ^ θ)
    (hInc : ∀ i ∈ θ, ∀ j ∈ θ, i ⊆ j → F ‘ i ⊆ F ‘ j)
    (hStep : ∀ i ∈ θ,
      ∀ A ∈ subsetsBelowCardinality (F ‘ i) θ,
      ∀ B ∈ subsetsBelowCardinality (F ‘ i) θ,
      ∀ t ∈ C ^ subsetsOfCardinality A r,
        (∃ z ∈ X, RealizesFinitePattern c r ⟨A,⟨B,t⟩ₖ⟩ₖ z) →
        ∃ x ∈ F ‘ (succ i), RealizesFinitePattern c r ⟨A,⟨B,t⟩ₖ⟩ₖ x) :
    IsFinitePatternClosed (⋃ˢ range F) X C r c θ := by
  intro A hA B hB t ht hReal
  have hAS := (mem_subsetsBelowCardinality_iff_of_isCardinal hθ).mp hA
  have hBS := (mem_subsetsBelowCardinality_iff_of_isCardinal hθ).mp hB
  have hSub : A ∪ B ⊆ ⋃ˢ range F := fun x hx ↦
    (mem_union_iff.mp hx).elim (hAS.1 x) (hBS.1 x)
  obtain ⟨i,hi,hCap⟩ := small_subset_captured_by_chain hAC hθ hr hω hf hInc hSub
    (hAC.union_cardLT hω hAS.2 hBS.2)
  have ha : A ∈ subsetsBelowCardinality (F ‘ i) θ :=
    (mem_subsetsBelowCardinality_iff_of_isCardinal hθ).mpr
      ⟨subset_trans (subset_union_left _ _) hCap,hAS.2⟩
  have hb : B ∈ subsetsBelowCardinality (F ‘ i) θ :=
    (mem_subsetsBelowCardinality_iff_of_isCardinal hθ).mpr
      ⟨subset_trans (subset_union_right _ _) hCap,hBS.2⟩
  obtain ⟨x,hx,hxr⟩ := hStep i hi A ha B hb t ht hReal
  have hs := (isLimitOrdinal_of_isCardinal_of_ω_subset hθ hω).succ_mem hi
  exact ⟨x,subset_sUnion_of_mem (value_mem_range hf hs) x hx,hxr⟩

/-- A union of at most ν stages of size at most ν still has size ν
when one of the stages already has that size. -/
theorem union_chain_cardEQ (hAC : HasChoice V) {F θ Y ν i : V}
    (hν : IsCardinal ν) (hων : (ω : V) ⊆ ν) (hθν : θ ≤# ν)
    (hf : F ∈ Y ^ θ) (hSize : ∀ j ∈ θ, F ‘ j ≤# ν)
    (hi : i ∈ θ) (hSeed : F ‘ i ≋ ν) : ⋃ˢ range F ≋ ν := by
  refine ⟨hAC.sUnion_cardLE_of_bound hν hων ((hAC.range_cardLE hf).trans hθν) ?_,
    hSeed.ge.trans (cardLE_of_subset (subset_sUnion_of_mem (value_mem_range hf hi)))⟩
  intro A hA
  obtain ⟨j,hjA⟩ := mem_range_iff.mp hA
  exact value_eq_of_kpair_mem hf hjA ▸ hSize j (mem_of_mem_functions hf hjA).1

end LO.FirstOrder.SetTheory
