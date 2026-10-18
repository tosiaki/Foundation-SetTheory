module

public import Foundation.FirstOrder.SetTheory.RealPlaneBoxSequences
public import Foundation.FirstOrder.SetTheory.RealBoxIntersections

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Containment of a nonempty plane box implies containment of both scalar
component intervals. A point in the box supplies the other coordinate;
there is no endpoint selection or assertion about an empty representation. -/
theorem realPlaneBox_scalar_intervals_subset_of_nonempty {a b l u : V}
    (hNonempty : IsNonempty (realHalfOpenBox (2 : V) a b))
    (hSubset : realHalfOpenBox (2 : V) a b ⊆ realHalfOpenBox (2 : V) l u) :
    realHalfOpenInterval (a ‘ (0 : V)) (b ‘ (0 : V)) ⊆
      realHalfOpenInterval (l ‘ (0 : V)) (u ‘ (0 : V)) ∧
    realHalfOpenInterval (a ‘ (1 : V)) (b ‘ (1 : V)) ⊆
      realHalfOpenInterval (l ‘ (1 : V)) (u ‘ (1 : V)) := by
  obtain ⟨z, hz⟩ := hNonempty
  have hZero : z ‘ (0 : V) ∈ realHalfOpenInterval (a ‘ (0 : V)) (b ‘ (0 : V)) :=
    (mem_realHalfOpenBox.mp hz).2 (0 : V) (by simp)
  have hOne : z ‘ (1 : V) ∈ realHalfOpenInterval (a ‘ (1 : V)) (b ‘ (1 : V)) :=
    (mem_realHalfOpenBox.mp hz).2 (1 : V) (by simp)
  constructor
  · intro x hx
    exact (mem_realPlanePoint_realHalfOpenBox.mp
      (hSubset _ (mem_realPlanePoint_realHalfOpenBox.mpr ⟨hx, hOne⟩))).1
  · intro y hy
    exact (mem_realPlanePoint_realHalfOpenBox.mp
      (hSubset _ (mem_realPlanePoint_realHalfOpenBox.mpr ⟨hZero, hy⟩))).2

/-- Canonical endpoints make scalar containment valid even for an empty
box: both scalar component intervals are then the empty zero-zero interval. -/
theorem IsRealPlaneBoxEndpointPair.scalar_intervals_subset {C v l u : V}
    (hPair : IsRealPlaneBoxEndpointPair C v)
    (hSubset : C ⊆ realHalfOpenBox (2 : V) l u) :
    realHalfOpenInterval ((kpair.π₁ v) ‘ (0 : V)) ((kpair.π₂ v) ‘ (0 : V)) ⊆
      realHalfOpenInterval (l ‘ (0 : V)) (u ‘ (0 : V)) ∧
    realHalfOpenInterval ((kpair.π₁ v) ‘ (1 : V)) ((kpair.π₂ v) ‘ (1 : V)) ⊆
      realHalfOpenInterval (l ‘ (1 : V)) (u ‘ (1 : V)) := by
  rcases hPair with ⟨_, rfl⟩ | ⟨a, _, b, _, hNe, hBox, rfl⟩
  · simp only [kpair.π₁_kpair, kpair.π₂_kpair,
      realPlanePoint_value_zero, realPlanePoint_value_one]
    have hEmpty : realHalfOpenInterval (realZero : V) realZero = ∅ :=
      realHalfOpenInterval_eq_empty_of_not_lt
        (fun hlt ↦ realLT_not_reverse_realLE hlt (realLE_refl realZero_mem_reals))
    rw [hEmpty]
    exact ⟨empty_subset _, empty_subset _⟩
  · simp only [kpair.π₁_kpair, kpair.π₂_kpair]
    exact realPlaneBox_scalar_intervals_subset_of_nonempty
      (hBox ▸ ne_empty_iff_isNonempty.mp hNe) (by rwa [← hBox])

/-- Canonical endpoint sequences of a box family contained in a fixed plane
box have bounded component intervals at every index, including empty boxes.
The endpoint-pair graph has unique bounded witnesses, so even an infinite
index set requires no endpoint-choice or countable-choice premise. -/
theorem exists_realPlaneBoxEndpointSequences_bounded {I f l u : V}
    (hf : f ∈ realHalfOpenBoxes (2 : V) ^ I)
    (hSubset : ∀ i ∈ I, f ‘ i ⊆ realHalfOpenBox (2 : V) l u) :
    ∃ a ∈ realCoordinateSpace (2 : V) ^ I,
      ∃ b ∈ realCoordinateSpace (2 : V) ^ I,
        (∀ i ∈ I, f ‘ i = realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i)) ∧
        (∀ i ∈ I, realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)) ⊆
          realHalfOpenInterval (l ‘ (0 : V)) (u ‘ (0 : V))) ∧
        (∀ i ∈ I, realHalfOpenInterval ((a ‘ i) ‘ (1 : V)) ((b ‘ i) ‘ (1 : V)) ⊆
          realHalfOpenInterval (l ‘ (1 : V)) (u ‘ (1 : V))) := by
  obtain ⟨a, ha, b, hb, hBoxes, hPairs⟩ := exists_realPlaneBoxCanonicalEndpointSequences hf
  refine ⟨a, ha, b, hb, hBoxes, ?_, ?_⟩
  · intro i hi
    simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using
      ((hPairs i hi).scalar_intervals_subset (hSubset i hi)).1
  · intro i hi
    simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using
      ((hPairs i hi).scalar_intervals_subset (hSubset i hi)).2

/-- Clip an internally supplied family of plane boxes by one fixed box.
Intersection is a definable operation, so construction on any index set
does not select a family of intersection witnesses. -/
theorem exists_realPlaneBoxSequence_intersection {I f Q : V}
    (hf : f ∈ realHalfOpenBoxes (2 : V) ^ I)
    (hQ : Q ∈ realHalfOpenBoxes (2 : V)) :
    ∃ g ∈ realHalfOpenBoxes (2 : V) ^ I,
      (∀ i ∈ I, g ‘ i = (f ‘ i) ∩ Q) ∧
      ⋃ˢ range g = (⋃ˢ range f) ∩ Q ∧ (∀ i ∈ I, g ‘ i ⊆ Q) := by
  obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    I (realHalfOpenBoxes (2 : V)) (fun i ↦ (f ‘ i) ∩ Q) (by definability)
    (fun i hi ↦ realHalfOpenBoxes_inter_mem
      (range_subset_of_mem_function hf _ (value_mem_range hf hi)) hQ)
  have hVal i hi : g ‘ i = (f ‘ i) ∩ Q :=
    value_eq_of_kpair_mem hg ((hGraph i hi _).mpr rfl)
  refine ⟨g, hg, hVal, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
      obtain ⟨i, hiA⟩ := mem_range_iff.mp hA
      have hi := (mem_of_mem_functions hg hiA).1
      have hxG : x ∈ g ‘ i := (value_eq_of_kpair_mem hg hiA).symm ▸ hxA
      rw [hVal i hi] at hxG
      exact mem_inter_iff.mpr ⟨mem_sUnion_iff.mpr
        ⟨f ‘ i, value_mem_range hf hi, (mem_inter_iff.mp hxG).1⟩,
        (mem_inter_iff.mp hxG).2⟩
    · intro hx
      obtain ⟨hxF, hxQ⟩ := mem_inter_iff.mp hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hxF
      obtain ⟨i, hiA⟩ := mem_range_iff.mp hA
      have hi := (mem_of_mem_functions hf hiA).1
      have hxFi : x ∈ f ‘ i := (value_eq_of_kpair_mem hf hiA).symm ▸ hxA
      refine mem_sUnion_iff.mpr ⟨g ‘ i, value_mem_range hg hi, ?_⟩
      rw [hVal i hi]
      exact mem_inter_iff.mpr ⟨hxFi, hxQ⟩
  · intro i hi x hx
    rw [hVal i hi] at hx
    exact (mem_inter_iff.mp hx).2

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Pointwise clipping preserves indexed disjointness, including empty
terms and repeated empty boxes. -/
theorem realPlaneBoxSequence_intersection_disjoint {I f g Q : V}
    (hVal : ∀ i ∈ I, g ‘ i = (f ‘ i) ∩ Q)
    (hDisjoint : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅) :
    ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (g ‘ i) ∩ (g ‘ j) = ∅ := by
  intro i hi j hj hij
  ext x
  constructor
  · intro hx
    obtain ⟨hxi, hxj⟩ := mem_inter_iff.mp hx
    rw [hVal i hi] at hxi
    rw [hVal j hj] at hxj
    have hxSource : x ∈ (f ‘ i) ∩ (f ‘ j) :=
      mem_inter_iff.mpr ⟨(mem_inter_iff.mp hxi).1, (mem_inter_iff.mp hxj).1⟩
    rw [hDisjoint i hi j hj hij] at hxSource
    exact False.elim (not_mem_empty hxSource)
  · intro hx
    exact False.elim (not_mem_empty hx)

/-- A clipped indexed-disjoint box family has canonical endpoint sequences
bounded coordinatewise by the clipping box. The range union is the exact
intersection of the original range union with that box. This applies to
countable sequences without an internal choice premise. -/
theorem exists_realPlaneBoundedBoxSequences {I f l u : V}
    (hf : f ∈ realHalfOpenBoxes (2 : V) ^ I)
    (hl : l ∈ realCoordinateSpace (2 : V)) (hu : u ∈ realCoordinateSpace (2 : V))
    (hDisjoint : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅) :
    ∃ g ∈ realHalfOpenBoxes (2 : V) ^ I,
      ∃ a ∈ realCoordinateSpace (2 : V) ^ I,
        ∃ b ∈ realCoordinateSpace (2 : V) ^ I,
          (∀ i ∈ I, g ‘ i = (f ‘ i) ∩ realHalfOpenBox (2 : V) l u) ∧
          ⋃ˢ range g = (⋃ˢ range f) ∩ realHalfOpenBox (2 : V) l u ∧
          (∀ i ∈ I, g ‘ i ⊆ realHalfOpenBox (2 : V) l u) ∧
          (∀ i ∈ I, g ‘ i = realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i)) ∧
          (∀ i ∈ I, realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)) ⊆
            realHalfOpenInterval (l ‘ (0 : V)) (u ‘ (0 : V))) ∧
          (∀ i ∈ I, realHalfOpenInterval ((a ‘ i) ‘ (1 : V)) ((b ‘ i) ‘ (1 : V)) ⊆
            realHalfOpenInterval (l ‘ (1 : V)) (u ‘ (1 : V))) ∧
          (∀ i ∈ I, ∀ j ∈ I, i ≠ j → (g ‘ i) ∩ (g ‘ j) = ∅) := by
  obtain ⟨g, hg, hVal, hUnion, hWithin⟩ := exists_realPlaneBoxSequence_intersection hf
    (mem_realHalfOpenBoxes.mpr (Or.inr ⟨l, hl, u, hu, rfl⟩))
  obtain ⟨a, ha, b, hb, hBoxes, hBases, hVerticals⟩ :=
    exists_realPlaneBoxEndpointSequences_bounded hg hWithin
  exact ⟨g, hg, a, ha, b, hb, hVal, hUnion, hWithin, hBoxes, hBases, hVerticals,
    realPlaneBoxSequence_intersection_disjoint hVal hDisjoint⟩

end LO.FirstOrder.SetTheory
