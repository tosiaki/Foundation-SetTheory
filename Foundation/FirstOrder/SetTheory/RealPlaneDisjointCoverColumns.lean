module

public import Foundation.FirstOrder.SetTheory.RealPlaneFiniteCoverSections
public import Foundation.FirstOrder.SetTheory.OuterMeasureExtendedDisjointSeries

@[expose] public section
namespace LO.FirstOrder.SetTheory
open Classical
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- On a nonempty common base cell, disjoint plane rectangles have disjoint
active vertical intervals. Nonemptiness is essential: the empty cell is
contained in every base even when the rectangles are horizontally separated. -/
theorem realPlaneFiniteRectangle_activeVerticals_disjoint {a b N D : V}
    (hDisjoint : ∀ i ∈ N, ∀ j ∈ N, i ≠ j →
      realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i) ∩
        realHalfOpenBox (2 : V) (a ‘ j) (b ‘ j) = ∅)
    (hD : IsNonempty D) :
    ∀ i ∈ N, ∀ j ∈ N, i ≠ j →
      D ⊆ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)) →
      D ⊆ realHalfOpenInterval ((a ‘ j) ‘ (0 : V)) ((b ‘ j) ‘ (0 : V)) →
      realHalfOpenInterval ((a ‘ i) ‘ (1 : V)) ((b ‘ i) ‘ (1 : V)) ∩
        realHalfOpenInterval ((a ‘ j) ‘ (1 : V)) ((b ‘ j) ‘ (1 : V)) = ∅ := by
  obtain ⟨x, hx⟩ := hD
  intro i hi j hj hij hInI hInJ
  ext y
  constructor
  · intro hy
    obtain ⟨hyI, hyJ⟩ := mem_inter_iff.mp hy
    have hPoint : realPlanePoint x y ∈
        realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i) ∩ realHalfOpenBox (2 : V) (a ‘ j) (b ‘ j) :=
      mem_inter_iff.mpr ⟨mem_realPlanePoint_realHalfOpenBox.mpr ⟨hInI x hx, hyI⟩,
        mem_realPlanePoint_realHalfOpenBox.mpr ⟨hInJ x hx, hyJ⟩⟩
    rw [hDisjoint i hi j hj hij] at hPoint
    exact False.elim (not_mem_empty hPoint)
  · intro hy
    exact False.elim (not_mem_empty hy)

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem selected_vertical_definable (a b N D : V) :
    ℒₛₑₜ-function₁[V] (fun i ↦ if i ∈ N ∧
      D ⊆ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)) then
        realHalfOpenInterval ((a ‘ i) ‘ (1 : V)) ((b ‘ i) ‘ (1 : V)) else ∅) := by
  have hd : ℒₛₑₜ-relation[V] (fun z i ↦
    ((i ∈ N ∧ D ⊆ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V))) ∧
      z = realHalfOpenInterval ((a ‘ i) ‘ (1 : V)) ((b ‘ i) ‘ (1 : V))) ∨
    (¬ (i ∈ N ∧ D ⊆ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V))) ∧ z = ∅)) := by
    definability
  apply hd.of_iff
  intro v
  dsimp
  split <;> simp_all

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem selected_vertical_sequence {a b N D : V} :
    ∃ f ∈ (℘ (reals : V)) ^ (ω : V), ∀ i ∈ (ω : V), f ‘ i = if i ∈ N ∧
      D ⊆ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)) then
        realHalfOpenInterval ((a ‘ i) ‘ (1 : V)) ((b ‘ i) ‘ (1 : V)) else ∅ := by
  obtain ⟨f, hf, hGraph⟩ := graph_exists_mem_function_of_definableFunction ω (℘ (reals : V))
    (fun i ↦ if i ∈ N ∧ D ⊆ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)) then
      realHalfOpenInterval ((a ‘ i) ‘ (1 : V)) ((b ‘ i) ‘ (1 : V)) else ∅)
    (selected_vertical_definable a b N D) (by
      intro i _
      dsimp
      split
      · exact mem_power_iff.mpr (fun y hy ↦ (mem_realHalfOpenInterval.mp hy).1)
      · exact empty_mem_power reals)
  exact ⟨f, hf, fun i hi ↦ value_eq_of_kpair_mem hf ((hGraph i hi _).mpr rfl)⟩

/-- The finite prefix of selected vertical intervals is precisely the
canonical column. This identity is valid without disjointness or nonemptiness. -/
theorem realPlaneFiniteRectangle_column_eq_selected_partialUnion {a b N D f : V}
    (hN : N ∈ (ω : V))
    (hVal : ∀ i ∈ (ω : V), f ‘ i = if i ∈ N ∧
      D ⊆ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)) then
        realHalfOpenInterval ((a ‘ i) ‘ (1 : V)) ((b ‘ i) ‘ (1 : V)) else ∅) :
    realPlaneFiniteRectangleColumn a b N D = subsetSequencePartialUnion reals f N := by
  ext y
  constructor
  · intro hy
    obtain ⟨i, hi, hIn, hy⟩ := mem_realPlaneFiniteRectangleColumn.mp hy
    refine mem_subsetSequencePartialUnion.mpr ⟨(mem_realHalfOpenInterval.mp hy).1, i, hi, ?_⟩
    rw [hVal i (IsOrdinal.ω.transitive _ hN _ hi), if_pos ⟨hi, hIn⟩]
    exact hy
  · intro hy
    obtain ⟨_, i, hi, hy⟩ := mem_subsetSequencePartialUnion.mp hy
    rw [hVal i (IsOrdinal.ω.transitive _ hN _ hi)] at hy
    split at hy
    · next hActive => exact mem_realPlaneFiniteRectangleColumn.mpr ⟨i, hi, hActive.2, hy⟩
    · exact False.elim (not_mem_empty hy)

private theorem selected_vertical_measurable {μ a b N D f : V}
    (hμ : IsOuterMeasureOn μ (reals : V))
    (hIntervals : ∀ I ∈ (realHalfOpenIntervals : V), IsOuterMeasureMeasurable μ reals I)
    (ha : a ∈ realCoordinateSpace (2 : V) ^ N)
    (hb : b ∈ realCoordinateSpace (2 : V) ^ N)
    (hVal : ∀ i ∈ (ω : V), f ‘ i = if i ∈ N ∧
      D ⊆ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)) then
        realHalfOpenInterval ((a ‘ i) ‘ (1 : V)) ((b ‘ i) ‘ (1 : V)) else ∅) :
    ∀ i ∈ (ω : V), IsOuterMeasureMeasurable μ reals (f ‘ i) := by
  intro i hi
  rw [hVal i hi]
  split
  · next hActive =>
    have hai := range_subset_of_mem_function ha _ (value_mem_range ha hActive.1)
    have hbi := range_subset_of_mem_function hb _ (value_mem_range hb hActive.1)
    exact hIntervals _ (mem_realHalfOpenIntervals.mpr ⟨_,
      range_subset_of_mem_function hai _ (value_mem_range hai (by simp : (1 : V) ∈ (2 : V))), _,
      range_subset_of_mem_function hbi _ (value_mem_range hbi (by simp : (1 : V) ∈ (2 : V))), rfl⟩)
  · exact hμ.empty_measurable

private theorem selected_vertical_disjoint {a b N D f : V}
    (hDisjoint : ∀ i ∈ N, ∀ j ∈ N, i ≠ j →
      realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i) ∩
        realHalfOpenBox (2 : V) (a ‘ j) (b ‘ j) = ∅)
    (hD : IsNonempty D)
    (hVal : ∀ i ∈ (ω : V), f ‘ i = if i ∈ N ∧
      D ⊆ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)) then
        realHalfOpenInterval ((a ‘ i) ‘ (1 : V)) ((b ‘ i) ‘ (1 : V)) else ∅) :
    ∀ i ∈ (ω : V), ∀ j ∈ (ω : V), i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅ := by
  intro i hi j hj hij
  rw [hVal i hi, hVal j hj]
  split_ifs with hI hJ
  · exact realPlaneFiniteRectangle_activeVerticals_disjoint hDisjoint hD
      i hI.1 j hJ.1 hij hI.2 hJ.2
  · exact inter_empty _
  · exact empty_inter _
  · exact inter_empty _

/-- Exact column mass for an indexed-disjoint rectangle family on a
nonempty common cell. The zero-padded height row is the same row used by
the finite cover estimate. Its running sum equals the actual column mass;
there is no assumed finite integration formula or internal choice premise. -/
theorem IsOuterMeasureOn.realPlaneFiniteRectangle_column_eq_height_partialSum
    {μ a b N D s p : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hIntervals : ∀ I ∈ (realHalfOpenIntervals : V), IsOuterMeasureMeasurable μ reals I)
    (hN : N ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace (2 : V) ^ N)
    (hb : b ∈ realCoordinateSpace (2 : V) ^ N)
    (hDisjoint : ∀ i ∈ N, ∀ j ∈ N, i ≠ j →
      realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i) ∩
        realHalfOpenBox (2 : V) (a ‘ j) (b ‘ j) = ∅)
    (hD : IsNonempty D) (hp : IsRealPartialSumSequence s p)
    (hTerms : ∀ i ∈ (ω : V), s ‘ i = if i ∈ N ∧
      D ⊆ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)) then
        μ ‘ (realHalfOpenInterval ((a ‘ i) ‘ (1 : V)) ((b ‘ i) ‘ (1 : V))) else realZero) :
    μ ‘ (realPlaneFiniteRectangleColumn a b N D) = p ‘ N := by
  obtain ⟨f, hf, hVal⟩ := selected_vertical_sequence (a := a) (b := b) (N := N) (D := D)
  have hMeas := selected_vertical_measurable hμ hIntervals ha hb hVal
  have hDisj := selected_vertical_disjoint hDisjoint hD hVal
  have hMass : ∀ i ∈ (ω : V), s ‘ i = μ ‘ (f ‘ i) := by
    intro i hi
    rw [hTerms i hi, hVal i hi]
    split
    · rfl
    · exact hμ.2.1.symm
  have hNonneg : ∀ i ∈ (ω : V), realLE realZero (s ‘ i) := by
    intro i hi
    have hZero := zero_extendedNonnegativeRealLE (hμ.value_mem (hMeas i hi).1)
    rw [← hMass i hi] at hZero
    exact hZero.to_realLE (range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hi))
  have hExact := hμ.partialSum_eq_partialUnion hMeas hDisj (hp.to_extended_partial hNonneg) hMass N hN
  rw [← realPlaneFiniteRectangle_column_eq_selected_partialUnion hN hVal] at hExact
  exact hExact.symm

/-- Enclosing all indexed rectangles in one plane box encloses every active
column in the enclosing box's vertical interval, provided the cell is nonempty.
No disjointness is needed for this geometric containment. -/
theorem realPlaneFiniteRectangle_column_subset_vertical_of_box_containment {a b N D c d : V}
    (hD : IsNonempty D)
    (hContained : ∀ i ∈ N, realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i) ⊆ realHalfOpenBox (2 : V) c d) :
    realPlaneFiniteRectangleColumn a b N D ⊆ realHalfOpenInterval (c ‘ (1 : V)) (d ‘ (1 : V)) := by
  obtain ⟨x, hx⟩ := hD
  intro y hy
  obtain ⟨i, hi, hIn, hy⟩ := mem_realPlaneFiniteRectangleColumn.mp hy
  have hPoint := hContained i hi _ (mem_realPlanePoint_realHalfOpenBox.mpr ⟨hIn x hx, hy⟩)
  exact (mem_realPlanePoint_realHalfOpenBox.mp hPoint).2

/-- An enclosing scalar interval caps the exact height-row total.
The containment and exact column identity are explicit, so this order step
does not assert a cap for overlapping rectangle majorants. -/
theorem IsOuterMeasureOn.realPlaneFiniteRectangle_height_total_le_interval_mass
    {μ a b N D p I : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hMass : ∀ l ∈ (reals : V), ∀ u ∈ (reals : V),
      μ ‘ (realHalfOpenInterval l u) = realHalfOpenSideLength l u)
    (hI : I ∈ (realHalfOpenIntervals : V))
    (hExact : μ ‘ (realPlaneFiniteRectangleColumn a b N D) = p ‘ N)
    (hWithin : realPlaneFiniteRectangleColumn a b N D ⊆ I) : realLE (p ‘ N) (μ ‘ I) := by
  have hIR : μ ‘ I ∈ (reals : V) := by
    obtain ⟨l, hl, u, hu, rfl⟩ := mem_realHalfOpenIntervals.mp hI
    rw [hMass l hl u hu]
    exact realHalfOpenSideLength_mem_reals hl hu
  have hBound := hμ.2.2.1 _ (show realPlaneFiniteRectangleColumn a b N D ⊆ (reals : V) from sep_subset)
    I (realHalfOpenIntervals_isSemiring.1 I hI) hWithin
  rw [hExact] at hBound
  exact hBound.to_realLE hIR

/-- Exact height-row total capped by the clipped height of an enclosing
plane box. This uses indexed disjointness and nonempty-cell geometry; the
overlapping finite-cover majorant is not substituted for the actual mass. -/
theorem IsOuterMeasureOn.realPlaneFiniteRectangle_height_total_le_enclosing_height
    {μ a b N D s p c d : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hIntervals : ∀ I ∈ (realHalfOpenIntervals : V), IsOuterMeasureMeasurable μ reals I)
    (hMass : ∀ l ∈ (reals : V), ∀ u ∈ (reals : V),
      μ ‘ (realHalfOpenInterval l u) = realHalfOpenSideLength l u)
    (hN : N ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace (2 : V) ^ N)
    (hb : b ∈ realCoordinateSpace (2 : V) ^ N)
    (hc : c ∈ realCoordinateSpace (2 : V)) (hd : d ∈ realCoordinateSpace (2 : V))
    (hDisjoint : ∀ i ∈ N, ∀ j ∈ N, i ≠ j →
      realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i) ∩
        realHalfOpenBox (2 : V) (a ‘ j) (b ‘ j) = ∅)
    (hD : IsNonempty D) (hp : IsRealPartialSumSequence s p)
    (hTerms : ∀ i ∈ (ω : V), s ‘ i = if i ∈ N ∧
      D ⊆ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)) then
        μ ‘ (realHalfOpenInterval ((a ‘ i) ‘ (1 : V)) ((b ‘ i) ‘ (1 : V))) else realZero)
    (hContained : ∀ i ∈ N, realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i) ⊆ realHalfOpenBox (2 : V) c d) :
    realLE (p ‘ N) (realHalfOpenSideLength (c ‘ (1 : V)) (d ‘ (1 : V))) := by
  have hc1 := range_subset_of_mem_function hc _ (value_mem_range hc (by simp : (1 : V) ∈ (2 : V)))
  have hd1 := range_subset_of_mem_function hd _ (value_mem_range hd (by simp : (1 : V) ∈ (2 : V)))
  have hI : realHalfOpenInterval (c ‘ (1 : V)) (d ‘ (1 : V)) ∈ (realHalfOpenIntervals : V) :=
    mem_realHalfOpenIntervals.mpr ⟨_, hc1, _, hd1, rfl⟩
  have hExact := hμ.realPlaneFiniteRectangle_column_eq_height_partialSum
    hIntervals hN ha hb hDisjoint hD hp hTerms
  have hBound := hμ.realPlaneFiniteRectangle_height_total_le_interval_mass hMass hI hExact
    (realPlaneFiniteRectangle_column_subset_vertical_of_box_containment hD hContained)
  rwa [hMass _ hc1 _ hd1] at hBound

end LO.FirstOrder.SetTheory
