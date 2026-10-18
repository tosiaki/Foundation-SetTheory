module

public import Foundation.FirstOrder.SetTheory.RealFiniteProductApproximation
public import Foundation.FirstOrder.SetTheory.RealBoxSideLengths
public import Foundation.FirstOrder.SetTheory.RealClosedBoxes
public import Foundation.FirstOrder.SetTheory.RealOpenBoxes

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Coordinatewise addition is an internal tuple, obtained by definable
replacement without choosing coordinate witnesses. -/
theorem exists_realCoordinate_add {I a g : V} (ha : a ∈ realCoordinateSpace I)
    (hg : ∀ i ∈ I, g ‘ i ∈ (reals : V)) :
    ∃ b ∈ realCoordinateSpace I, ∀ i ∈ I, b ‘ i = realAdd (a ‘ i) (g ‘ i) := by
  obtain ⟨b, hb, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    I reals (fun i ↦ realAdd (a ‘ i) (g ‘ i)) (by definability) (by
      intro i hi
      exact realAdd_mem_reals
        (range_subset_of_mem_function ha _ (value_mem_range ha hi)) (hg i hi))
  exact ⟨b, hb, fun i hi ↦ value_eq_of_kpair_mem hb ((hGraph i hi _).mpr rfl)⟩

/-- Coordinatewise subtraction is an internal tuple in ZF. -/
theorem exists_realCoordinate_sub {I a g : V} (ha : a ∈ realCoordinateSpace I)
    (hg : ∀ i ∈ I, g ‘ i ∈ (reals : V)) :
    ∃ b ∈ realCoordinateSpace I, ∀ i ∈ I, b ‘ i = realAdd (a ‘ i) (realNeg (g ‘ i)) := by
  obtain ⟨b, hb, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    I reals (fun i ↦ realAdd (a ‘ i) (realNeg (g ‘ i))) (by definability) (by
      intro i hi
      exact realAdd_mem_reals
        (range_subset_of_mem_function ha _ (value_mem_range ha hi))
        (realNeg_mem_reals (hg i hi)))
  exact ⟨b, hb, fun i hi ↦ value_eq_of_kpair_mem hb ((hGraph i hi _).mpr rfl)⟩

theorem realHalfOpenSideLength_add_positive {a g : V}
    (ha : a ∈ (reals : V)) (hg : realLT realZero g) :
    realHalfOpenSideLength a (realAdd a g) = g := by
  classical
  have hlt : realLT a (realAdd a g) := by
    simpa only [realAdd_zero_right ha] using realLT_add_left ha hg
  rw [realHalfOpenSideLength, if_pos hlt, realAdd_add_left_neg ha hg.2.1]

theorem realHalfOpenSideLength_sub_positive {b g : V}
    (hb : b ∈ (reals : V)) (hg : realLT realZero g) :
    realHalfOpenSideLength (realAdd b (realNeg g)) b = g := by
  classical
  have hn : realLT (realNeg g) realZero := by
    simpa only [realAdd_zero_left (realNeg_mem_reals hg.2.1),
      realAdd_right_neg hg.2.1] using realLT_add_right hg (realNeg_mem_reals hg.2.1)
  have hlt : realLT (realAdd b (realNeg g)) b := by
    simpa only [realAdd_zero_right hb] using realLT_add_left hb hn
  rw [realHalfOpenSideLength, if_pos hlt,
    realNeg_add hb (realNeg_mem_reals hg.2.1), realNeg_neg hg.2.1,
    ← realAdd_assoc hb (realNeg_mem_reals hb) hg.2.1,
    realAdd_right_neg hb, realAdd_zero_left hg.2.1]

/-- A nonempty half-open box has an inner half-open box whose closed
envelope still lies inside it and loses arbitrarily little volume. The
finite product estimate includes the empty coordinate product uniformly. -/
theorem exists_realHalfOpenBox_inner_volume_approximation {n a b ε : V}
    (hn : n ∈ (ω : V)) (ha : a ∈ realCoordinateSpace n)
    (hb : b ∈ realCoordinateSpace n) (hne : realHalfOpenBox n a b ≠ ∅)
    (hε : realLT realZero ε) :
    ∃ u ∈ realCoordinateSpace n,
      realHalfOpenBox n a u ⊆ realClosedBox n a u ∧
      realClosedBox n a u ⊆ realHalfOpenBox n a b ∧
      realLT (realBoxVolume n a b) (realAdd (realBoxVolume n a u) ε) := by
  classical
  have hBounds : ∀ i ∈ n, realLT (a ‘ i) (b ‘ i) :=
    (realHalfOpenBox_nonempty_iff ha).mp (ne_empty_iff_isNonempty.mp hne)
  obtain ⟨f, p, hp, hTerms, hVolume⟩ := exists_realBoxSideLengthSequence hn ha hb
  have hProduct : HasRealFiniteProduct f n (realBoxVolume n a b) := ⟨hn, p, hp, hVolume⟩
  have hPositive : ∀ i ∈ n, realLT realZero (f ‘ i) := by
    intro i hi
    rw [hTerms i hi, realHalfOpenSideLength, if_pos (hBounds i hi)]
    exact (realLT_iff_realZero_LT_add_neg (hBounds i hi).1 (hBounds i hi).2.1).mp (hBounds i hi)
  obtain ⟨g, hg, w, hw, hSmaller, hApprox⟩ :=
    hProduct.exists_lower_approximation hPositive hε
  have hgValues : ∀ i ∈ n, g ‘ i ∈ (reals : V) := fun i hi ↦
    range_subset_of_mem_function hg _ (value_mem_range hg (IsOrdinal.ω.transitive _ hn _ hi))
  obtain ⟨u, hu, hValues⟩ := exists_realCoordinate_add ha hgValues
  have hUpper : ∀ i ∈ n, realLT (u ‘ i) (b ‘ i) := by
    intro i hi
    have hai := (hBounds i hi).1
    have hbi := (hBounds i hi).2.1
    have hSmall := (hSmaller i hi).2
    rw [hTerms i hi, realHalfOpenSideLength, if_pos (hBounds i hi)] at hSmall
    have h := realLT_add_right hSmall hai
    rw [realAdd_neg_add_right hbi hai] at h
    simpa only [hValues i hi, realAdd_comm (hgValues i hi) hai] using h
  have hVol : realBoxVolume n a u = w :=
    realBoxVolume_eq_of_sideLength_product hn ha hg (by
      intro i hi
      rw [hValues i hi, realHalfOpenSideLength_add_positive (hBounds i hi).1 (hSmaller i hi).1]) hw
  refine ⟨u, hu, realHalfOpenBox_subset_realClosedBox n a u,
    realClosedBox_subset_realHalfOpenBox (fun i hi ↦ realLE_refl (hBounds i hi).1) hUpper, ?_⟩
  simpa only [hVol] using hApprox

/-- Moving only the lower faces outwards gives an open intermediate box
containing the original half-open box, with arbitrarily small volume cost. -/
theorem exists_realHalfOpenBox_outer_volume_approximation {n a b ε : V}
    (hn : n ∈ (ω : V)) (ha : a ∈ realCoordinateSpace n)
    (hb : b ∈ realCoordinateSpace n) (hne : realHalfOpenBox n a b ≠ ∅)
    (hε : realLT realZero ε) :
    ∃ l ∈ realCoordinateSpace n,
      realHalfOpenBox n a b ⊆ realOpenBox n l b ∧
      realOpenBox n l b ⊆ realHalfOpenBox n l b ∧
      realLT (realBoxVolume n l b) (realAdd (realBoxVolume n a b) ε) := by
  classical
  have hBounds : ∀ i ∈ n, realLT (a ‘ i) (b ‘ i) :=
    (realHalfOpenBox_nonempty_iff ha).mp (ne_empty_iff_isNonempty.mp hne)
  obtain ⟨f, p, hp, hTerms, hVolume⟩ := exists_realBoxSideLengthSequence hn ha hb
  have hProduct : HasRealFiniteProduct f n (realBoxVolume n a b) := ⟨hn, p, hp, hVolume⟩
  have hNonnegative : ∀ i ∈ n, realLE realZero (f ‘ i) := by
    intro i hi
    rw [hTerms i hi, realHalfOpenSideLength, if_pos (hBounds i hi)]
    exact realLE_of_realLT
      ((realLT_iff_realZero_LT_add_neg (hBounds i hi).1 (hBounds i hi).2.1).mp (hBounds i hi))
  obtain ⟨g, hg, w, hw, hGreater, hApprox⟩ :=
    hProduct.exists_upper_approximation hNonnegative hε
  have hgValues : ∀ i ∈ n, g ‘ i ∈ (reals : V) := fun i hi ↦
    range_subset_of_mem_function hg _ (value_mem_range hg (IsOrdinal.ω.transitive _ hn _ hi))
  obtain ⟨l, hl, hValues⟩ := exists_realCoordinate_sub hb hgValues
  have hLower : ∀ i ∈ n, realLT (l ‘ i) (a ‘ i) := by
    intro i hi
    have hai := (hBounds i hi).1
    have hbi := (hBounds i hi).2.1
    have hLarge := (hGreater i hi).2
    rw [hTerms i hi, realHalfOpenSideLength, if_pos (hBounds i hi)] at hLarge
    have h := realLT_add_right hLarge hai
    rw [realAdd_neg_add_right hbi hai] at h
    have hh := realLT_add_right h (realNeg_mem_reals (hgValues i hi))
    rw [realAdd_add_left_neg (hgValues i hi) hai] at hh
    simpa only [hValues i hi] using hh
  have hVol : realBoxVolume n l b = w :=
    realBoxVolume_eq_of_sideLength_product hn hl hg (by
      intro i hi
      rw [hValues i hi, realHalfOpenSideLength_sub_positive (hBounds i hi).2.1 (hGreater i hi).1]) hw
  refine ⟨l, hl, realHalfOpenBox_subset_realOpenBox hLower
    (fun i hi ↦ realLE_refl (hBounds i hi).2.1),
    realOpenBox_subset_realHalfOpenBox n l b, ?_⟩
  simpa only [hVol] using hApprox

end LO.FirstOrder.SetTheory
