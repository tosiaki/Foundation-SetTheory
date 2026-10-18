module

public import Foundation.FirstOrder.SetTheory.RealBoxCoordinateConstraints

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

noncomputable def realBoxLowerFailure (n a b c d i : V) : V :=
  (realHalfOpenBox n a b ∩ realCoordinateConstraint n i c d) ∩
    realCoordinateConstraint n {i} a c

noncomputable def realBoxUpperFailure (n a b c d i : V) : V :=
  (realHalfOpenBox n a b ∩ realCoordinateConstraint n i c d) ∩
    realCoordinateConstraint n {i} d b

theorem mem_realCoordinateConstraint_singleton {n a b i x : V} :
    x ∈ realCoordinateConstraint n {i} a b ↔ x ∈ realCoordinateSpace n ∧
      x ‘ i ∈ realHalfOpenInterval (a ‘ i) (b ‘ i) := by
  simp [mem_realCoordinateConstraint]

theorem mem_realBoxLowerFailure {n a b c d i x : V} (hi : i ∈ n) :
    x ∈ realBoxLowerFailure n a b c d i ↔
      x ∈ realHalfOpenBox n a b ∧
      (∀ j ∈ i, x ‘ j ∈ realHalfOpenInterval (c ‘ j) (d ‘ j)) ∧ realLT (x ‘ i) (c ‘ i) := by
  simp only [realBoxLowerFailure, mem_inter_iff]
  rw [mem_realCoordinateConstraint_singleton]
  simp only [mem_realCoordinateConstraint]
  constructor
  · rintro ⟨⟨hx, ⟨_, hEarlier⟩⟩, ⟨_, hAt⟩⟩
    exact ⟨hx, hEarlier, (mem_realHalfOpenInterval.mp hAt).2.2⟩
  · rintro ⟨hx, hEarlier, hAt⟩
    obtain ⟨hxR, hCoords⟩ := mem_realHalfOpenBox.mp hx
    exact ⟨⟨hx, hxR, hEarlier⟩, hxR, mem_realHalfOpenInterval.mpr
      ⟨(hCoords i hi |> mem_realHalfOpenInterval.mp).1,
        (hCoords i hi |> mem_realHalfOpenInterval.mp).2.1, hAt⟩⟩

theorem mem_realBoxUpperFailure {n a b c d i x : V} (hi : i ∈ n) :
    x ∈ realBoxUpperFailure n a b c d i ↔
      x ∈ realHalfOpenBox n a b ∧
      (∀ j ∈ i, x ‘ j ∈ realHalfOpenInterval (c ‘ j) (d ‘ j)) ∧ realLE (d ‘ i) (x ‘ i) := by
  simp only [realBoxUpperFailure, mem_inter_iff]
  rw [mem_realCoordinateConstraint_singleton]
  simp only [mem_realCoordinateConstraint]
  constructor
  · rintro ⟨⟨hx, ⟨_, hEarlier⟩⟩, ⟨_, hAt⟩⟩
    exact ⟨hx, hEarlier, (mem_realHalfOpenInterval.mp hAt).2.1⟩
  · rintro ⟨hx, hEarlier, hAt⟩
    obtain ⟨hxR, hCoords⟩ := mem_realHalfOpenBox.mp hx
    exact ⟨⟨hx, hxR, hEarlier⟩, hxR, mem_realHalfOpenInterval.mpr
      ⟨(hCoords i hi |> mem_realHalfOpenInterval.mp).1, hAt,
        (hCoords i hi |> mem_realHalfOpenInterval.mp).2.2⟩⟩

theorem realBoxFailure_sides_mem {n a b c d i : V} (hn : n ∈ (ω : V)) (hi : i ∈ n)
    (ha : a ∈ realCoordinateSpace n) (hb : b ∈ realCoordinateSpace n)
    (hc : c ∈ realCoordinateSpace n) (hd : d ∈ realCoordinateSpace n) :
    realBoxLowerFailure n a b c d i ∈ realHalfOpenBoxes n ∧
      realBoxUpperFailure n a b c d i ∈ realHalfOpenBoxes n := by
  have hiSub : i ⊆ n := (IsOrdinal.nat hn).transitive _ hi
  have hSingle : ({i} : V) ⊆ n := by
    intro j hj
    have he : j = i := by simpa using hj
    subst j
    exact hi
  have hBase : realHalfOpenBox n a b ∈ realHalfOpenBoxes n :=
    mem_realHalfOpenBoxes.mpr (Or.inr ⟨a, ha, b, hb, rfl⟩)
  have hPrefix := realHalfOpenBoxes_coordinateRestriction_mem hiSub hBase hc hd
  exact ⟨realHalfOpenBoxes_coordinateRestriction_mem hSingle hPrefix ha hc,
    realHalfOpenBoxes_coordinateRestriction_mem hSingle hPrefix hd hb⟩

theorem realBoxFirstFailurePiece_eq_sides {n a b c d i : V} (hi : i ∈ n)
    (hc : c ∈ realCoordinateSpace n) (hd : d ∈ realCoordinateSpace n) :
    realBoxFirstFailurePiece n a b c d i =
      realBoxLowerFailure n a b c d i ∪ realBoxUpperFailure n a b c d i := by
  ext x
  simp only [mem_realBoxFirstFailurePiece, mem_union_iff,
    mem_realBoxLowerFailure hi, mem_realBoxUpperFailure hi]
  constructor
  · rintro ⟨hx, hBad, hEarlier⟩
    have hxR := (mem_realHalfOpenInterval.mp ((mem_realHalfOpenBox.mp hx).2 i hi)).1
    have hcR := range_subset_of_mem_function hc _ (value_mem_range hc hi)
    have hdR := range_subset_of_mem_function hd _ (value_mem_range hd hi)
    by_cases hcx : realLE (c ‘ i) (x ‘ i)
    · exact Or.inr ⟨hx, hEarlier, realLE_of_not_reverse_realLT hdR hxR
        (fun hxd ↦ hBad (mem_realHalfOpenInterval.mpr ⟨hxR, hcx, hxd⟩))⟩
    · exact Or.inl ⟨hx, hEarlier, realLT_of_not_reverse_realLE hxR hcR hcx⟩
  · intro hx
    rcases hx with ⟨hx, hEarlier, hLower⟩ | ⟨hx, hEarlier, hUpper⟩
    · exact ⟨hx, fun h ↦ realLT_not_reverse_realLE hLower
        (mem_realHalfOpenInterval.mp h).2.1, hEarlier⟩
    · exact ⟨hx, fun h ↦ realLT_not_reverse_realLE
        (mem_realHalfOpenInterval.mp h).2.2 hUpper, hEarlier⟩

theorem realBoxFailure_sides_disjoint {n a b c d i : V} (hi : i ∈ n)
    (hcd : realLT (c ‘ i) (d ‘ i)) :
    realBoxLowerFailure n a b c d i ∩ realBoxUpperFailure n a b c d i = ∅ := by
  ext x
  constructor
  · intro hx
    obtain ⟨hL, hU⟩ := mem_inter_iff.mp hx
    have hLower := (mem_realBoxLowerFailure hi |>.mp hL).2.2
    have hUpper := (mem_realBoxUpperFailure hi |>.mp hU).2.2
    exact False.elim (realLT_not_reverse_realLE hLower
      (realLE_trans (realLE_of_realLT hcd) hUpper))
  · intro hx; exact False.elim (not_mem_empty hx)

end LO.FirstOrder.SetTheory
