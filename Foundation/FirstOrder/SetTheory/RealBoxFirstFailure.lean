module

public import Foundation.FirstOrder.SetTheory.RealBoxIntersections
public import Foundation.FirstOrder.SetTheory.FiniteSetInduction

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A difference slab is assigned to the first coordinate where the
second box fails. Earlier coordinates satisfy the second box's bounds. -/
noncomputable def realBoxFirstFailurePiece (n a b c d i : V) : V :=
  {x ∈ realHalfOpenBox n a b;
    x ‘ i ∉ realHalfOpenInterval (c ‘ i) (d ‘ i) ∧
    ∀ j ∈ i, x ‘ j ∈ realHalfOpenInterval (c ‘ j) (d ‘ j)}

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem mem_realBoxFirstFailurePiece {n a b c d i x : V} :
    x ∈ realBoxFirstFailurePiece n a b c d i ↔
      x ∈ realHalfOpenBox n a b ∧
      x ‘ i ∉ realHalfOpenInterval (c ‘ i) (d ‘ i) ∧
      ∀ j ∈ i, x ‘ j ∈ realHalfOpenInterval (c ‘ j) (d ‘ j) := mem_sep_iff

/-- Every difference point has one first-failure coordinate. -/
theorem mem_realBox_difference_iff_firstFailure {n a b c d x : V}
    (hn : n ∈ (ω : V)) :
    x ∈ realHalfOpenBox n a b \ realHalfOpenBox n c d ↔
      ∃ i ∈ n, x ∈ realBoxFirstFailurePiece n a b c d i := by
  classical
  constructor
  · intro hx
    obtain ⟨hxAB, hxCD⟩ := mem_sdiff_iff.mp hx
    have hxR := (mem_realHalfOpenBox.mp hxAB).1
    have hBad : ∃ i ∈ n, x ‘ i ∉ realHalfOpenInterval (c ‘ i) (d ‘ i) := by
      by_contra h
      apply hxCD
      exact mem_realHalfOpenBox.mpr ⟨hxR, fun i hi ↦ by
        by_contra hBad; exact h ⟨i, hi, hBad⟩⟩
    obtain ⟨k, hk, hkBad⟩ := hBad
    obtain ⟨i, hiOrd, ⟨hi, hiBad⟩, hLeast⟩ := exists_least_ordinal_of_exists
      (fun i ↦ i ∈ n ∧ x ‘ i ∉ realHalfOpenInterval (c ‘ i) (d ‘ i))
      (by definability) ⟨k, IsOrdinal.nat (IsOrdinal.ω.transitive _ hn _ hk), hk, hkBad⟩
    refine ⟨i, hi, mem_realBoxFirstFailurePiece.mpr ⟨hxAB, hiBad, ?_⟩⟩
    intro j hj
    by_contra hjBad
    have hjn : j ∈ n := (IsOrdinal.nat hn).transitive _ hi _ hj
    have hij := hLeast j (IsOrdinal.nat (IsOrdinal.ω.transitive _ hn _ hjn)) ⟨hjn, hjBad⟩
    exact mem_irrefl j (hij j hj)
  · rintro ⟨i, hi, hx⟩
    obtain ⟨hxAB, hBad, _⟩ := mem_realBoxFirstFailurePiece.mp hx
    exact mem_sdiff_iff.mpr ⟨hxAB, fun hxCD ↦ hBad ((mem_realHalfOpenBox.mp hxCD).2 i hi)⟩

theorem realBoxFirstFailurePiece_disjoint {n a b c d i j : V}
    (hn : n ∈ (ω : V)) (hi : i ∈ n) (hj : j ∈ n) (hne : i ≠ j) :
    realBoxFirstFailurePiece n a b c d i ∩ realBoxFirstFailurePiece n a b c d j = ∅ := by
  ext x
  constructor
  · intro hx
    obtain ⟨hxi, hxj⟩ := mem_inter_iff.mp hx
    obtain ⟨_, hiBad, hiEarlier⟩ := mem_realBoxFirstFailurePiece.mp hxi
    obtain ⟨_, hjBad, hjEarlier⟩ := mem_realBoxFirstFailurePiece.mp hxj
    rcases IsOrdinal.ω.trichotomy i (IsOrdinal.ω.transitive _ hn _ hi)
      j (IsOrdinal.ω.transitive _ hn _ hj) with hij | he | hji
    · exact False.elim (hiBad (hjEarlier i hij))
    · exact False.elim (hne he)
    · exact False.elim (hjBad (hiEarlier j hji))
  · intro hx; exact False.elim (not_mem_empty hx)

end LO.FirstOrder.SetTheory
