module

public import Foundation.FirstOrder.SetTheory.RealBoxVolumeSplitting

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A coordinate cut in the closed interval between its endpoints gives a genuine
disjoint partition. Boundary cuts and empty boxes are allowed. -/
theorem realHalfOpenBox_coordinate_partition {I a b u l k : V}
    (hk : k ∈ I) (hAt : u ‘ k = l ‘ k)
    (hLower : realLE (a ‘ k) (u ‘ k)) (hUpper : realLE (u ‘ k) (b ‘ k))
    (hOff : ∀ i ∈ I, i ≠ k → u ‘ i = b ‘ i ∧ l ‘ i = a ‘ i) :
    realHalfOpenBox I a u ∪ realHalfOpenBox I l b = realHalfOpenBox I a b ∧
    realHalfOpenBox I a u ∩ realHalfOpenBox I l b = ∅ := by
  classical
  have hLeft : ∀ x, x ∈ realHalfOpenBox I a u ↔
      x ∈ realHalfOpenBox I a b ∧ realLT (x ‘ k) (u ‘ k) := by
    intro x
    constructor
    · intro hx
      obtain ⟨hxI, hCoords⟩ := mem_realHalfOpenBox.mp hx
      have hxk := mem_realHalfOpenInterval.mp (hCoords k hk)
      refine ⟨mem_realHalfOpenBox.mpr ⟨hxI, ?_⟩, hxk.2.2⟩
      intro i hi
      by_cases he : i = k
      · subst i
        exact mem_realHalfOpenInterval.mpr
          ⟨hxk.1, hxk.2.1, realLT_of_realLT_of_realLE hxk.2.2 hUpper⟩
      · simpa only [(hOff i hi he).1] using hCoords i hi
    · rintro ⟨hx, hlt⟩
      obtain ⟨hxI, hCoords⟩ := mem_realHalfOpenBox.mp hx
      refine mem_realHalfOpenBox.mpr ⟨hxI, ?_⟩
      intro i hi
      by_cases he : i = k
      · subst i
        have hxk := mem_realHalfOpenInterval.mp (hCoords k hk)
        exact mem_realHalfOpenInterval.mpr ⟨hxk.1, hxk.2.1, hlt⟩
      · simpa only [(hOff i hi he).1] using hCoords i hi
  have hRight : ∀ x, x ∈ realHalfOpenBox I l b ↔
      x ∈ realHalfOpenBox I a b ∧ realLE (u ‘ k) (x ‘ k) := by
    intro x
    constructor
    · intro hx
      obtain ⟨hxI, hCoords⟩ := mem_realHalfOpenBox.mp hx
      have hxk := mem_realHalfOpenInterval.mp (hCoords k hk)
      have hle : realLE (u ‘ k) (x ‘ k) := hAt.symm ▸ hxk.2.1
      refine ⟨mem_realHalfOpenBox.mpr ⟨hxI, ?_⟩, hle⟩
      intro i hi
      by_cases he : i = k
      · subst i
        exact mem_realHalfOpenInterval.mpr
          ⟨hxk.1, realLE_trans hLower hle, hxk.2.2⟩
      · simpa only [(hOff i hi he).2] using hCoords i hi
    · rintro ⟨hx, hle⟩
      obtain ⟨hxI, hCoords⟩ := mem_realHalfOpenBox.mp hx
      refine mem_realHalfOpenBox.mpr ⟨hxI, ?_⟩
      intro i hi
      by_cases he : i = k
      · subst i
        have hxk := mem_realHalfOpenInterval.mp (hCoords k hk)
        exact mem_realHalfOpenInterval.mpr ⟨hxk.1, hAt ▸ hle, hxk.2.2⟩
      · simpa only [(hOff i hi he).2] using hCoords i hi
  constructor
  · ext x
    simp only [mem_union_iff, hLeft, hRight]
    constructor
    · exact fun h ↦ h.elim And.left And.left
    · intro hx
      have hxR := (mem_realHalfOpenInterval.mp ((mem_realHalfOpenBox.mp hx).2 k hk)).1
      by_cases hlt : realLT (x ‘ k) (u ‘ k)
      · exact Or.inl ⟨hx, hlt⟩
      · exact Or.inr ⟨hx, realLE_of_not_reverse_realLT hLower.2.1 hxR hlt⟩
  · ext x
    simp only [mem_inter_iff, hLeft, hRight]
    constructor
    · rintro ⟨⟨_, hlt⟩, ⟨_, hle⟩⟩
      exact False.elim (realLT_not_reverse_realLE hlt hle)
    · intro hx
      exact False.elim (not_mem_empty hx)

/-- Coordinate-cut additivity, including boundary cuts and empty pieces. -/
theorem realBoxVolume_coordinate_cut {n a b u l k : V}
    (hn : n ∈ (ω : V)) (hk : k ∈ n)
    (ha : a ∈ realCoordinateSpace n) (hb : b ∈ realCoordinateSpace n)
    (hu : u ∈ realCoordinateSpace n) (hl : l ∈ realCoordinateSpace n)
    (hAt : u ‘ k = l ‘ k)
    (hLower : realLE (a ‘ k) (u ‘ k)) (hUpper : realLE (u ‘ k) (b ‘ k))
    (hOff : ∀ i ∈ n, i ≠ k → u ‘ i = b ‘ i ∧ l ‘ i = a ‘ i) :
    realBoxVolume n a b = realAdd (realBoxVolume n a u) (realBoxVolume n l b) := by
  classical
  have hUnion := (realHalfOpenBox_coordinate_partition hk hAt hLower hUpper hOff).1
  by_cases hLeft : realHalfOpenBox n a u = ∅
  · have he : realHalfOpenBox n a b = realHalfOpenBox n l b := by
      simpa only [hLeft, empty_union] using hUnion.symm
    rw [realBoxVolume_eq_of_box_eq ha hb hl hb he, realBoxVolume_empty hLeft,
      realAdd_zero_left (realBoxVolume_mem_reals hn hl hb)]
  by_cases hRight : realHalfOpenBox n l b = ∅
  · have he : realHalfOpenBox n a b = realHalfOpenBox n a u := by
      simpa only [hRight, union_empty] using hUnion.symm
    rw [realBoxVolume_eq_of_box_eq ha hb ha hu he, realBoxVolume_empty hRight,
      realAdd_zero_right (realBoxVolume_mem_reals hn ha hu)]
  have hAB : realHalfOpenBox n a b ≠ ∅ := by
    intro he
    apply hLeft
    apply subset_antisymm
    · intro x hx
      have hmem := mem_union_iff.mpr (Or.inl hx :
        x ∈ realHalfOpenBox n a u ∨ x ∈ realHalfOpenBox n l b)
      rw [hUnion, he] at hmem
      exact False.elim (not_mem_empty hmem)
    · exact empty_subset _
  exact realBoxVolume_coordinate_split hn hk ha hb hu hl hAB hLeft hRight hAt hOff

/-- Replacing one coordinate of a real tuple is a definable graph construction. -/
theorem exists_realCoordinateReplacement {I a k t : V}
    (ha : a ∈ realCoordinateSpace I) (hk : k ∈ I) (ht : t ∈ (reals : V)) :
    ∃ u ∈ realCoordinateSpace I, u ‘ k = t ∧ ∀ i ∈ I, i ≠ k → u ‘ i = a ‘ i := by
  classical
  let F := fun i : V ↦ if i = k then t else a ‘ i
  have hF : ℒₛₑₜ-function₁[V] F := by
    have hd : ℒₛₑₜ-relation[V] (fun r i ↦
        (i = k ∧ r = t) ∨ (i ≠ k ∧ r = a ‘ i)) := by definability
    apply hd.of_iff
    intro v
    change v 0 = F (v 1) ↔ _
    dsimp [F]
    split <;> simp_all
  obtain ⟨u, hu, hug⟩ := graph_exists_mem_function_of_definableFunction I reals F hF (by
    intro i hi
    dsimp [F]
    split
    · exact ht
    · exact range_subset_of_mem_function ha _ (value_mem_range ha hi))
  have huv : ∀ i ∈ I, u ‘ i = F i := fun i hi ↦
    value_eq_of_kpair_mem hu ((hug i hi _).mpr rfl)
  refine ⟨u, hu, ?_, ?_⟩
  · rw [huv k hk]
    simp only [F, if_pos rfl]
  · intro i hi hne
    rw [huv i hi]
    simp only [F, if_neg hne]

/-- Every coordinate cut between the endpoints supplies two boxes, a disjoint
union decomposition, and its volume identity, all internally in ZF. -/
theorem exists_realHalfOpenBox_coordinate_cut {n a b k t : V}
    (hn : n ∈ (ω : V)) (hk : k ∈ n)
    (ha : a ∈ realCoordinateSpace n) (hb : b ∈ realCoordinateSpace n)
    (hLower : realLE (a ‘ k) t) (hUpper : realLE t (b ‘ k)) :
    ∃ u ∈ realCoordinateSpace n, ∃ l ∈ realCoordinateSpace n,
      u ‘ k = t ∧ l ‘ k = t ∧
      (∀ i ∈ n, i ≠ k → u ‘ i = b ‘ i ∧ l ‘ i = a ‘ i) ∧
      realHalfOpenBox n a u ∪ realHalfOpenBox n l b = realHalfOpenBox n a b ∧
      realHalfOpenBox n a u ∩ realHalfOpenBox n l b = ∅ ∧
      realBoxVolume n a b = realAdd (realBoxVolume n a u) (realBoxVolume n l b) := by
  obtain ⟨u, hu, hut, huOff⟩ := exists_realCoordinateReplacement hb hk hLower.2.1
  obtain ⟨l, hl, hlt, hlOff⟩ := exists_realCoordinateReplacement ha hk hLower.2.1
  have hAt : u ‘ k = l ‘ k := hut.trans hlt.symm
  have hOff : ∀ i ∈ n, i ≠ k → u ‘ i = b ‘ i ∧ l ‘ i = a ‘ i :=
    fun i hi hne ↦ ⟨huOff i hi hne, hlOff i hi hne⟩
  have hLo : realLE (a ‘ k) (u ‘ k) := hut.symm ▸ hLower
  have hUp : realLE (u ‘ k) (b ‘ k) := hut.symm ▸ hUpper
  obtain ⟨hUnion, hDisjoint⟩ := realHalfOpenBox_coordinate_partition hk hAt hLo hUp hOff
  exact ⟨u, hu, l, hl, hut, hlt, hOff, hUnion, hDisjoint,
    realBoxVolume_coordinate_cut hn hk ha hb hu hl hAt hLo hUp hOff⟩

end LO.FirstOrder.SetTheory
