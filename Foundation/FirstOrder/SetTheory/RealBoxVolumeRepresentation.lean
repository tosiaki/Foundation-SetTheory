module

public import Foundation.FirstOrder.SetTheory.RealBoxVolume

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

private theorem function_eq_of_values {I Y f g : V} (hf : f ∈ Y ^ I) (hg : g ∈ Y ^ I)
    (h : ∀ i ∈ I, f ‘ i = g ‘ i) : f = g := by
  apply function_ext hf hg
  intro i hi y _ hiy
  obtain ⟨z, _, hiz⟩ := exists_of_mem_function hg i hi
  have he : z = y := (value_eq_of_kpair_mem hg hiz).symm.trans
    ((h i hi).symm.trans (value_eq_of_kpair_mem hf hiy))
  exact he ▸ hiz

/-- Every value in a coordinate interval occurs as that coordinate of a box point.
The other coordinates can be filled by the lower endpoint, without choice. -/
theorem exists_realHalfOpenBox_coordinate {I a b i t : V}
    (ha : a ∈ realCoordinateSpace I) (hi : i ∈ I)
    (hBounds : ∀ j ∈ I, realLT (a ‘ j) (b ‘ j))
    (ht : t ∈ realHalfOpenInterval (a ‘ i) (b ‘ i)) :
    ∃ x ∈ realHalfOpenBox I a b, x ‘ i = t := by
  classical
  let F := fun j : V ↦ if j = i then t else a ‘ j
  have hF : ℒₛₑₜ-function₁[V] F := by
    have hd : ℒₛₑₜ-relation[V] (fun r j ↦
        (j = i ∧ r = t) ∨ (j ≠ i ∧ r = a ‘ j)) := by definability
    apply hd.of_iff
    intro v
    change v 0 = F (v 1) ↔ _
    dsimp [F]
    split <;> simp_all
  have hInto : ∀ j ∈ I, F j ∈ (reals : V) := by
    intro j hj
    dsimp [F]
    split
    · exact (mem_realHalfOpenInterval.mp ht).1
    · exact range_subset_of_mem_function ha _ (value_mem_range ha hj)
  obtain ⟨x, hx, hxg⟩ := graph_exists_mem_function_of_definableFunction I reals F hF hInto
  have hxv : ∀ j ∈ I, x ‘ j = F j := fun j hj ↦
    value_eq_of_kpair_mem hx ((hxg j hj _).mpr rfl)
  refine ⟨x, mem_realHalfOpenBox.mpr ⟨hx, ?_⟩, ?_⟩
  · intro j hj
    rw [hxv j hj]
    dsimp [F]
    split
    · next he => subst j; exact ht
    · exact mem_realHalfOpenInterval.mpr
        ⟨(hBounds j hj).1, realLE_refl (hBounds j hj).1, hBounds j hj⟩
  · rw [hxv i hi]
    simp only [F, if_pos rfl]

/-- Nonempty boxes uniquely determine both endpoint tuples. -/
theorem realHalfOpenBox_endpoints_unique {I a b c d : V}
    (ha : a ∈ realCoordinateSpace I) (hb : b ∈ realCoordinateSpace I)
    (hc : c ∈ realCoordinateSpace I) (hd : d ∈ realCoordinateSpace I)
    (hne : realHalfOpenBox I a b ≠ ∅)
    (he : realHalfOpenBox I a b = realHalfOpenBox I c d) : a = c ∧ b = d := by
  classical
  have hAB : ∀ i ∈ I, realLT (a ‘ i) (b ‘ i) := by
    intro i hi
    by_contra hbad
    exact hne (realHalfOpenBox_eq_empty_of_bad_coordinate hi hbad)
  have hCD : ∀ i ∈ I, realLT (c ‘ i) (d ‘ i) := by
    intro i hi
    by_contra hbad
    exact hne (he.trans (realHalfOpenBox_eq_empty_of_bad_coordinate hi hbad))
  have haBox : a ∈ realHalfOpenBox I a b := mem_realHalfOpenBox.mpr
    ⟨ha, fun i hi ↦ mem_realHalfOpenInterval.mpr
      ⟨(hAB i hi).1, realLE_refl (hAB i hi).1, hAB i hi⟩⟩
  have hcBox : c ∈ realHalfOpenBox I c d := mem_realHalfOpenBox.mpr
    ⟨hc, fun i hi ↦ mem_realHalfOpenInterval.mpr
      ⟨(hCD i hi).1, realLE_refl (hCD i hi).1, hCD i hi⟩⟩
  have hac : a = c := by
    apply function_eq_of_values ha hc
    intro i hi
    have hca := (mem_realHalfOpenInterval.mp
      ((mem_realHalfOpenBox.mp (he ▸ haBox)).2 i hi)).2.1
    have hac := (mem_realHalfOpenInterval.mp
      ((mem_realHalfOpenBox.mp (he.symm ▸ hcBox)).2 i hi)).2.1
    exact realLE_antisymm hac hca
  refine ⟨hac, ?_⟩
  subst c
  apply function_eq_of_values hb hd
  intro i hi
  rcases realLT_trichotomy (hAB i hi).2.1 (hCD i hi).2.1 with heq | hbd | hdb
  · exact heq
  · have ht : b ‘ i ∈ realHalfOpenInterval (a ‘ i) (d ‘ i) :=
      mem_realHalfOpenInterval.mpr ⟨hbd.1, realLE_of_realLT (hAB i hi), hbd⟩
    obtain ⟨x, hx, hxi⟩ := exists_realHalfOpenBox_coordinate ha hi hCD ht
    have hlt := (mem_realHalfOpenInterval.mp
      ((mem_realHalfOpenBox.mp (he.symm ▸ hx)).2 i hi)).2.2
    rw [hxi] at hlt
    exact False.elim (realLT_not_reverse_realLE hlt (realLE_refl hbd.1))
  · have ht : d ‘ i ∈ realHalfOpenInterval (a ‘ i) (b ‘ i) :=
      mem_realHalfOpenInterval.mpr ⟨hdb.1, realLE_of_realLT (hCD i hi), hdb⟩
    obtain ⟨x, hx, hxi⟩ := exists_realHalfOpenBox_coordinate ha hi hAB ht
    have hlt := (mem_realHalfOpenInterval.mp
      ((mem_realHalfOpenBox.mp (he ▸ hx)).2 i hi)).2.2
    rw [hxi] at hlt
    exact False.elim (realLT_not_reverse_realLE hlt (realLE_refl hdb.1))

/-- Volume depends only on the box, including all degenerate representations. -/
theorem realBoxVolume_eq_of_box_eq {n a b c d : V}
    (ha : a ∈ realCoordinateSpace n) (hb : b ∈ realCoordinateSpace n)
    (hc : c ∈ realCoordinateSpace n) (hd : d ∈ realCoordinateSpace n)
    (he : realHalfOpenBox n a b = realHalfOpenBox n c d) :
    realBoxVolume n a b = realBoxVolume n c d := by
  classical
  by_cases hEmpty : realHalfOpenBox n a b = ∅
  · rw [realBoxVolume_empty hEmpty, realBoxVolume_empty (he.symm.trans hEmpty)]
  · obtain ⟨rfl, rfl⟩ := realHalfOpenBox_endpoints_unique ha hb hc hd hEmpty he
    rfl

end LO.FirstOrder.SetTheory
