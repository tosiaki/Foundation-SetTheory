module

public import Foundation.FirstOrder.SetTheory.RealBoxFiniteCutRefinement

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A cell separated at both endpoints in every coordinate cannot cross the
boundary of a half-open box. A single point of intersection determines its side. -/
theorem realBox_grid_cell_subset_of_intersects {n a b G D x : V}
    (hD : D ∈ G) (hSpace : D ⊆ realCoordinateSpace n)
    (hLower : ∀ k ∈ n, IsRealBoxCutSeparated k (a ‘ k) G)
    (hUpper : ∀ k ∈ n, IsRealBoxCutSeparated k (b ‘ k) G)
    (hxD : x ∈ D) (hxBox : x ∈ realHalfOpenBox n a b) :
    D ⊆ realHalfOpenBox n a b := by
  intro y hy
  refine mem_realHalfOpenBox.mpr ⟨hSpace y hy, ?_⟩
  intro k hk
  have hxk := mem_realHalfOpenInterval.mp ((mem_realHalfOpenBox.mp hxBox).2 k hk)
  have hLo : realLE (a ‘ k) (y ‘ k) := by
    rcases hLower k hk D hD with h | h
    · exact False.elim (realLT_not_reverse_realLE (h x hxD) hxk.2.1)
    · exact h y hy
  have hUp : realLT (y ‘ k) (b ‘ k) := by
    rcases hUpper k hk D hD with h | h
    · exact h y hy
    · exact False.elim (realLT_not_reverse_realLE hxk.2.2 (h x hxD))
  exact mem_realHalfOpenInterval.mpr ⟨hLo.2.1, hLo, hUp⟩

/-- Endpoint-separated cells are either contained in the box or disjoint from it. -/
theorem realBox_grid_cell_subset_or_disjoint {n a b G D : V}
    (hD : D ∈ G) (hSpace : D ⊆ realCoordinateSpace n)
    (hLower : ∀ k ∈ n, IsRealBoxCutSeparated k (a ‘ k) G)
    (hUpper : ∀ k ∈ n, IsRealBoxCutSeparated k (b ‘ k) G) :
    D ⊆ realHalfOpenBox n a b ∨ D ∩ realHalfOpenBox n a b = ∅ := by
  classical
  by_cases h : ∃ x ∈ D, x ∈ realHalfOpenBox n a b
  · obtain ⟨x, hxD, hxBox⟩ := h
    exact Or.inl (realBox_grid_cell_subset_of_intersects hD hSpace hLower hUpper hxD hxBox)
  · right
    ext x
    constructor
    · intro hx
      obtain ⟨hxD, hxBox⟩ := mem_inter_iff.mp hx
      exact False.elim (h ⟨x, hxD, hxBox⟩)
    · intro hx
      exact False.elim (not_mem_empty hx)

/-- A grid separated at all endpoints of a finite box partition refines that
partition: each nonempty cell has exactly one parent box. -/
theorem realBox_grid_unique_parent {n C H G D : V}
    (hH : IsFinitePartitionIn (realHalfOpenBoxes n) C H)
    (hD : D ∈ G) (hSpace : D ⊆ realCoordinateSpace n) (hDC : D ⊆ C)
    (hEndpoints : ∀ A ∈ H, ∀ a ∈ realCoordinateSpace n,
      ∀ b ∈ realCoordinateSpace n, A = realHalfOpenBox n a b →
        ∀ k ∈ n, IsRealBoxCutSeparated k (a ‘ k) G ∧
          IsRealBoxCutSeparated k (b ‘ k) G)
    (hne : IsNonempty D) : ∃! A, A ∈ H ∧ D ⊆ A := by
  obtain ⟨x, hxD⟩ := hne
  have hxC := hDC x hxD
  rw [← hH.2.2.1] at hxC
  obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hxC
  have hDA : D ⊆ A := by
    rcases mem_realHalfOpenBoxes.mp (hH.1 A hA) with hEmpty | ⟨a, ha, b, hb, hBox⟩
    · rw [hEmpty] at hxA
      exact False.elim (not_mem_empty hxA)
    · rw [hBox] at hxA ⊢
      exact realBox_grid_cell_subset_of_intersects hD hSpace
        (fun k hk ↦ (hEndpoints A hA a ha b hb hBox k hk).1)
        (fun k hk ↦ (hEndpoints A hA a ha b hb hBox k hk).2) hxD hxA
  refine ⟨A, ⟨hA, hDA⟩, ?_⟩
  intro E hE
  by_contra hEA
  have hx := mem_inter_iff.mpr ⟨hE.2 x hxD, hDA x hxD⟩
  rw [hH.2.2.2 E hE.1 A hA hEA] at hx
  exact not_mem_empty hx

end LO.FirstOrder.SetTheory
