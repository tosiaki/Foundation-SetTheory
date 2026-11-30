module

public import Foundation.FirstOrder.SetTheory.OrderIsoWellOrder

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

theorem empty_isWellOrderOn : IsWellOrderOn (∅ : V) ∅ := by
  refine ⟨⟨empty_subset _,?_,?_,?_⟩,?_⟩
  · intro x hx
    exact (not_mem_empty hx).elim
  · intro x hx
    exact (not_mem_empty hx).elim
  · intro x hx
    exact (not_mem_empty hx).elim
  · intro A hA hn
    exact (hn (subset_antisymm hA (empty_subset A))).elim

theorem singleton_isWellOrderOn (a : V) : IsWellOrderOn (∅ : V) {a} := by
  refine ⟨⟨empty_subset _,?_,?_,?_⟩,?_⟩
  · intro x _hx
    exact not_mem_empty
  · intro x _hx y _hy z _hz hxy
    exact (not_mem_empty hxy).elim
  · intro x hx y hy
    exact Or.inr (Or.inl ((mem_singleton_iff.mp hx).trans (mem_singleton_iff.mp hy).symm))
  · intro A hA hn
    obtain ⟨x,hx⟩ := ne_empty_iff_isNonempty.mp hn
    refine ⟨x,hx,?_⟩
    intro y hy
    exact Or.inl ((mem_singleton_iff.mp (hA y hy)).trans (mem_singleton_iff.mp (hA x hx)).symm)

/-- The existing untagged ordered sum well-orders the plain union of two
disjoint well-ordered carriers. Transport uses its existing tagged-sum
isomorphism, without making any new choices. -/
theorem orderedUnion_isWellOrderOn {R X S Y : V}
    (hR : IsWellOrderOn R X) (hS : IsWellOrderOn S Y) (hDisj : X ∩ Y = ∅) :
    IsWellOrderOn (orderedUnionRel R X S Y) (X ∪ Y) :=
  (orderSumProjection_isOrderIso hDisj).wellOrderOn
    (orderSum_isWellOrderOn hR hS) (orderedUnionRel_subset_prod R X S Y)

private theorem disjointSum_not_both {X Y x : V} (hDisj : X ∩ Y = ∅)
    (hx : x ∈ X) (hy : x ∈ Y) : False :=
  not_mem_empty (hDisj ▸ mem_inter_iff.mpr ⟨hx,hy⟩)

/-- Comparisons inside the old carrier are unchanged. The new component
relation may be arbitrary; only disjointness is relevant to this identity. -/
theorem orderedUnionRel_left_iff {R X S Y x y : V} (hDisj : X ∩ Y = ∅)
    (hx : x ∈ X) (hy : y ∈ X) :
    ⟨x,y⟩ₖ ∈ orderedUnionRel R X S Y ↔ ⟨x,y⟩ₖ ∈ R := by
  constructor
  · intro h
    rcases (kpair_mem_orderedUnionRel_iff.mp h).2.2 with h | h | h
    · exact h.2.2
    · exact (disjointSum_not_both hDisj hy h.2).elim
    · exact (disjointSum_not_both hDisj hx h.1).elim
  · intro h
    exact kpair_mem_orderedUnionRel_iff.mpr
      ⟨mem_union_iff.mpr (Or.inl hx),mem_union_iff.mpr (Or.inl hy),Or.inl ⟨hx,hy,h⟩⟩

theorem orderedUnionRel_right_iff {R X S Y x y : V} (hDisj : X ∩ Y = ∅)
    (hx : x ∈ Y) (hy : y ∈ Y) :
    ⟨x,y⟩ₖ ∈ orderedUnionRel R X S Y ↔ ⟨x,y⟩ₖ ∈ S := by
  constructor
  · intro h
    rcases (kpair_mem_orderedUnionRel_iff.mp h).2.2 with h | h | h
    · exact (disjointSum_not_both hDisj h.1 hx).elim
    · exact (disjointSum_not_both hDisj h.1 hx).elim
    · exact h.2.2
  · intro h
    exact kpair_mem_orderedUnionRel_iff.mpr
      ⟨mem_union_iff.mpr (Or.inr hx),mem_union_iff.mpr (Or.inr hy),
        Or.inr (Or.inr ⟨hx,hy,h⟩)⟩

/-- Every old point precedes every newly appended point. -/
theorem orderedUnionRel_left_before_right {R X S Y x y : V}
    (hx : x ∈ X) (hy : y ∈ Y) : ⟨x,y⟩ₖ ∈ orderedUnionRel R X S Y :=
  kpair_mem_orderedUnionRel_iff.mpr
    ⟨mem_union_iff.mpr (Or.inl hx),mem_union_iff.mpr (Or.inr hy),
      Or.inr (Or.inl ⟨hx,hy⟩)⟩

theorem orderedUnionRel_not_right_before_left {R X S Y x y : V}
    (hDisj : X ∩ Y = ∅) (hx : x ∈ X) (hy : y ∈ Y) :
    ⟨y,x⟩ₖ ∉ orderedUnionRel R X S Y := by
  intro h
  rcases (kpair_mem_orderedUnionRel_iff.mp h).2.2 with h | h | h
  · exact disjointSum_not_both hDisj h.1 hy
  · exact disjointSum_not_both hDisj h.1 hy
  · exact disjointSum_not_both hDisj hx h.2.1

/-- No new point appears below an old point. This is the explicit
initial-segment property needed by coherent stage constructions. -/
theorem orderedUnionRel_left_predecessor_iff {R X S Y z x : V}
    (hDisj : X ∩ Y = ∅) (hx : x ∈ X) :
    ⟨z,x⟩ₖ ∈ orderedUnionRel R X S Y ↔ z ∈ X ∧ ⟨z,x⟩ₖ ∈ R := by
  constructor
  · intro h
    rcases (kpair_mem_orderedUnionRel_iff.mp h).2.2 with h | h | h
    · exact ⟨h.1,h.2.2⟩
    · exact (disjointSum_not_both hDisj hx h.2).elim
    · exact (disjointSum_not_both hDisj hx h.2.1).elim
  · rintro ⟨hz,h⟩
    exact (orderedUnionRel_left_iff hDisj hz hx).mpr h

/-- With its natural support bound, the old relation has exactly its
original predecessors even when the candidate predecessor is unrestricted. -/
theorem orderedUnionRel_left_predecessors {R X S Y z x : V}
    (hR : R ⊆ X ×ˢ X) (hDisj : X ∩ Y = ∅) (hx : x ∈ X) :
    ⟨z,x⟩ₖ ∈ orderedUnionRel R X S Y ↔ ⟨z,x⟩ₖ ∈ R := by
  rw [orderedUnionRel_left_predecessor_iff hDisj hx]
  exact ⟨And.right,fun h ↦ ⟨(kpair_mem_iff.mp (hR _ h)).1,h⟩⟩

theorem orderedUnionRel_left_subset {R X S Y : V} (hR : R ⊆ X ×ˢ X) :
    R ⊆ orderedUnionRel R X S Y := by
  intro p hp
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp (hR p hp)
  exact kpair_mem_orderedUnionRel_iff.mpr
    ⟨mem_union_iff.mpr (Or.inl hx),mem_union_iff.mpr (Or.inl hy),Or.inl ⟨hx,hy,hp⟩⟩

/-- The relation on the old carrier is literally its old relation. -/
theorem orderedUnionRel_restrict_left {R X S Y : V}
    (hR : R ⊆ X ×ˢ X) (hDisj : X ∩ Y = ∅) :
    orderedUnionRel R X S Y ∩ (X ×ˢ X) = R := by
  apply subset_antisymm
  · intro p hp
    obtain ⟨hOrder,hProd⟩ := mem_inter_iff.mp hp
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp hProd
    exact (orderedUnionRel_left_iff hDisj hx hy).mp hOrder
  · intro p hp
    exact mem_inter_iff.mpr ⟨orderedUnionRel_left_subset hR p hp,hR p hp⟩

theorem orderedUnionRel_restrict_right {R X S Y : V}
    (hS : S ⊆ Y ×ˢ Y) (hDisj : X ∩ Y = ∅) :
    orderedUnionRel R X S Y ∩ (Y ×ˢ Y) = S := by
  apply subset_antisymm
  · intro p hp
    obtain ⟨hOrder,hProd⟩ := mem_inter_iff.mp hp
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp hProd
    exact (orderedUnionRel_right_iff hDisj hx hy).mp hOrder
  · intro p hp
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp (hS p hp)
    exact mem_inter_iff.mpr ⟨(orderedUnionRel_right_iff hDisj hx hy).mpr hp,
      kpair_mem_iff.mpr ⟨hx,hy⟩⟩

end LO.FirstOrder.SetTheory
