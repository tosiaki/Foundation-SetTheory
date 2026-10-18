module

public import Foundation.FirstOrder.SetTheory.RealHalfOpenIntervals
public import Foundation.FirstOrder.SetTheory.FiniteSetInduction

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Weak outward endpoint inequalities preserve half-open containment,
including coincident and reversed source endpoints. -/
theorem realHalfOpenInterval_subset_of_endpoint_bounds {a b l u : V}
    (hLower : realLE l a) (hUpper : realLE b u) :
    realHalfOpenInterval a b ⊆ realHalfOpenInterval l u := by
  intro x hx
  obtain ⟨hxReal, hax, hxb⟩ := mem_realHalfOpenInterval.mp hx
  exact mem_realHalfOpenInterval.mpr ⟨hxReal,
    realLE_trans hLower hax, realLT_of_realLT_of_realLE hxb hUpper⟩

/-- Finitely many bounded scalar intervals have one bounded scalar interval
containing them all. Finite set induction uses min/max of endpoints, so no
internal choice principle or endpoint enumeration is required. -/
theorem exists_realHalfOpenInterval_bound_of_finite {H : V}
    (hFinite : IsFinite H) (hIntervals : H ⊆ (realHalfOpenIntervals : V)) :
    ∃ l ∈ (reals : V), ∃ u ∈ (reals : V),
      ∀ I ∈ H, I ⊆ realHalfOpenInterval l u := by
  have h := finiteSet_induction (P := fun H : V ↦
    H ⊆ (realHalfOpenIntervals : V) →
      ∃ l ∈ (reals : V), ∃ u ∈ (reals : V),
        ∀ I ∈ H, I ⊆ realHalfOpenInterval l u) (by definability) (by
      intro _
      exact ⟨realZero, realZero_mem_reals, realZero, realZero_mem_reals,
        fun I hI ↦ False.elim (not_mem_empty hI)⟩) (by
      intro A H ih hInsert
      obtain ⟨l, hl, u, hu, hOld⟩ := ih
        (fun I hI ↦ hInsert I (mem_insert.mpr (Or.inr hI)))
      obtain ⟨a, ha, b, hb, hA⟩ :=
        mem_realHalfOpenIntervals.mp (hInsert A (mem_insert.mpr (Or.inl rfl)))
      have hMin := real_inter_mem_reals hl ha
      have hMax := real_union_mem_reals hu hb
      have hOldBound : realHalfOpenInterval l u ⊆ realHalfOpenInterval (l ∩ a) (u ∪ b) :=
        realHalfOpenInterval_subset_of_endpoint_bounds
          ⟨hMin, hl, fun z hz ↦ (mem_inter_iff.mp hz).1⟩
          ⟨hu, hMax, fun z hz ↦ mem_union_iff.mpr (Or.inl hz)⟩
      have hNewBound : realHalfOpenInterval a b ⊆ realHalfOpenInterval (l ∩ a) (u ∪ b) :=
        realHalfOpenInterval_subset_of_endpoint_bounds
          ⟨hMin, ha, fun z hz ↦ (mem_inter_iff.mp hz).2⟩
          ⟨hb, hMax, fun z hz ↦ mem_union_iff.mpr (Or.inr hz)⟩
      refine ⟨l ∩ a, hMin, u ∪ b, hMax, ?_⟩
      intro I hI
      rcases mem_insert.mp hI with rfl | hI
      · simpa only [hA] using hNewBound
      · exact subset_trans (hOld I hI) hOldBound) hFinite
  exact h hIntervals

/-- Source-family formulation of the finite scalar bounding theorem. -/
theorem exists_realHalfOpenInterval_containing_finite_family {H : V}
    (hFinite : IsFinite H) (hIntervals : H ⊆ (realHalfOpenIntervals : V)) :
    ∃ C ∈ (realHalfOpenIntervals : V), ⋃ˢ H ⊆ C := by
  obtain ⟨l, hl, u, hu, hBound⟩ := exists_realHalfOpenInterval_bound_of_finite hFinite hIntervals
  refine ⟨realHalfOpenInterval l u, mem_realHalfOpenIntervals.mpr ⟨l, hl, u, hu, rfl⟩, ?_⟩
  intro x hx
  obtain ⟨I, hI, hxI⟩ := mem_sUnion_iff.mp hx
  exact hBound I hI x hxI

end LO.FirstOrder.SetTheory
