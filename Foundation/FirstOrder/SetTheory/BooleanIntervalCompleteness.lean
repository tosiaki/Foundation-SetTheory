module

public import Foundation.FirstOrder.SetTheory.BooleanDescendingChain
public import Foundation.FirstOrder.SetTheory.BooleanInterval

@[expose] public section

namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

namespace IsBooleanAlgebraOn
variable {B j m c z o p : V} (h : IsBooleanAlgebraOn B j m c z o)
include h

theorem interval_meet_value (hp : p ∈ B) {x y : V}
    (hx : x ∈ booleanInterval B m p) (hy : y ∈ booleanInterval B m p) :
    (m ↾ (booleanInterval B m p ×ˢ booleanInterval B m p)) ‘ ⟨x, y⟩ₖ = m ‘ ⟨x, y⟩ₖ := by
  have hSub : booleanInterval B m p ×ˢ booleanInterval B m p ⊆ B ×ˢ B := by
    intro q hq
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hq
    exact kpair_mem_iff.mpr ⟨(mem_booleanInterval.mp ha).1, (mem_booleanInterval.mp hb).1⟩
  have hf := restrict_mem_function_of_mapsTo h.meet_function hSub
    (D := booleanInterval B m p) (by
      intro q hq
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hq
      exact h.interval_meet_mem hp ha hb)
  exact restrict_value_eq_on_domain h.meet_function hf (kpair_mem_iff.mpr ⟨hx, hy⟩)

theorem interval_order_iff (hp : p ∈ B) (hpz : p ≠ z) {x y : V}
    (hx : x ∈ booleanInterval B m p) (hy : y ∈ booleanInterval B m p) :
    ⟨x, y⟩ₖ ∈ booleanOrder (booleanInterval B m p)
      (m ↾ (booleanInterval B m p ×ˢ booleanInterval B m p))
      (booleanIntervalComplement B m c p) z ↔ ⟨x, y⟩ₖ ∈ booleanOrder B m c z := by
  rw [(h.interval_isBooleanAlgebra hp hpz).order_iff_meet_eq hx hy,
    h.interval_meet_value hp hx hy,
    h.order_iff_meet_eq (mem_booleanInterval.mp hx).1 (mem_booleanInterval.mp hy).1]

theorem interval_antichain_iff (hp : p ∈ B) {H : V} (hH : H ⊆ booleanInterval B m p) :
    IsBooleanAntichainOn H (booleanInterval B m p)
      (m ↾ (booleanInterval B m p ×ˢ booleanInterval B m p)) z ↔
      IsBooleanAntichainOn H B m z := by
  constructor
  · intro hA
    refine ⟨fun a ha ↦ (mem_booleanInterval.mp (hH a ha)).1, hA.2.1, ?_⟩
    intro a ha b hb hab
    simpa only [h.interval_meet_value hp (hH a ha) (hH b hb)] using hA.2.2 a ha b hb hab
  · intro hA
    refine ⟨hH, hA.2.1, ?_⟩
    intro a ha b hb hab
    rw [h.interval_meet_value hp (hH a ha) (hH b hb)]
    exact hA.2.2 a ha b hb hab

theorem interval_subset_of_le {q : V} (hp : p ∈ B) (hq : q ∈ B)
    (hpq : ⟨p, q⟩ₖ ∈ booleanOrder B m c z) :
    booleanInterval B m p ⊆ booleanInterval B m q := by
  intro x hx
  obtain ⟨hxB, hxp⟩ := (h.mem_interval_iff_le hp).mp hx
  exact (h.mem_interval_iff_le hq).mpr ⟨hxB, h.order_trans hxB hp hq hxp hpq⟩

end IsBooleanAlgebraOn

/-- Intervals of a complete Boolean algebra are complete. Joins are
ambient joins; a relative meet is the ambient meet after adjoining p.
The latter convention also handles the empty family correctly. -/
theorem IsCompleteBooleanAlgebraOn.interval_isComplete
    {B j m c z o p : V} (h : IsCompleteBooleanAlgebraOn B j m c z o)
    (hp : p ∈ B) (hpz : p ≠ z) :
    IsCompleteBooleanAlgebraOn (booleanInterval B m p)
      (j ↾ (booleanInterval B m p ×ˢ booleanInterval B m p))
      (m ↾ (booleanInterval B m p ×ˢ booleanInterval B m p))
      (booleanIntervalComplement B m c p) z p := by
  let I := booleanInterval B m p
  have hSub : I ⊆ B := fun x hx ↦ (mem_booleanInterval.mp hx).1
  have hOrd {x y : V} (hx : x ∈ I) (hy : y ∈ I) :
      ⟨x, y⟩ₖ ∈ booleanOrder I (m ↾ (I ×ˢ I)) (booleanIntervalComplement B m c p) z ↔
        ⟨x, y⟩ₖ ∈ booleanOrder B m c z := h.1.interval_order_iff hp hpz hx hy
  refine ⟨h.1.interval_isBooleanAlgebra hp hpz, ?_⟩
  intro H hH
  have hHB : H ⊆ B := subset_trans hH hSub
  constructor
  · obtain ⟨s, hs⟩ := (h.2 H hHB).1
    have hsp := hs.2 p ⟨hp, fun a ha ↦ ((h.1.mem_interval_iff_le hp).mp (hH a ha)).2⟩
    have hsI : s ∈ I := (h.1.mem_interval_iff_le hp).mpr ⟨hs.1.1, hsp⟩
    refine ⟨s, ⟨⟨hsI, fun a ha ↦ (hOrd (hH a ha) hsI).mpr (hs.1.2 a ha)⟩, ?_⟩⟩
    intro d hd
    exact (hOrd hsI hd.1).mpr (hs.2 d ⟨hSub d hd.1,
      fun a ha ↦ (hOrd (hH a ha) hd.1).mp (hd.2 a ha)⟩)
  · have hIns : insert p H ⊆ B := by
      intro a ha
      rcases mem_insert.mp ha with rfl | haH
      · exact hp
      · exact hHB a haH
    obtain ⟨t, ht⟩ := (h.2 (insert p H) hIns).2
    have htI : t ∈ I := (h.1.mem_interval_iff_le hp).mpr
      ⟨ht.1.1, ht.1.2 p (mem_insert.mpr (Or.inl rfl))⟩
    refine ⟨t, ⟨⟨htI, fun a ha ↦ (hOrd htI (hH a ha)).mpr
      (ht.1.2 a (mem_insert.mpr (Or.inr ha)))⟩, ?_⟩⟩
    intro d hd
    apply (hOrd hd.1 htI).mpr
    apply ht.2 d
    refine ⟨hSub d hd.1, ?_⟩
    intro a ha
    rcases mem_insert.mp ha with rfl | haH
    · exact ((h.1.mem_interval_iff_le hp).mp hd.1).2
    · exact (hOrd hd.1 (hH a haH)).mp (hd.2 a haH)

end LO.FirstOrder.SetTheory
