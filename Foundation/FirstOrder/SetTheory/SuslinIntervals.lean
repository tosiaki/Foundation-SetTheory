module

public import Foundation.FirstOrder.SetTheory.SuslinLine

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Closed intervals use the strict order, with endpoints explicitly included. -/
noncomputable def orderClosedInterval (R X a b : V) : V :=
  {x ∈ X; (x = a ∨ ⟨a,x⟩ₖ ∈ R) ∧ (x = b ∨ ⟨x,b⟩ₖ ∈ R)}

@[simp] theorem mem_orderClosedInterval {R X a b x : V} :
    x ∈ orderClosedInterval R X a b ↔
      x ∈ X ∧ (x = a ∨ ⟨a,x⟩ₖ ∈ R) ∧ (x = b ∨ ⟨x,b⟩ₖ ∈ R) := by
  simp only [orderClosedInterval, mem_sep_iff]

instance orderClosedInterval.definable : ℒₛₑₜ-function₄[V] orderClosedInterval := by
  have hd : ℒₛₑₜ-relation₅[V] (fun y R X a b ↦
    ∀ x, x ∈ y ↔ x ∈ X ∧ (x = a ∨ ⟨a,x⟩ₖ ∈ R) ∧
      (x = b ∨ ⟨x,b⟩ₖ ∈ R)) := by definability
  apply hd.of_iff
  intro v
  change v 0 = orderClosedInterval (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, mem_orderClosedInterval]

theorem orderClosedInterval_endpoints {R X a b : V}
    (ha : a ∈ X) (hb : b ∈ X) (hab : ⟨a,b⟩ₖ ∈ R) :
    a ∈ orderClosedInterval R X a b ∧ b ∈ orderClosedInterval R X a b :=
  ⟨mem_orderClosedInterval.mpr ⟨ha, Or.inl rfl, Or.inr hab⟩,
    mem_orderClosedInterval.mpr ⟨hb, Or.inr hab, Or.inl rfl⟩⟩

theorem orderClosedInterval_subset_open {R X a b c d : V}
    (hR : IsStrictLinearOrderOn R X) (ha : a ∈ X) (hb : b ∈ X)
    (hc : c ∈ X) (hd : d ∈ X) (hac : ⟨a,c⟩ₖ ∈ R) (hdb : ⟨d,b⟩ₖ ∈ R) :
    orderClosedInterval R X c d ⊆ orderOpenInterval R X a b := by
  intro x hx
  obtain ⟨hxX, hcx, hxd⟩ := mem_orderClosedInterval.mp hx
  refine mem_orderOpenInterval.mpr ⟨hxX, ?_, ?_⟩
  · rcases hcx with rfl | hcx
    · exact hac
    · exact hR.trans ha hc hxX hac hcx
  · rcases hxd with rfl | hxd
    · exact hdb
    · exact hR.trans hxX hd hb hxd hdb

/-- An interval meeting an older interval but avoiding both its endpoints is
strictly inside it. This is the nesting invariant for the interval tree. -/
theorem orderClosedInterval_inside_of_meets_of_avoids_endpoints
    {R X a b c d x : V} (hR : IsStrictLinearOrderOn R X)
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (hx : x ∈ orderClosedInterval R X a b)
    (hy : x ∈ orderClosedInterval R X c d)
    (hna : a ∉ orderClosedInterval R X c d)
    (hnb : b ∉ orderClosedInterval R X c d) :
    orderClosedInterval R X c d ⊆ orderOpenInterval R X a b := by
  obtain ⟨hxX, hax, hxb⟩ := mem_orderClosedInterval.mp hx
  obtain ⟨_, hcx, hxd⟩ := mem_orderClosedInterval.mp hy
  have had : a = d ∨ ⟨a,d⟩ₖ ∈ R := by
    rcases hax with rfl | hax
    · exact hxd
    · rcases hxd with rfl | hxd
      · exact Or.inr hax
      · exact Or.inr (hR.trans ha hxX hd hax hxd)
  have hcb : b = c ∨ ⟨c,b⟩ₖ ∈ R := by
    rcases hcx with rfl | hcx
    · rcases hxb with h | h
      · exact Or.inl h.symm
      · exact Or.inr h
    · rcases hxb with rfl | hxb
      · exact Or.inr hcx
      · exact Or.inr (hR.trans hc hxX hb hcx hxb)
  have hac : ⟨a,c⟩ₖ ∈ R := by
    rcases hR.trichotomy ha hc with h | h | h
    · exact h
    · exact False.elim (hna (mem_orderClosedInterval.mpr ⟨ha, Or.inl h, had⟩))
    · exact False.elim (hna (mem_orderClosedInterval.mpr ⟨ha, Or.inr h, had⟩))
  have hdb : ⟨d,b⟩ₖ ∈ R := by
    rcases hR.trichotomy hd hb with h | h | h
    · exact h
    · exact False.elim (hnb (mem_orderClosedInterval.mpr ⟨hb, hcb, Or.inl h.symm⟩))
    · exact False.elim (hnb (mem_orderClosedInterval.mpr ⟨hb, hcb, Or.inr h⟩))
  exact orderClosedInterval_subset_open hR ha hb hc hd hac hdb

/-- Nonseparability supplies a gap avoiding any countable set of old endpoints. -/
theorem IsSuslinLine.exists_open_gap {R X D : V} (h : IsSuslinLine R X)
    (hDX : D ⊆ X) (hD : D ≤# (ω : V)) :
    ∃ a ∈ X, ∃ b ∈ X, ⟨a,b⟩ₖ ∈ R ∧
      ∀ x ∈ orderOpenInterval R X a b, x ∉ D := by
  classical
  by_contra hn
  apply h.2.2 D hD
  refine ⟨hDX, ?_⟩
  intro a ha b hb hab
  by_contra hm
  apply hn
  refine ⟨a, ha, b, hb, hab, ?_⟩
  intro x hx hxD
  exact hm ⟨x, hxD, (mem_orderOpenInterval.mp hx).2⟩

/-- The gap can be shrunk to a nonsingleton closed interval, still avoiding D. -/
theorem IsSuslinLine.exists_closed_gap {R X D : V} (h : IsSuslinLine R X)
    (hDX : D ⊆ X) (hD : D ≤# (ω : V)) :
    ∃ c ∈ X, ∃ d ∈ X, ⟨c,d⟩ₖ ∈ R ∧
      ∀ x ∈ orderClosedInterval R X c d, x ∉ D := by
  obtain ⟨a, ha, b, hb, hab, hgap⟩ := h.exists_open_gap hDX hD
  obtain ⟨c, hc, hac, hcb⟩ := h.1.2 a ha b hb hab
  obtain ⟨d, hd, hcd, hdb⟩ := h.1.2 c hc b hb hcb
  exact ⟨c, hc, d, hd, hcd, fun x hx ↦
    hgap x (orderClosedInterval_subset_open h.1.1 ha hb hc hd hac hdb x hx)⟩

end LO.FirstOrder.SetTheory
