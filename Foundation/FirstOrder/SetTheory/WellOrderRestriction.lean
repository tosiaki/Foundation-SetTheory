module

public import Foundation.FirstOrder.SetTheory.WellOrdering

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Restriction of an ambient well-order to any subset of its carrier.
No choice or replacement is needed. -/
theorem IsWellOrderOn.restrictTo {R X H : V} (hR : IsWellOrderOn R X)
    (hH : H ⊆ X) : IsWellOrderOn (R ∩ (H ×ˢ H)) H := by
  have hp (x y : V) : ⟨x,y⟩ₖ ∈ R ∩ (H ×ˢ H) ↔
      ⟨x,y⟩ₖ ∈ R ∧ x ∈ H ∧ y ∈ H := by simp
  refine ⟨⟨fun _ h ↦ (mem_inter_iff.mp h).2,?_,?_,?_⟩,?_⟩
  · intro x hx hh
    exact hR.1.irrefl (hH _ hx) ((hp x x).mp hh).1
  · intro x hx y hy z hz hxy hyz
    exact (hp x z).mpr ⟨hR.1.trans (hH _ hx) (hH _ hy) (hH _ hz)
      ((hp x y).mp hxy).1 ((hp y z).mp hyz).1,hx,hz⟩
  · intro x hx y hy
    rcases hR.1.trichotomy (hH _ hx) (hH _ hy) with h | h | h
    · exact Or.inl ((hp x y).mpr ⟨h,hx,hy⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ((hp y x).mpr ⟨h,hy,hx⟩))
  · intro A hA hn
    obtain ⟨m,hm⟩ := hR.2 A (subset_trans hA hH) hn
    refine ⟨m,hm.1,fun a ha ↦ ?_⟩
    rcases hm.2 a ha with he | hr
    · exact Or.inl he
    · exact Or.inr ((hp m a).mpr ⟨hr,hA _ hm.1,hA _ ha⟩)

theorem IsWellOrderable.of_subset {X Y : V} (hY : IsWellOrderable Y)
    (hXY : X ⊆ Y) : IsWellOrderable X := by
  obtain ⟨R,hR⟩ := hY
  exact ⟨R ∩ (X ×ˢ X),hR.restrictTo hXY⟩

end LO.FirstOrder.SetTheory
