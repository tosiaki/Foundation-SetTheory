module

public import Foundation.FirstOrder.SetTheory.RealSeries

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A uniform bound on translated elements passes to their supremum.
This avoids epsilon choices when taking limits in measure inequalities. -/
theorem IsLeastUpperBound.add_le_of_forall {A s t u : V}
    (hs : IsLeastUpperBound A s) (ht : t ∈ (reals : V)) (hu : u ∈ (reals : V))
    (h : ∀ x ∈ A, realLE (realAdd x t) u) : realLE (realAdd s t) u := by
  have hneg := realNeg_mem_reals ht
  have hUpper : IsUpperBound A (realAdd u (realNeg t)) := by
    refine ⟨realAdd_mem_reals hu hneg, ?_⟩
    intro x hx
    have hxR := (hs.1.2 x hx).1
    have hh := realLE_add_right (h x hx) hneg
    rw [realAdd_assoc hxR ht hneg, realAdd_right_neg ht, realAdd_zero_right hxR] at hh
    exact hh
  have hh := realLE_add_right (hs.2 _ hUpper) ht
  rw [realAdd_assoc hu hneg ht, realAdd_left_neg ht, realAdd_zero_right hu] at hh
  exact hh

theorem realLE_of_add_right_le {x y z : V}
    (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) (hz : z ∈ (reals : V))
    (h : realLE (realAdd x z) (realAdd y z)) : realLE x y := by
  have hn := realNeg_mem_reals hz
  have hh := realLE_add_right h hn
  simpa only [realAdd_assoc hx hz hn, realAdd_assoc hy hz hn,
    realAdd_right_neg hz, realAdd_zero_right hx, realAdd_zero_right hy] using hh

end LO.FirstOrder.SetTheory
