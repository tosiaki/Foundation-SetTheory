module

public import Foundation.FirstOrder.SetTheory.ExtendedNonnegativeReal

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The extended nonnegative lower cuts are linearly ordered, including infinity. -/
theorem extendedNonnegativeRealLE_total {x y : V}
    (hx : x ∈ (extendedNonnegativeReals : V)) (hy : y ∈ (extendedNonnegativeReals : V)) :
    extendedNonnegativeRealLE x y ∨ extendedNonnegativeRealLE y x := by
  rcases mem_extendedNonnegativeReals.mp hx with rfl | hxFinite
  · exact Or.inr (extendedNonnegativeRealLE_infinity hy)
  rcases mem_extendedNonnegativeReals.mp hy with rfl | hyFinite
  · exact Or.inl (extendedNonnegativeRealLE_infinity hx)
  rcases realLE_total hxFinite.2.1 hyFinite.2.1 with hxy | hyx
  · exact Or.inl ⟨hx, hy, hxy.2.2⟩
  · exact Or.inr ⟨hy, hx, hyx.2.2⟩

theorem extendedNonnegativeRealLE_of_not_reverse {x y : V}
    (hx : x ∈ (extendedNonnegativeReals : V)) (hy : y ∈ (extendedNonnegativeReals : V))
    (hNot : ¬ extendedNonnegativeRealLE y x) : extendedNonnegativeRealLE x y :=
  (extendedNonnegativeRealLE_total hx hy).resolve_right hNot

/-- A finite real inequality between nonnegative values is also an extended inequality. -/
theorem realLE.to_extendedNonnegativeRealLE {x y : V}
    (hxy : realLE x y) (hx : realLE realZero x) : extendedNonnegativeRealLE x y :=
  ⟨mem_extendedNonnegativeReals.mpr (Or.inr hx),
    mem_extendedNonnegativeReals.mpr (Or.inr (realLE_trans hx hxy)), hxy.2.2⟩

end LO.FirstOrder.SetTheory
