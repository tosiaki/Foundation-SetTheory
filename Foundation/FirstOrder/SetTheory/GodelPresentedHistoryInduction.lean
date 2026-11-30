module

public import Foundation.FirstOrder.SetTheory.GodelPresentedFiniteHistories
public import Foundation.FirstOrder.SetTheory.FiniteHistoryInduction

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- One-sided successor agreement suffices: the local comparator need only be
correct after its input comparison has been identified as the original one. -/
theorem godelPresentedFiniteHistory_eq_of_recursion {A R k F : V}
    (hk : k ∈ (ω : V)) (hF : IsFunction F) (hd : domain F = succ k)
    (hZero : F ‘ (0 : V) = godelPresentedRoundTable A R 0)
    (hStep : ∀ i ∈ k,
      F ‘ i = godelPresentedRoundTable A R i →
      F ‘ (succ i) = godelPresentedRoundTable A R (succ i)) :
    F = godelPresentedFiniteHistory A R k :=
  classFunctionRestriction_eq_of_finite_recursion (godelPresentedRoundTable A R)
    (by definability) hk hF hd hZero hStep

end LO.FirstOrder.SetTheory
