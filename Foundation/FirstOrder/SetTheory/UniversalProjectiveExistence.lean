module

public import Foundation.FirstOrder.SetTheory.UniversalAnalyticSets
public import Foundation.FirstOrder.SetTheory.BinaryProductSecondCountable

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem baireSpace_secondCountable : IsSecondCountable (baireSpace : V) := by
  simpa only [baireMetricSpace_topologicalSpace_eq] using
    (baireMetricSpace_isPolishMetricSpace (V := V)).secondCountable

theorem IsSecondCountable.baireProductTower (n : ℕ) {T : V}
    (hT : IsTopologicalSpace T) (hSecond : IsSecondCountable T) :
    IsSecondCountable (baireProductTower n T) := by
  induction n generalizing T with
  | zero => exact hSecond
  | succ n ih =>
    exact ih (binaryProductSpace_isTopologicalSpace hT baireSpace_isTopologicalSpace)
      (hSecond.binaryProduct hT baireSpace_isTopologicalSpace baireSpace_secondCountable)

/-- Universal projective sets at all finite levels of any second-countable
space. The construction and countable-product bases require only ZF. -/
theorem IsSecondCountable.exists_universal_projectiveSigma (n : ℕ) {T : V}
    (hT : IsTopologicalSpace T) (hSecond : IsSecondCountable T) :
    ∃ U, IsUniversalProjectiveSigma U T n :=
  LO.FirstOrder.SetTheory.exists_universal_projectiveSigma n hT
    (fun m ↦ hSecond.baireProductTower (m + 1) hT)

theorem IsSecondCountable.exists_universal_projectivePi (n : ℕ) {T : V}
    (hT : IsTopologicalSpace T) (hSecond : IsSecondCountable T) :
    ∃ U, IsUniversalProjectivePi U T n :=
  LO.FirstOrder.SetTheory.exists_universal_projectivePi n hT
    (fun m ↦ hSecond.baireProductTower (m + 1) hT)

theorem baireSpace_exists_universal_projectiveSigma (n : ℕ) :
    ∃ U : V, IsUniversalProjectiveSigma U baireSpace n :=
  baireSpace_secondCountable.exists_universal_projectiveSigma n baireSpace_isTopologicalSpace

theorem baireSpace_exists_universal_projectivePi (n : ℕ) :
    ∃ U : V, IsUniversalProjectivePi U baireSpace n :=
  baireSpace_secondCountable.exists_universal_projectivePi n baireSpace_isTopologicalSpace

end LO.FirstOrder.SetTheory
