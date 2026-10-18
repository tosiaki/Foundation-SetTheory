module

public import Foundation.FirstOrder.SetTheory.InternalUniversalProjectiveSets

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Universal projective relations exist at every internal natural-number
level of every second-countable space, in ZF. -/
theorem internalUniversalProjectiveSigma_exists_all :
    ∀ n ∈ (ω : V), ∀ T, IsTopologicalSpace T → IsSecondCountable T →
      ∃ R, IsInternalUniversalProjectiveSigma R T n := by
  let Q := fun n T : V ↦ ∃ R, IsInternalUniversalProjectiveSigma R T n
  have hQ : ℒₛₑₜ-relation[V] Q := by dsimp [Q]; definability
  letI := hQ
  let P := fun n : V ↦ ∀ T, IsTopologicalSpace T → IsSecondCountable T → Q n T
  have hP : ℒₛₑₜ-predicate[V] P := by dsimp [P]; definability
  apply naturalNumber_induction (P := P) hP
  · intro T hT hSecond
    obtain ⟨R, hR⟩ := hSecond.exists_universal_projectiveSigma 0 hT
    refine ⟨R, ?_⟩
    simpa only [IsInternalUniversalProjectiveSigma, IsUniversalProjectiveSigma,
      zero_def, internalProjectiveSigma_zero_eq_external] using hR
  · intro n hn ih T hT hSecond
    have hProd := binaryProductSpace_isTopologicalSpace hT baireSpace_isTopologicalSpace
    have hCount := hSecond.binaryProduct hT baireSpace_isTopologicalSpace baireSpace_secondCountable
    obtain ⟨R, hR⟩ := ih _ hProd hCount
    exact ⟨_, hR.complement.project hn hT⟩

theorem IsSecondCountable.exists_internalUniversalProjectiveSigma {n T : V}
    (hn : n ∈ (ω : V)) (hT : IsTopologicalSpace T) (hSecond : IsSecondCountable T) :
    ∃ R, IsInternalUniversalProjectiveSigma R T n :=
  internalUniversalProjectiveSigma_exists_all n hn T hT hSecond

theorem IsSecondCountable.exists_internalUniversalProjectivePi {n T : V}
    (hn : n ∈ (ω : V)) (hT : IsTopologicalSpace T) (hSecond : IsSecondCountable T) :
    ∃ R, IsInternalUniversalProjectivePi R T n := by
  obtain ⟨R, hR⟩ := hSecond.exists_internalUniversalProjectiveSigma hn hT
  exact ⟨_, hR.complement⟩

theorem baireSpace_exists_internalUniversalProjectiveSigma {n : V} (hn : n ∈ (ω : V)) :
    ∃ R : V, IsInternalUniversalProjectiveSigma R baireSpace n :=
  baireSpace_secondCountable.exists_internalUniversalProjectiveSigma hn baireSpace_isTopologicalSpace

theorem baireSpace_exists_internalUniversalProjectivePi {n : V} (hn : n ∈ (ω : V)) :
    ∃ R : V, IsInternalUniversalProjectivePi R baireSpace n :=
  baireSpace_secondCountable.exists_internalUniversalProjectivePi hn baireSpace_isTopologicalSpace

end LO.FirstOrder.SetTheory
