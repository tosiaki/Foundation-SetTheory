module

public import Foundation.FirstOrder.SetTheory.InternalUniversalProjectiveExistence
public import Foundation.FirstOrder.SetTheory.BorelHierarchyStrictness

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- No section of a universal Sigma relation can be its antidiagonal. -/
theorem IsInternalUniversalProjectiveSigma.antiDiagonal_not_mem {R n : V}
    (hR : IsInternalUniversalProjectiveSigma R (baireSpace : V) n) :
    antiDiagonal R (Topology.space (baireSpace : V)) ∉
      internalProjectiveSigma (baireSpace : V) n := by
  intro hA
  obtain ⟨y, hy, he⟩ := hR.2.2 _ hA
  exact antiDiagonal_ne_relationSection hy he.symm

theorem IsInternalUniversalProjectiveSigma.exists_sigma_not_pi {R n : V}
    (hn : n ∈ (ω : V))
    (hR : IsInternalUniversalProjectiveSigma R (baireSpace : V) n) :
    ∃ A, A ∈ internalProjectiveSigma (baireSpace : V) n ∧
      A ∉ internalProjectivePi (baireSpace : V) n := by
  let X := Topology.space (baireSpace : V)
  let A := filterPreimage (binaryDiagonalMap X) X R
  have hA : A ∈ internalProjectiveSigma (baireSpace : V) n :=
    baireSpace_isTopologicalSpace.binaryDiagonalMap_continuous.internalProjectiveSigma_preimage
      hn baireSpace_isTopologicalSpace
      (binaryProductSpace_isTopologicalSpace baireSpace_isTopologicalSpace
        baireSpace_isTopologicalSpace) hR.1
  refine ⟨A, hA, ?_⟩
  intro hPi
  have hc := (mem_internalProjectivePi.mp hPi).2
  rw [← antiDiagonal_eq_complement_preimage R X] at hc
  exact hR.antiDiagonal_not_mem hc

theorem IsInternalUniversalProjectiveSigma.exists_pi_not_sigma {R n : V}
    (hn : n ∈ (ω : V))
    (hR : IsInternalUniversalProjectiveSigma R (baireSpace : V) n) :
    ∃ A, A ∈ internalProjectivePi (baireSpace : V) n ∧
      A ∉ internalProjectiveSigma (baireSpace : V) n := by
  obtain ⟨A, hA, hNot⟩ := hR.exists_sigma_not_pi hn
  have hSub := (mem_internalProjectiveSigma.mp hA).1
  refine ⟨Topology.space (baireSpace : V) \ A, ?_, ?_⟩
  · apply mem_internalProjectivePi.mpr
    refine ⟨fun _ hx ↦ (mem_sdiff_iff.mp hx).1, ?_⟩
    rwa [relativeComplement_involutive hSub]
  · intro hc
    exact hNot (mem_internalProjectivePi.mpr ⟨hSub, hc⟩)

/-- Every internal projective level on Baire space separates Sigma from
Pi, in ZF without countable choice. -/
theorem baireSpace_exists_internalProjectiveSigma_not_pi {n : V}
    (hn : n ∈ (ω : V)) :
    ∃ A : V, A ∈ internalProjectiveSigma (baireSpace : V) n ∧
      A ∉ internalProjectivePi (baireSpace : V) n := by
  obtain ⟨R, hR⟩ := baireSpace_exists_internalUniversalProjectiveSigma hn
  exact hR.exists_sigma_not_pi hn

theorem baireSpace_exists_internalProjectivePi_not_sigma {n : V}
    (hn : n ∈ (ω : V)) :
    ∃ A : V, A ∈ internalProjectivePi (baireSpace : V) n ∧
      A ∉ internalProjectiveSigma (baireSpace : V) n := by
  obtain ⟨R, hR⟩ := baireSpace_exists_internalUniversalProjectiveSigma hn
  exact hR.exists_pi_not_sigma hn

theorem baireSpace_exists_projectiveSigma_not_pi (n : ℕ) :
    ∃ A : V, A ∈ projectiveSigma n (baireSpace : V) ∧ A ∉ projectivePi n (baireSpace : V) := by
  simpa only [internalProjectiveSigma_standard, internalProjectivePi_standard] using
    baireSpace_exists_internalProjectiveSigma_not_pi (V := V) (projectiveStandardIndex_mem_omega n)

theorem baireSpace_exists_projectivePi_not_sigma (n : ℕ) :
    ∃ A : V, A ∈ projectivePi n (baireSpace : V) ∧ A ∉ projectiveSigma n (baireSpace : V) := by
  simpa only [internalProjectiveSigma_standard, internalProjectivePi_standard] using
    baireSpace_exists_internalProjectivePi_not_sigma (V := V) (projectiveStandardIndex_mem_omega n)

end LO.FirstOrder.SetTheory
