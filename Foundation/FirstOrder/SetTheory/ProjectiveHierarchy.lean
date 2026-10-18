module

public import Foundation.FirstOrder.SetTheory.ProjectiveFamilies

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Finite projective levels, indexed externally by natural numbers.
Level zero is Σ¹₁. Each level is an internal set of subsets; this
definition does not assert the existence of an internal ω-sequence. -/
noncomputable def projectiveSigma : ℕ → V → V
  | 0, T => analyticFamily T
  | n + 1, T => projectiveSuccessorFamily (Topology.space T)
      (Topology.space (baireSpace : V))
      (projectiveSigma n (binaryProductSpace T (baireSpace : V)))

/-- The complementary projective pointclass, with Π¹₁ at level zero. -/
noncomputable def projectivePi (n : ℕ) (T : V) : V :=
  complementFamily (Topology.space T) (projectiveSigma n T)

@[simp] theorem projectiveSigma_zero (T : V) :
    projectiveSigma 0 T = analyticFamily T := rfl

@[simp] theorem mem_projectiveSigma_zero {T A : V} :
    A ∈ projectiveSigma 0 T ↔ IsClosedBaireProjection T A :=
  mem_analyticFamily

@[simp] theorem mem_projectivePi {n : ℕ} {T A : V} :
    A ∈ projectivePi n T ↔ A ⊆ Topology.space T ∧
      Topology.space T \ A ∈ projectiveSigma n T := mem_complementFamily

theorem projectiveSigma_subset_power (n : ℕ) (T : V) :
    projectiveSigma n T ⊆ ℘ (Topology.space T) := by
  cases n with
  | zero =>
    intro A hA
    exact mem_power_iff.mpr ((mem_projectionFamily.mp hA).1)
  | succ n =>
    intro A hA
    exact mem_power_iff.mpr ((mem_projectiveSuccessorFamily.mp hA).1)

/-- The next additive level consists precisely of projections of members
of the preceding complementary level on the product space. -/
theorem projectiveSigma_succ (n : ℕ) (T : V) :
    projectiveSigma (n + 1) T =
      projectionFamily (Topology.space T) (Topology.space (baireSpace : V))
        (projectivePi n (binaryProductSpace T (baireSpace : V))) := by
  simp only [projectiveSigma, projectiveSuccessorFamily, projectivePi,
    space_binaryProductSpace]

theorem mem_projectiveSigma_succ {n : ℕ} {T A : V} :
    A ∈ projectiveSigma (n + 1) T ↔
      ∃ R ∈ projectivePi n (binaryProductSpace T (baireSpace : V)),
        firstProjection R (Topology.space T)
          (Topology.space (baireSpace : V)) = A := by
  rw [projectiveSigma_succ, mem_projectionFamily]
  constructor
  · exact fun h ↦ h.2
  · rintro ⟨R, hR, rfl⟩
    exact ⟨fun x hx ↦ (mem_firstProjection.mp hx).1, R, hR, rfl⟩

theorem projectivePi_complement {n : ℕ} {T A : V}
    (hA : A ∈ projectivePi n T) :
    Topology.space T \ A ∈ projectiveSigma n T :=
  (mem_projectivePi.mp hA).2

theorem projectiveSigma_complement {n : ℕ} {T A : V}
    (hA : A ∈ projectiveSigma n T) :
    Topology.space T \ A ∈ projectivePi n T := by
  apply mem_projectivePi.mpr
  refine ⟨fun _ hx ↦ (mem_sdiff_iff.mp hx).1, ?_⟩
  rw [relativeComplement_involutive (mem_power_iff.mp
    (projectiveSigma_subset_power n T _ hA))]
  exact hA

end LO.FirstOrder.SetTheory
