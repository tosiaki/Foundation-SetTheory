module

public import Foundation.FirstOrder.SetTheory.FinitePartitionRefinement
public import Foundation.FirstOrder.SetTheory.RealBoxSemiring

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Two finite box partitions of the same set admit a finite disjoint box
refinement. Every original member is itself the union of its refinement pieces. -/
theorem exists_realBox_common_refinement {n C H K : V}
    (hH : H ⊆ realHalfOpenBoxes n) (hK : K ⊆ realHalfOpenBoxes n)
    (hHF : IsFinite H) (hKF : IsFinite K) (hHU : ⋃ˢ H = C) (hKU : ⋃ˢ K = C)
    (hHD : ∀ A ∈ H, ∀ E ∈ H, A ≠ E → A ∩ E = ∅)
    (hKD : ∀ A ∈ K, ∀ E ∈ K, A ≠ E → A ∩ E = ∅) :
    ∃ R, R ⊆ realHalfOpenBoxes n ∧ IsFinite R ∧ ⋃ˢ R = C ∧
      (∀ D ∈ R, ∀ F ∈ R, D ≠ F → D ∩ F = ∅) ∧
      (∀ A ∈ H, ⋃ˢ {D ∈ R; D ⊆ A} = A) ∧
      (∀ A ∈ K, ⋃ˢ {D ∈ R; D ⊆ A} = A) := by
  obtain ⟨R, hRB, hRF, hRU, _, hAll, hRD⟩ :=
    exists_finite_partition_common_refinement hH hK hHF hKF
      (fun _ hA _ hE ↦ realHalfOpenBoxes_inter_mem hA hE) hHD hKD
  have hRestriction : ∀ A J, A ⊆ C → ⋃ˢ J = C →
      (∀ E ∈ J, A ∩ E ∈ R) → ⋃ˢ {D ∈ R; D ⊆ A} = A := by
    intro A J hAC hJU hInter
    ext x
    constructor
    · intro hx
      obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
      exact (mem_sep_iff.mp hD).2 x hxD
    · intro hx
      have hxJ : x ∈ ⋃ˢ J := hJU.symm ▸ hAC x hx
      obtain ⟨E, hE, hxE⟩ := mem_sUnion_iff.mp hxJ
      refine mem_sUnion_iff.mpr ⟨A ∩ E, mem_sep_iff.mpr ⟨hInter E hE, ?_⟩,
        mem_inter_iff.mpr ⟨hx, hxE⟩⟩
      intro y hy
      exact (mem_inter_iff.mp hy).1
  refine ⟨R, hRB, hRF, ?_, hRD, ?_, ?_⟩
  · simpa only [hHU, hKU, inter_self] using hRU
  · intro A hA
    apply hRestriction A K _ hKU (hAll A hA)
    intro x hx
    exact hHU ▸ mem_sUnion_iff.mpr ⟨A, hA, hx⟩
  · intro A hA
    refine hRestriction A H ?_ hHU ?_
    · intro x hx
      exact hKU ▸ mem_sUnion_iff.mpr ⟨A, hA, hx⟩
    · intro E hE
      rw [inter_comm]
      exact hAll E hE A hA

end LO.FirstOrder.SetTheory
