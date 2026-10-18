module

public import Foundation.FirstOrder.SetTheory.OuterMeasureCoverCosts

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Splitting one source set along another gives a finite disjoint
partition entirely inside the semiring. Intermediate unions need not
belong to the semiring. -/
theorem IsSemiringOfSubsetsOn.exists_split_partition {B X C A : V}
    (hB : IsSemiringOfSubsetsOn B X) (hC : C ∈ B) (hA : A ∈ B) :
    ∃ H, H ⊆ B ∧ IsFinite H ∧ ⋃ˢ H = C ∧ C ∩ A ∈ H ∧
      (∀ D ∈ H, D ⊆ C ∩ A ∨ D ⊆ C \ A) ∧
      ∀ D ∈ H, ∀ E ∈ H, D ≠ E → D ∩ E = ∅ := by
  obtain ⟨K, hKB, hKF, hKU, hDis⟩ := hB.2.2.2 C hC A hA
  have hKD : ∀ D ∈ K, D ⊆ C \ A := by
    intro D hD x hx
    rw [← hKU]
    exact mem_sUnion_iff.mpr ⟨D, hD, hx⟩
  have hCross : ∀ D ∈ K, (C ∩ A) ∩ D = ∅ := by
    intro D hD
    ext x
    constructor
    · intro hx
      obtain ⟨hxCA, hxD⟩ := mem_inter_iff.mp hx
      exact False.elim ((mem_sdiff_iff.mp (hKD D hD x hxD)).2
        (mem_inter_iff.mp hxCA).2)
    · intro hx; exact False.elim (not_mem_empty hx)
  refine ⟨insert (C ∩ A) K, ?_, ?_, ?_, mem_insert.mpr (Or.inl rfl), ?_, ?_⟩
  · intro D hD
    rcases mem_insert.mp hD with rfl | hD
    · exact hB.2.2.1 C hC A hA
    · exact hKB D hD
  · have he : insert (C ∩ A) K = {C ∩ A} ∪ K := by ext x; simp
    rw [he]
    exact (IsFinite.singleton _).union hKF
  · ext x
    constructor
    · intro hx
      obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
      rcases mem_insert.mp hD with rfl | hD
      · exact (mem_inter_iff.mp hxD).1
      · exact (mem_sdiff_iff.mp (hKD D hD x hxD)).1
    · intro hx
      by_cases hxA : x ∈ A
      · exact mem_sUnion_iff.mpr ⟨C ∩ A, mem_insert.mpr (Or.inl rfl),
          mem_inter_iff.mpr ⟨hx, hxA⟩⟩
      · have hxK : x ∈ ⋃ˢ K := hKU.symm ▸ mem_sdiff_iff.mpr ⟨hx, hxA⟩
        obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hxK
        exact mem_sUnion_iff.mpr ⟨D, mem_insert.mpr (Or.inr hD), hxD⟩
  · intro D hD
    rcases mem_insert.mp hD with rfl | hD
    · exact Or.inl (subset_refl _)
    · exact Or.inr (hKD D hD)
  · intro D hD E hE hne
    rcases mem_insert.mp hD with rfl | hD <;>
      rcases mem_insert.mp hE with rfl | hE
    · exact False.elim (hne rfl)
    · exact hCross E hE
    · rw [inter_comm]; exact hCross D hD
    · exact hDis D hD E hE hne

end LO.FirstOrder.SetTheory
