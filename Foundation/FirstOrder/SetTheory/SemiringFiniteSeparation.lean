module

public import Foundation.FirstOrder.SetTheory.SemiringSplitPartitions
public import Foundation.FirstOrder.SetTheory.FinitePartitionAssembly

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A finite semiring partition can be refined along one source set. Every
child remains within an old parent, so any previous separations survive. -/
theorem IsSemiringOfSubsetsOn.exists_separating_partition_refinement
    {B X C A G : V} (hB : IsSemiringOfSubsetsOn B X)
    (hG : IsFinitePartitionIn B C G) (hA : A ∈ B) :
    ∃ F, IsFinitePartitionIn B C F ∧
      (∀ D ∈ F, D ⊆ A ∨ ∀ x ∈ D, x ∉ A) ∧
      ∀ D ∈ F, ∃ E ∈ G, D ⊆ E := by
  have hP : ℒₛₑₜ-relation[V] (fun E J ↦
      ∀ D ∈ J, D ⊆ E ∩ A ∨ D ⊆ E \ A) := by definability
  obtain ⟨R, hR, hRows, hF, _⟩ :=
    exists_finite_partition_assembly_of_definableRelation hG hP (by
      intro E hE
      obtain ⟨J, hJB, hJF, hJU, _, hSide, hJD⟩ := hB.exists_split_partition (hG.1 E hE) hA
      exact ⟨J, ⟨hJB, hJF, hJU, hJD⟩, hSide⟩)
  have hTag : ∀ D ∈ ⋃ˢ (R “ G), ∃ E ∈ G, D ∈ R ‘ E := by
    intro D hD
    obtain ⟨J, hJ, hDJ⟩ := mem_sUnion_iff.mp hD
    obtain ⟨E, hE, hEJ⟩ := mem_image_iff.mp hJ
    exact ⟨E, hE, (value_eq_of_kpair_mem hR hEJ).symm ▸ hDJ⟩
  refine ⟨⋃ˢ (R “ G), hF, ?_, ?_⟩
  · intro D hD
    obtain ⟨E, hE, hDE⟩ := hTag D hD
    rcases (hRows E hE).2 D hDE with hIn | hOut
    · exact Or.inl (fun x hx ↦ (mem_inter_iff.mp (hIn x hx)).2)
    · exact Or.inr (fun x hx ↦ (mem_sdiff_iff.mp (hOut x hx)).2)
  · intro D hD
    obtain ⟨E, hE, hDE⟩ := hTag D hD
    refine ⟨E, hE, ?_⟩
    intro x hx
    exact (hRows E hE).1.2.2.1 ▸ mem_sUnion_iff.mpr ⟨D, hDE, hx⟩

/-- A source member admits a finite disjoint semiring partition that lies
entirely on one side of every set in an arbitrary finite source family.
Only finite definable choice is used; no choice axiom is required. -/
theorem IsSemiringOfSubsetsOn.exists_finite_separating_partition
    {B X C H : V} (hB : IsSemiringOfSubsetsOn B X)
    (hC : C ∈ B) (hH : IsFinite H) (hHB : H ⊆ B) :
    ∃ G, IsFinitePartitionIn B C G ∧
      ∀ A ∈ H, ∀ D ∈ G, D ⊆ A ∨ ∀ x ∈ D, x ∉ A := by
  have h := finiteSet_induction (P := fun H : V ↦ H ⊆ B →
      ∃ G, IsFinitePartitionIn B C G ∧
        ∀ A ∈ H, ∀ D ∈ G, D ⊆ A ∨ ∀ x ∈ D, x ∉ A)
    (by definability) (by
      intro _
      refine ⟨{C}, ⟨?_, IsFinite.singleton C, ?_, ?_⟩, ?_⟩
      · intro D hD
        exact mem_singleton_iff.mp hD ▸ hC
      · ext x; simp
      · intro D hD E hE hne
        exact False.elim (hne ((mem_singleton_iff.mp hD).trans (mem_singleton_iff.mp hE).symm))
      · intro A hA
        exact False.elim (not_mem_empty hA)) (by
      intro A H ih hInsert
      obtain ⟨G, hG, hSep⟩ := ih (fun E hE ↦ hInsert E (mem_insert.mpr (Or.inr hE)))
      obtain ⟨F, hF, hSide, hParents⟩ := hB.exists_separating_partition_refinement hG
        (hInsert A (mem_insert.mpr (Or.inl rfl)))
      refine ⟨F, hF, ?_⟩
      intro E hE D hD
      rcases mem_insert.mp hE with rfl | hE
      · exact hSide D hD
      · obtain ⟨P, hP, hDP⟩ := hParents D hD
        rcases hSep E hE P hP with hIn | hOut
        · exact Or.inl (fun x hx ↦ hIn x (hDP x hx))
        · exact Or.inr (fun x hx ↦ hOut x (hDP x hx))) hH
  exact h hHB

/-- A finite disjoint source family contained in a source member can be
completed to a finite partition without changing any original member. -/
theorem IsSemiringOfSubsetsOn.exists_partition_extending_disjoint_family
    {B X C J : V} (hB : IsSemiringOfSubsetsOn B X) (hC : C ∈ B)
    (hJ : IsFinite J) (hJB : J ⊆ B) (hJC : ⋃ˢ J ⊆ C)
    (hDis : ∀ D ∈ J, ∀ E ∈ J, D ≠ E → D ∩ E = ∅) :
    ∃ F, IsFinitePartitionIn B C F ∧ J ⊆ F := by
  obtain ⟨G, hG, hSep⟩ := hB.exists_finite_separating_partition hC hJ hJB
  let K : V := {D ∈ G; ∀ A ∈ J, ∀ x ∈ D, x ∉ A}
  have hKG : K ⊆ G := by
    intro D hD
    exact (mem_sep_iff.mp hD).1
  have hOut : ∀ D ∈ K, ∀ A ∈ J, ∀ x ∈ D, x ∉ A := by
    intro D hD
    exact (mem_sep_iff.mp hD).2
  have hCross : ∀ D ∈ K, ∀ A ∈ J, D ∩ A = ∅ := by
    intro D hD A hA
    ext x
    constructor
    · intro hx
      exact False.elim (hOut D hD A hA x (mem_inter_iff.mp hx).1 (mem_inter_iff.mp hx).2)
    · intro hx; exact False.elim (not_mem_empty hx)
  refine ⟨J ∪ K, ⟨?_, hJ.union (IsFinite.of_subset hKG hG.2.1), ?_, ?_⟩, ?_⟩
  · intro D hD
    rcases mem_union_iff.mp hD with hD | hD
    · exact hJB D hD
    · exact hG.1 D (hKG D hD)
  · ext x
    constructor
    · intro hx
      obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
      rcases mem_union_iff.mp hD with hD | hD
      · exact hJC x (mem_sUnion_iff.mpr ⟨D, hD, hxD⟩)
      · exact hG.2.2.1 ▸ mem_sUnion_iff.mpr ⟨D, hKG D hD, hxD⟩
    · intro hx
      by_cases hxJ : x ∈ ⋃ˢ J
      · obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hxJ
        exact mem_sUnion_iff.mpr ⟨D, mem_union_iff.mpr (Or.inl hD), hxD⟩
      · obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp (hG.2.2.1.symm ▸ hx)
        have hDK : D ∈ K := by
          apply mem_sep_iff.mpr
          refine ⟨hD, ?_⟩
          intro A hA
          rcases hSep A hA D hD with hIn | hOutside
          · exact False.elim (hxJ (mem_sUnion_iff.mpr ⟨A, hA, hIn x hxD⟩))
          · exact hOutside
        exact mem_sUnion_iff.mpr ⟨D, mem_union_iff.mpr (Or.inr hDK), hxD⟩
  · intro D hD E hE hne
    rcases mem_union_iff.mp hD with hD | hD <;>
      rcases mem_union_iff.mp hE with hE | hE
    · exact hDis D hD E hE hne
    · rw [inter_comm]; exact hCross E hE D hD
    · exact hCross D hD E hE
    · exact hG.2.2.2 D (hKG D hD) E (hKG E hE) hne
  · intro D hD
    exact mem_union_iff.mpr (Or.inl hD)

end LO.FirstOrder.SetTheory
