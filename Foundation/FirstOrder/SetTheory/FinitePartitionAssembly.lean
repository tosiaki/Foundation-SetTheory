module

public import Foundation.FirstOrder.SetTheory.FiniteSetInduction
public import Foundation.FirstOrder.SetTheory.FiniteDefinableChoice

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A finite disjoint partition using members of B. Empty members are allowed. -/
def IsFinitePartitionIn (B A J : V) : Prop :=
  J ⊆ B ∧ IsFinite J ∧ ⋃ˢ J = A ∧
    ∀ D ∈ J, ∀ F ∈ J, D ≠ F → D ∩ F = ∅

instance IsFinitePartitionIn.definable : ℒₛₑₜ-relation₃[V] IsFinitePartitionIn := by
  unfold IsFinitePartitionIn
  definability

/-- Refining each member of a finite disjoint family yields a finite disjoint
family with the same union. Nonempty children have unique parents; empty
children may occur in more than one row. -/
theorem finite_partition_refinement_assembly {B H R : V}
    (hH : IsFinite H) (hR : R ∈ (℘ B) ^ H)
    (hFinite : ∀ A ∈ H, IsFinite (R ‘ A))
    (hUnion : ∀ A ∈ H, ⋃ˢ (R ‘ A) = A)
    (hParents : ∀ A ∈ H, ∀ E ∈ H, A ≠ E → A ∩ E = ∅)
    (hRows : ∀ A ∈ H, ∀ D ∈ R ‘ A, ∀ F ∈ R ‘ A, D ≠ F → D ∩ F = ∅) :
    ⋃ˢ (R “ H) ⊆ B ∧ IsFinite (⋃ˢ (R “ H)) ∧
      ⋃ˢ (⋃ˢ (R “ H)) = ⋃ˢ H ∧
      (∀ D ∈ ⋃ˢ (R “ H), ∀ F ∈ ⋃ˢ (R “ H), D ≠ F → D ∩ F = ∅) ∧
      (∀ A ∈ H, ⋃ˢ {D ∈ ⋃ˢ (R “ H); D ⊆ A} = A) ∧
      ∀ D ∈ ⋃ˢ (R “ H), IsNonempty D → ∃! A, A ∈ H ∧ D ∈ R ‘ A := by
  classical
  have hTag : ∀ D ∈ ⋃ˢ (R “ H), ∃ A ∈ H, D ∈ R ‘ A := by
    intro D hD
    obtain ⟨J, hJ, hDJ⟩ := mem_sUnion_iff.mp hD
    obtain ⟨A, hA, hAJ⟩ := mem_image_iff.mp hJ
    exact ⟨A, hA, (value_eq_of_kpair_mem hR hAJ).symm ▸ hDJ⟩
  have hAll : ∀ A ∈ H, ∀ D ∈ R ‘ A, D ∈ ⋃ˢ (R “ H) := by
    intro A hA D hD
    obtain ⟨J, _, hAJ⟩ := exists_of_mem_function hR A hA
    refine mem_sUnion_iff.mpr ⟨J, mem_image_iff.mpr ⟨A, hA, hAJ⟩, ?_⟩
    exact value_eq_of_kpair_mem hR hAJ ▸ hD
  have hChild : ∀ A ∈ H, ∀ D ∈ R ‘ A, D ⊆ A := by
    intro A hA D hD x hx
    exact hUnion A hA ▸ mem_sUnion_iff.mpr ⟨D, hD, hx⟩
  have hParentUnique : ∀ A ∈ H, ∀ E ∈ H, ∀ D,
      D ∈ R ‘ A → D ∈ R ‘ E → IsNonempty D → A = E := by
    intro A hA E hE D hDA hDE hne
    by_contra hAE
    obtain ⟨x, hx⟩ := hne
    have hbad := mem_inter_iff.mpr ⟨hChild A hA D hDA x hx, hChild E hE D hDE x hx⟩
    rw [hParents A hA E hE hAE] at hbad
    exact not_mem_empty hbad
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro D hD
    obtain ⟨A, hA, hDA⟩ := hTag D hD
    exact (mem_power_iff.mp (range_subset_of_mem_function hR _ (value_mem_range hR hA))) D hDA
  · apply (hH.image_of_mem_function hR (subset_refl H)).sUnion
    intro J hJ
    obtain ⟨A, hA, hAJ⟩ := mem_image_iff.mp hJ
    exact value_eq_of_kpair_mem hR hAJ ▸ hFinite A hA
  · ext x
    constructor
    · intro hx
      obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
      obtain ⟨A, hA, hDA⟩ := hTag D hD
      exact mem_sUnion_iff.mpr ⟨A, hA, hChild A hA D hDA x hxD⟩
    · intro hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
      rw [← hUnion A hA] at hxA
      obtain ⟨D, hDA, hxD⟩ := mem_sUnion_iff.mp hxA
      exact mem_sUnion_iff.mpr ⟨D, hAll A hA D hDA, hxD⟩
  · intro D hD F hF hDF
    obtain ⟨A, hA, hDA⟩ := hTag D hD
    obtain ⟨E, hE, hFE⟩ := hTag F hF
    by_cases hAE : A = E
    · subst E
      exact hRows A hA D hDA F hFE hDF
    · ext x
      constructor
      · intro hx
        obtain ⟨hxD, hxF⟩ := mem_inter_iff.mp hx
        have hbad := mem_inter_iff.mpr ⟨hChild A hA D hDA x hxD, hChild E hE F hFE x hxF⟩
        rw [hParents A hA E hE hAE] at hbad
        exact False.elim (not_mem_empty hbad)
      · intro hx
        exact False.elim (not_mem_empty hx)
  · intro A hA
    ext x
    constructor
    · intro hx
      obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
      exact (mem_sep_iff.mp hD).2 x hxD
    · intro hx
      rw [← hUnion A hA] at hx
      obtain ⟨D, hDA, hxD⟩ := mem_sUnion_iff.mp hx
      exact mem_sUnion_iff.mpr ⟨D,
        mem_sep_iff.mpr ⟨hAll A hA D hDA, hChild A hA D hDA⟩, hxD⟩
  · intro D hD hne
    obtain ⟨A, hA, hDA⟩ := hTag D hD
    exact ⟨A, ⟨hA, hDA⟩, fun E hE ↦ hParentUnique E hE.1 A hA D hE.2 hDA hne⟩

/-- Separately existing row refinements can be selected and assembled in ZF.
An additional definable property of every row is retained by the selection. -/
theorem exists_finite_partition_assembly_of_definableRelation
    {B C H : V} {P : V → V → Prop}
    (hH : IsFinitePartitionIn B C H) (hP : ℒₛₑₜ-relation[V] P)
    (hTotal : ∀ A ∈ H, ∃ J, IsFinitePartitionIn B A J ∧ P A J) :
    ∃ R ∈ (℘ B) ^ H,
      (∀ A ∈ H, IsFinitePartitionIn B A (R ‘ A) ∧ P A (R ‘ A)) ∧
      IsFinitePartitionIn B C (⋃ˢ (R “ H)) ∧
      ∀ D ∈ ⋃ˢ (R “ H), IsNonempty D → ∃! A, A ∈ H ∧ D ∈ R ‘ A := by
  letI := hP
  have hQ : ℒₛₑₜ-relation[V] (fun A J ↦ IsFinitePartitionIn B A J ∧ P A J) := by
    definability
  obtain ⟨R, hR, hRows⟩ := exists_function_on_finite_of_definableRelation hH.2.1 hQ (by
    intro A hA
    obtain ⟨J, hJ, hPJ⟩ := hTotal A hA
    exact ⟨J, mem_power_iff.mpr hJ.1, hJ, hPJ⟩)
  obtain ⟨hRB, hRF, hRU, hRD, _, hUnique⟩ := finite_partition_refinement_assembly
    hH.2.1 hR (fun A hA ↦ (hRows A hA).1.2.1)
    (fun A hA ↦ (hRows A hA).1.2.2.1) hH.2.2.2
    (fun A hA ↦ (hRows A hA).1.2.2.2)
  exact ⟨R, hR, hRows, ⟨hRB, hRF, hRU.trans hH.2.2.1, hRD⟩, hUnique⟩

end LO.FirstOrder.SetTheory
