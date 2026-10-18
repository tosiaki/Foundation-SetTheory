module

public import Foundation.FirstOrder.SetTheory.SemiringFiniteSeparation
public import Foundation.FirstOrder.SetTheory.SemiringSourceMonotonicity
public import Foundation.FirstOrder.SetTheory.IndexedExtendedSumSubsets
public import Foundation.FirstOrder.SetTheory.ExtendedFiniteSumSupport
public import Foundation.FirstOrder.SetTheory.ExtendedFiniteIndexedBounds
public import Foundation.FirstOrder.SetTheory.ExtendedFiniteIndexedRowSums
public import Foundation.FirstOrder.SetTheory.FiniteImageIndexedSumBounds
public import Foundation.FirstOrder.SetTheory.IndexedExtendedRowCosts

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A finite disjoint subfamily lying inside a source member has total mass
bounded by that source member. Its union need not itself lie in the semiring. -/
theorem IsExtendedFinitePartitionAdditiveOn.disjoint_family_sum_le {μ B X C J s : V}
    (hAdd : IsExtendedFinitePartitionAdditiveOn μ B)
    (hB : IsSemiringOfSubsetsOn B X)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B) (hC : C ∈ B)
    (hJ : IsFinite J) (hJB : J ⊆ B) (hJC : ⋃ˢ J ⊆ C)
    (hDis : ∀ D ∈ J, ∀ E ∈ J, D ≠ E → D ∩ E = ∅)
    (hs : HasIndexedExtendedSum (μ ↾ J) J s) :
    extendedNonnegativeRealLE s (μ ‘ C) := by
  obtain ⟨F, hF, hJF⟩ := hB.exists_partition_extending_disjoint_family hC hJ hJB hJC hDis
  have hFull : HasIndexedExtendedSum (μ ↾ F) F (μ ‘ C) :=
    hAdd.2 C hC F hF.1 hF.2.1 hF.2.2.1 hF.2.2.2
  apply hs.le_of_subset hFull hJF
  intro D hD
  rw [restrict_value_eq_on_domain hμ hs.1 hD,
    restrict_value_eq_on_domain hμ hFull.1 (hJF D hD)]

/-- A finite semiring cover bounds the mass of a source member by the sum
of the covering masses. Covers may overlap, and values may be infinite. -/
theorem IsExtendedFinitePartitionAdditiveOn.finite_cover_le {μ B X C H t : V}
    (hAdd : IsExtendedFinitePartitionAdditiveOn μ B)
    (hB : IsSemiringOfSubsetsOn B X)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B) (hC : C ∈ B)
    (hH : IsFinite H) (hHB : H ⊆ B) (hCover : C ⊆ ⋃ˢ H)
    (ht : HasIndexedExtendedSum (μ ↾ H) H t) :
    extendedNonnegativeRealLE (μ ‘ C) t := by
  classical
  obtain ⟨G, hG, hSep⟩ := hB.exists_finite_separating_partition hC hH hHB
  let L := {D ∈ G; D ≠ (∅ : V)}
  have hLG : L ⊆ G := sep_subset
  have hLB : L ⊆ B := fun D hD ↦ hG.1 D (hLG D hD)
  have hLF : IsFinite L := IsFinite.of_subset hLG hG.2.1
  have hParent : ∀ D ∈ L, ∃ A ∈ H, D ⊆ A := by
    intro D hD
    obtain ⟨x, hxD⟩ := ne_empty_iff_isNonempty.mp (mem_sep_iff.mp hD).2
    have hxC : x ∈ C := hG.2.2.1 ▸ mem_sUnion_iff.mpr ⟨D, hLG D hD, hxD⟩
    obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp (hCover x hxC)
    rcases hSep A hA D (hLG D hD) with hDA | hDis
    · exact ⟨A, hA, hDA⟩
    · exact False.elim (hDis x hxD hxA)
  obtain ⟨f, hf, hOwner⟩ := exists_function_on_finite_of_definableRelation hLF
    (show ℒₛₑₜ-relation[V] (fun D A ↦ D ⊆ A) from by definability) hParent
  let Row := fun A : V ↦ {D ∈ L; f ‘ D = A}
  have hRowDef : ℒₛₑₜ-function₁[V] Row := by
    have hd : ℒₛₑₜ-relation[V] (fun J A ↦ ∀ D, D ∈ J ↔ D ∈ L ∧ f ‘ D = A) := by
      definability
    apply hd.of_iff
    intro v
    change v 0 = Row (v 1) ↔ _
    simp only [mem_ext_iff, Row, mem_sep_iff]
  have hRowLB : ∀ A, Row A ⊆ B := fun A D hD ↦ hLB D (mem_sep_iff.mp hD).1
  obtain ⟨R, hR, hRg⟩ := graph_exists_mem_function_of_definableFunction H (℘ B) Row
    hRowDef (fun A _ ↦ mem_power_iff.mpr (hRowLB A))
  have hRv : ∀ A ∈ H, R ‘ A = Row A := fun A hA ↦
    value_eq_of_kpair_mem hR ((hRg A hA (Row A)).mpr rfl)
  have hRowL : ∀ A ∈ H, R ‘ A ⊆ L := by
    intro A hA D hD
    rw [hRv A hA] at hD
    exact (mem_sep_iff.mp hD).1
  have hRowB : ∀ A ∈ H, R ‘ A ⊆ B :=
    fun A hA D hD ↦ hLB D (hRowL A hA D hD)
  have hRowFinite : ∀ A ∈ H, IsFinite (R ‘ A) :=
    fun A hA ↦ IsFinite.of_subset (hRowL A hA) hLF
  have hRowDis : ∀ A ∈ H, ∀ D ∈ R ‘ A, ∀ E ∈ R ‘ A,
      D ≠ E → D ∩ E = ∅ := by
    intro A hA D hD E hE hDE
    exact hG.2.2.2 D (hLG D (hRowL A hA D hD))
      E (hLG E (hRowL A hA E hE)) hDE
  have hRowInside : ∀ A ∈ H, ⋃ˢ (R ‘ A) ⊆ A := by
    intro A hA x hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
    rw [hRv A hA] at hD
    obtain ⟨hDL, hDA⟩ := mem_sep_iff.mp hD
    exact hDA ▸ hOwner D hDL x hxD
  obtain ⟨ν, hν, hRowSum⟩ := exists_indexedExtendedRowCosts hR hμ
  obtain ⟨s, hs⟩ := exists_indexedExtendedSum hν
  have hOverlap : ∀ A ∈ H, ∀ E ∈ H, A ≠ E →
      ∀ D ∈ R ‘ A, D ∈ R ‘ E → μ ‘ D = realZero := by
    intro A hA E hE hAE D hDA hDE
    rw [hRv A hA] at hDA
    rw [hRv E hE] at hDE
    exact False.elim (hAE ((mem_sep_iff.mp hDA).2.symm.trans (mem_sep_iff.mp hDE).2))
  have hFlat : ⋃ˢ (R “ H) = L := by
    ext D
    constructor
    · intro hD
      obtain ⟨J, hJ, hDJ⟩ := mem_sUnion_iff.mp hD
      obtain ⟨A, hA, hAJ⟩ := mem_image_iff.mp hJ
      exact hRowL A hA D ((value_eq_of_kpair_mem hR hAJ).symm ▸ hDJ)
    · intro hD
      have hA : f ‘ D ∈ H := range_subset_of_mem_function hf _ (value_mem_range hf hD)
      have hDR : D ∈ R ‘ (f ‘ D) := by
        rw [hRv _ hA]
        exact mem_sep_iff.mpr ⟨hD, rfl⟩
      obtain ⟨J, _, hAJ⟩ := exists_of_mem_function hR (f ‘ D) hA
      exact mem_sUnion_iff.mpr ⟨J, mem_image_iff.mpr ⟨f ‘ D, hA, hAJ⟩,
        (value_eq_of_kpair_mem hR hAJ) ▸ hDR⟩
  have hFlatten := finite_indexed_rows_sum hH hR hμ hs hRowFinite hRowSum hOverlap
  rw [hFlat] at hFlatten
  have hGSum : HasIndexedExtendedSum (μ ↾ G) G (μ ‘ C) :=
    hAdd.2 C hC G hG.1 hG.2.1 hG.2.2.1 hG.2.2.2
  have hEq : μ ‘ C = s := by
    apply hGSum.eq_of_finite_support_congr hFlatten hG.2.1 hLF
    · intro D hDG hDL
      rw [restrict_value_eq_on_domain hμ hGSum.1 hDG,
        restrict_value_eq_on_domain hμ hFlatten.1 hDL]
    · intro D hDG hDL
      have hEmpty : D = ∅ := by
        by_contra hne
        exact hDL (mem_sep_iff.mpr ⟨hDG, hne⟩)
      rw [restrict_value_eq_on_domain hμ hGSum.1 hDG, hEmpty, hAdd.1]
    · intro D hDL hDG
      exact False.elim (hDG (hLG D hDL))
  have hBound : extendedNonnegativeRealLE s t := by
    apply hs.finite_mono ht hH
    intro A hA
    rw [restrict_value_eq_on_domain hμ ht.1 hA]
    exact hAdd.disjoint_family_sum_le hB hμ (hHB A hA) (hRowFinite A hA)
      (hRowB A hA) (hRowInside A hA) (hRowDis A hA) (hRowSum A hA)
  exact hEq.symm ▸ hBound

/-- The finite-cover bound in an enumeration, counting repeated covering sets
with their full multiplicity rather than silently dropping repeated costs. -/
theorem IsExtendedFinitePartitionAdditiveOn.finite_cover_le_partialSum
    {μ B X C f a p N : V} (hAdd : IsExtendedFinitePartitionAdditiveOn μ B)
    (hB : IsSemiringOfSubsetsOn B X)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B) (hC : C ∈ B)
    (hf : f ∈ B ^ (ω : V)) (hp : IsExtendedNonnegativePartialSumSequence a p)
    (hN : N ∈ (ω : V)) (hTerms : ∀ i ∈ N, a ‘ i = μ ‘ (f ‘ i))
    (hCover : C ⊆ ⋃ˢ (f “ N)) :
    extendedNonnegativeRealLE (μ ‘ C) (p ‘ N) := by
  have hNω : N ⊆ (ω : V) := IsOrdinal.ω.transitive _ hN
  have hImageFinite : IsFinite (f “ N) :=
    (IsFinite.of_mem_ω hN).image_of_mem_function hf hNω
  have hImageB : (f “ N) ⊆ B := by
    intro D hD
    obtain ⟨i, hi, hiD⟩ := mem_image_iff.mp hD
    exact (mem_of_mem_functions hf hiD).2
  have hRestr := restrict_mem_function_of_mapsTo hμ hImageB (fun D hD ↦
    range_subset_of_mem_function hμ _ (value_mem_range hμ (hImageB D hD)))
  obtain ⟨s, hs⟩ := exists_indexedExtendedSum hRestr
  exact extendedNonnegativeRealLE_trans
    (hAdd.finite_cover_le hB hμ hC hImageFinite hImageB hCover hs)
    (finite_image_indexed_sum_le_partialSum hf hμ hp hN hTerms hs)

end LO.FirstOrder.SetTheory
