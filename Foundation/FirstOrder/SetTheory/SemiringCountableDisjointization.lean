module

public import Foundation.FirstOrder.SetTheory.SemiringFiniteDifferences
public import Foundation.FirstOrder.SetTheory.CountableUnion
public import Foundation.FirstOrder.SetTheory.PowerSetQuotient

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Countable choice selects finite semiring partitions of the parts not
covered by earlier terms. Their combined family is countable and disjoint;
the partitions themselves remain available for further refinements. -/
theorem IsSemiringOfSubsetsOn.exists_countable_disjoint_partition_sequence
    {B X f : V} (hB : IsSemiringOfSubsetsOn B X)
    (hCC : HasCountableChoice V) (hf : f ∈ B ^ (ω : V)) :
    ∃ R ∈ (℘ B) ^ (ω : V),
      (∀ n ∈ (ω : V),
        IsFinitePartitionIn B ((f ‘ n) \ ⋃ˢ (f “ n)) (R ‘ n)) ∧
      (⋃ˢ range R) ⊆ B ∧ (⋃ˢ range R) ≤# (ω : V) ∧
      ⋃ˢ (⋃ˢ range R) = ⋃ˢ range f ∧
      ∀ A ∈ ⋃ˢ range R, ∀ C ∈ ⋃ˢ range R, A ≠ C → A ∩ C = ∅ := by
  have hfB (n : V) (hn : n ∈ (ω : V)) : f ‘ n ∈ B :=
    range_subset_of_mem_function hf _ (value_mem_range hf hn)
  obtain ⟨R, hR, hRows⟩ := hCC.select_definable_relation
    (Y := ℘ B) (CardLE.refl (ω : V))
    (fun n J ↦ IsFinitePartitionIn B ((f ‘ n) \ ⋃ˢ (f “ n)) J)
    (by definability) (by
      intro n hn
      obtain ⟨J, hJ⟩ := hB.exists_finite_difference_sUnion_partition
        (hfB n hn)
        ((IsFinite.of_mem_ω hn).image_of_mem_function hf (IsOrdinal.ω.transitive _ hn))
        (image_subset_of_mem_function hf)
      exact ⟨J, mem_power_iff.mpr hJ.1, hJ⟩)
  have hTag (A : V) (hA : A ∈ ⋃ˢ range R) :
      ∃ n ∈ (ω : V), A ∈ R ‘ n := by
    obtain ⟨J, hJ, hAJ⟩ := mem_sUnion_iff.mp hA
    obtain ⟨n, hnJ⟩ := mem_range_iff.mp hJ
    exact ⟨n, (mem_of_mem_functions hR hnJ).1,
      (value_eq_of_kpair_mem hR hnJ).symm ▸ hAJ⟩
  have hChild (n : V) (hn : n ∈ (ω : V)) (A : V) (hA : A ∈ R ‘ n) :
      A ⊆ (f ‘ n) \ ⋃ˢ (f “ n) := by
    intro x hx
    exact (hRows n hn).2.2.1 ▸ mem_sUnion_iff.mpr ⟨A, hA, hx⟩
  have hPrior {i j x : V} (hi : i ∈ (ω : V)) (hij : i ∈ j)
      (hx : x ∈ f ‘ i) : x ∈ ⋃ˢ (f “ j) := by
    obtain ⟨A, _, hiA⟩ := exists_of_mem_function hf i hi
    exact mem_sUnion_iff.mpr ⟨A, mem_image_iff.mpr ⟨i, hij, hiA⟩,
      value_eq_of_kpair_mem hf hiA ▸ hx⟩
  have hCross {i j A C : V} (hi : i ∈ (ω : V)) (hj : j ∈ (ω : V))
      (hij : i ∈ j) (hA : A ∈ R ‘ i) (hC : C ∈ R ‘ j) : A ∩ C = ∅ := by
    apply mem_ext_iff.mpr
    intro x
    constructor
    · intro hx
      obtain ⟨hxA, hxC⟩ := mem_inter_iff.mp hx
      have hxi := mem_sdiff_iff.mp (hChild i hi A hA x hxA)
      have hxj := mem_sdiff_iff.mp (hChild j hj C hC x hxC)
      exact (hxj.2 (hPrior hi hij hxi.1)).elim
    · intro hx; exact (not_mem_empty hx).elim
  refine ⟨R, hR, hRows, ?_, ?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨n, hn, hAn⟩ := hTag A hA
    exact (hRows n hn).1 A hAn
  · apply hCC.sUnion_range_countable hR
    intro n hn
    obtain ⟨m, hm, hEq⟩ := (hRows n hn).2.1
    exact hEq.le.trans (cardLE_of_subset (IsOrdinal.ω.transitive _ hm))
  · apply subset_antisymm
    · intro x hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
      obtain ⟨n, hn, hAn⟩ := hTag A hA
      exact mem_sUnion_iff.mpr ⟨f ‘ n, value_mem_range hf hn,
        (mem_sdiff_iff.mp (hChild n hn A hAn x hxA)).1⟩
    · intro x hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
      obtain ⟨n, hnA⟩ := mem_range_iff.mp hA
      have hn := (mem_of_mem_functions hf hnA).1
      obtain ⟨i, _, ⟨hi, hxi⟩, hLeast⟩ := exists_least_ordinal_of_exists
        (fun i ↦ i ∈ (ω : V) ∧ x ∈ f ‘ i) (by definability)
        ⟨n, IsOrdinal.nat hn, hn, (value_eq_of_kpair_mem hf hnA).symm ▸ hxA⟩
      have hxRem : x ∈ (f ‘ i) \ ⋃ˢ (f “ i) := by
        apply mem_sdiff_iff.mpr
        refine ⟨hxi, ?_⟩
        intro hxPrev
        obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hxPrev
        obtain ⟨j, hji, hjC⟩ := mem_image_iff.mp hC
        have hj := (mem_of_mem_functions hf hjC).1
        have hjx : x ∈ f ‘ j := (value_eq_of_kpair_mem hf hjC).symm ▸ hxC
        exact mem_irrefl j (hLeast j (IsOrdinal.nat hj) ⟨hj, hjx⟩ j hji)
      obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp ((hRows i hi).2.2.1.symm ▸ hxRem)
      exact mem_sUnion_iff.mpr ⟨C,
        mem_sUnion_iff.mpr ⟨R ‘ i, value_mem_range hR hi, hC⟩, hxC⟩
  · intro A hA C hC hne
    obtain ⟨i, hi, hAi⟩ := hTag A hA
    obtain ⟨j, hj, hCj⟩ := hTag C hC
    rcases IsOrdinal.ω.trichotomy i hi j hj with hij | heq | hji
    · exact hCross hi hj hij hAi hCj
    · subst j
      exact (hRows i hi).2.2.2 A hAi C hCj hne
    · rw [inter_comm]
      exact hCross hj hi hji hCj hAi

/-- A sequence of semiring members has a countable disjoint semiring
refinement with exactly the same union. -/
theorem IsSemiringOfSubsetsOn.exists_countable_disjoint_refinement_sequence
    {B X f : V} (hB : IsSemiringOfSubsetsOn B X)
    (hCC : HasCountableChoice V) (hf : f ∈ B ^ (ω : V)) :
    ∃ D, D ⊆ B ∧ D ≤# (ω : V) ∧ ⋃ˢ D = ⋃ˢ range f ∧
      ∀ A ∈ D, ∀ C ∈ D, A ≠ C → A ∩ C = ∅ := by
  obtain ⟨R, _, _, hDB, hCount, hUnion, hDisjoint⟩ :=
    hB.exists_countable_disjoint_partition_sequence hCC hf
  exact ⟨⋃ˢ range R, hDB, hCount, hUnion, hDisjoint⟩

/-- Every countable semiring family can be replaced by a countable disjoint
semiring family without changing its union. The only internal choice used
is the explicitly supplied countable-choice principle. -/
theorem IsSemiringOfSubsetsOn.exists_countable_disjoint_refinement
    {B X H : V} (hB : IsSemiringOfSubsetsOn B X)
    (hCC : HasCountableChoice V) (hHB : H ⊆ B) (hCount : H ≤# (ω : V)) :
    ∃ D, D ⊆ B ∧ D ≤# (ω : V) ∧ ⋃ˢ D = ⋃ˢ H ∧
      ∀ A ∈ D, ∀ C ∈ D, A ≠ C → A ∩ C = ∅ := by
  classical
  by_cases hNonempty : IsNonempty H
  · obtain ⟨f, hf, hRange⟩ := exists_surjection_of_cardLE hNonempty hCount
    obtain ⟨D, hDB, hDCount, hUnion, hDisjoint⟩ :=
      hB.exists_countable_disjoint_refinement_sequence hCC
        (mem_function_of_mem_function_of_subset hf hHB)
    exact ⟨D, hDB, hDCount, hRange ▸ hUnion, hDisjoint⟩
  · have hEmpty : H = ∅ := by
      apply mem_ext_iff.mpr
      intro x
      constructor
      · intro hx; exact (hNonempty ⟨x, hx⟩).elim
      · intro hx; exact (not_mem_empty hx).elim
    refine ⟨∅, ?_, ?_, ?_, ?_⟩
    · intro A hA; exact (not_mem_empty hA).elim
    · exact cardLE_of_subset (fun x hx ↦ (not_mem_empty hx).elim)
    · rw [hEmpty]
    · intro A hA; exact (not_mem_empty hA).elim

end LO.FirstOrder.SetTheory
