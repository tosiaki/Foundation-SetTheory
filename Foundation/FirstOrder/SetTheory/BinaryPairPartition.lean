module

public import Foundation.FirstOrder.SetTheory.BinaryFirstDifference
public import Foundation.FirstOrder.SetTheory.PartitionCoding

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

noncomputable def binaryDifferenceBlock (κ i : V) : V :=
  sep (subsetsOfCardinality ((2 : V) ^ κ) 2) (fun p ↦ IsFirstBinaryDifference κ p i) (by definability)

@[simp] theorem mem_binaryDifferenceBlock {κ i p : V} : p ∈ binaryDifferenceBlock κ i ↔
    p ∈ subsetsOfCardinality ((2 : V) ^ κ) 2 ∧ IsFirstBinaryDifference κ p i := mem_sep_iff

instance binaryDifferenceBlock.definable : ℒₛₑₜ-function₂[V] binaryDifferenceBlock := by
  have hd : ℒₛₑₜ-relation₃[V] (fun B κ i ↦ ∀ p, p ∈ B ↔
      p ∈ subsetsOfCardinality ((2 : V) ^ κ) 2 ∧ IsFirstBinaryDifference κ p i) := by definability
  apply hd.of_iff
  intro v
  change v 0 = binaryDifferenceBlock (v 1) (v 2) ↔ _
  simp only [mem_ext_iff,mem_binaryDifferenceBlock]

noncomputable def binaryDifferencePartition (κ : V) : V :=
  sep (℘ (subsetsOfCardinality ((2 : V) ^ κ) 2))
    (fun B ↦ ∃ i ∈ κ, B = binaryDifferenceBlock κ i) (by definability)

@[simp] theorem mem_binaryDifferencePartition {κ B : V} :
    B ∈ binaryDifferencePartition κ ↔ ∃ i ∈ κ, B = binaryDifferenceBlock κ i := by
  constructor
  · intro h
    exact (mem_sep_iff.mp h).2
  · rintro ⟨i,hi,rfl⟩
    exact mem_sep_iff.mpr ⟨mem_power_iff.mpr (fun p hp ↦ (mem_binaryDifferenceBlock.mp hp).1),i,hi,rfl⟩

instance binaryDifferencePartition.definable : ℒₛₑₜ-function₁[V] binaryDifferencePartition := by
  have hd : ℒₛₑₜ-relation[V] (fun P κ ↦ ∀ B, B ∈ P ↔ ∃ i ∈ κ, B = binaryDifferenceBlock κ i) := by definability
  apply hd.of_iff
  intro v
  change v 0 = binaryDifferencePartition (v 1) ↔ _
  simp only [mem_ext_iff,mem_binaryDifferencePartition]

theorem binaryDifferencePartition_isPartition {κ : V} (hκ : IsOrdinal κ) :
    IsPartitionOn (binaryDifferencePartition κ) (subsetsOfCardinality ((2 : V) ^ κ) 2) := by
  refine ⟨?_,?_,?_⟩
  · intro B hB
    obtain ⟨i,hi,rfl⟩ := mem_binaryDifferencePartition.mp hB
    obtain ⟨p,hp,hDiff⟩ := firstBinaryDifference_coordinate_realized hκ hi
    exact ⟨fun p hp ↦ (mem_binaryDifferenceBlock.mp hp).1,p,mem_binaryDifferenceBlock.mpr ⟨hp,hDiff⟩⟩
  · apply mem_ext
    intro p
    constructor
    · intro hp
      obtain ⟨B,hB,hpB⟩ := mem_sUnion_iff.mp hp
      obtain ⟨i,hi,rfl⟩ := mem_binaryDifferencePartition.mp hB
      exact (mem_binaryDifferenceBlock.mp hpB).1
    · intro hp
      obtain ⟨i,hi⟩ := exists_firstBinaryDifference hκ hp
      exact mem_sUnion_iff.mpr ⟨binaryDifferenceBlock κ i,
        mem_binaryDifferencePartition.mpr ⟨i,hi.1,rfl⟩,mem_binaryDifferenceBlock.mpr ⟨hp,hi⟩⟩
  · intro B hB D hD hBD
    obtain ⟨i,hi,rfl⟩ := mem_binaryDifferencePartition.mp hB
    obtain ⟨j,hj,rfl⟩ := mem_binaryDifferencePartition.mp hD
    apply subset_empty_iff_eq_empty.mp
    intro p hp
    obtain ⟨hpi,hpj⟩ := mem_inter_iff.mp hp
    have he := (mem_binaryDifferenceBlock.mp hpi).2.unique hκ (mem_binaryDifferenceBlock.mp hpj).2
    exact (hBD (congrArg (binaryDifferenceBlock κ) he)).elim

theorem binaryDifferencePartition_cardEQ {κ : V} (hκ : IsOrdinal κ) :
    binaryDifferencePartition κ ≋ κ := by
  obtain ⟨f,hf,hff⟩ := graph_exists_mem_function_of_definableFunction κ (binaryDifferencePartition κ)
    (binaryDifferenceBlock κ) (by definability)
    (fun i hi ↦ mem_binaryDifferencePartition.mpr ⟨i,hi,rfl⟩)
  have hInj : Injective f := by
    intro i j B hiB hjB
    have hi := (mem_of_mem_functions hf hiB).1
    have hj := (mem_of_mem_functions hf hjB).1
    have he := ((hff i hi B).mp hiB).symm.trans ((hff j hj B).mp hjB)
    obtain ⟨p,hp,hDiff⟩ := firstBinaryDifference_coordinate_realized hκ hi
    have hpj := he ▸ mem_binaryDifferenceBlock.mpr ⟨hp,hDiff⟩
    exact hDiff.unique hκ (mem_binaryDifferenceBlock.mp hpj).2
  have hRange : range f = binaryDifferencePartition κ := by
    apply subset_antisymm (range_subset_of_mem_function hf)
    intro B hB
    obtain ⟨i,hi,hEq⟩ := mem_binaryDifferencePartition.mp hB
    exact mem_range_iff.mpr ⟨i,(hff i hi B).mpr hEq⟩
  exact (CardEQ.of_bijective ⟨hf,hInj,hRange⟩).symm

/-- Three binary values cannot be pairwise different at a single coordinate. -/
theorem binaryDifferenceBlock_no_triangle {κ i f g h : V}
    (hf : f ∈ (2 : V) ^ κ) (hg : g ∈ (2 : V) ^ κ) (hh : h ∈ (2 : V) ^ κ)
    (hfg : insert f ({g} : V) ∈ binaryDifferenceBlock κ i)
    (hfh : insert f ({h} : V) ∈ binaryDifferenceBlock κ i)
    (hgh : insert g ({h} : V) ∈ binaryDifferenceBlock κ i) : False := by
  have hDiff := (mem_binaryDifferenceBlock.mp hfg).2
  have hnfg := hDiff.pair_unequal
  have hnfh := (mem_binaryDifferenceBlock.mp hfh).2.pair_unequal
  have hngh := (mem_binaryDifferenceBlock.mp hgh).2.pair_unequal
  have hfv := range_subset_of_mem_function hf _ (value_mem_range hf hDiff.1)
  have hgv := range_subset_of_mem_function hg _ (value_mem_range hg hDiff.1)
  have hhv := range_subset_of_mem_function hh _ (value_mem_range hh hDiff.1)
  rcases (mem_two_iff _).mp hfv with he | he <;>
    rcases (mem_two_iff _).mp hgv with he' | he' <;>
    rcases (mem_two_iff _).mp hhv with he'' | he'' <;> simp_all

theorem binaryDifferencePartition_splits_triple {κ H f g h : V} (hκ : IsOrdinal κ)
    (hH : H ⊆ (2 : V) ^ κ) (hf : f ∈ H) (hg : g ∈ H) (hh : h ∈ H)
    (hfg : f ≠ g) (hfh : f ≠ h) (hgh : g ≠ h) :
    ∃ p ∈ subsetsOfCardinality H 2, ∃ q ∈ subsetsOfCardinality H 2,
      ∃ B ∈ binaryDifferencePartition κ, ∃ D ∈ binaryDifferencePartition κ,
        B ≠ D ∧ p ∈ B ∧ q ∈ D := by
  have hP := binaryDifferencePartition_isPartition hκ
  obtain ⟨B,hB,hpB⟩ := hP.block_of_point (pair_mem_subsetsOfCardinality_two (hH _ hf) (hH _ hg) hfg)
  obtain ⟨D,hD,hqD⟩ := hP.block_of_point (pair_mem_subsetsOfCardinality_two (hH _ hf) (hH _ hh) hfh)
  by_cases hBD : B = D
  · obtain ⟨E,hE,hrE⟩ := hP.block_of_point (pair_mem_subsetsOfCardinality_two (hH _ hg) (hH _ hh) hgh)
    have hBE : B ≠ E := by
      intro he
      obtain ⟨i,hi,hBi⟩ := mem_binaryDifferencePartition.mp hB
      exact binaryDifferenceBlock_no_triangle (hH _ hf) (hH _ hg) (hH _ hh)
        (hBi ▸ hpB) (hBi ▸ hBD.symm ▸ hqD) (hBi ▸ he.symm ▸ hrE)
    exact ⟨_,pair_mem_subsetsOfCardinality_two hf hg hfg,_,pair_mem_subsetsOfCardinality_two hg hh hgh,
      B,hB,E,hE,hBE,hpB,hrE⟩
  · exact ⟨_,pair_mem_subsetsOfCardinality_two hf hg hfg,_,pair_mem_subsetsOfCardinality_two hf hh hfh,
      B,hB,D,hD,hBD,hpB,hqD⟩

theorem binaryDifferencePartition_splits_of_three_cardLE {κ H : V} (hκ : IsOrdinal κ)
    (hH : H ⊆ (2 : V) ^ κ) (hThree : (3 : V) ≤# H) :
    ∃ p ∈ subsetsOfCardinality H 2, ∃ q ∈ subsetsOfCardinality H 2,
      ∃ B ∈ binaryDifferencePartition κ, ∃ D ∈ binaryDifferencePartition κ,
        B ≠ D ∧ p ∈ B ∧ q ∈ D := by
  obtain ⟨e,he,hInj⟩ := hThree
  have h0 : (0 : V) ∈ (3 : V) := mem_succ_iff.mpr (Or.inr (show (0 : V) ∈ (2 : V) by simp))
  have h1 : (1 : V) ∈ (3 : V) := mem_succ_iff.mpr (Or.inr (show (1 : V) ∈ (2 : V) by simp))
  have h2 : (2 : V) ∈ (3 : V) := mem_succ_self _
  have hPair (i : V) (hi : i ∈ (3 : V)) : ⟨i,e ‘ i⟩ₖ ∈ e := by
    obtain ⟨y,_,hiy⟩ := exists_of_mem_function he i hi
    exact (value_eq_of_kpair_mem he hiy).symm ▸ hiy
  have hNe (i j : V) (hi : i ∈ (3 : V)) (hj : j ∈ (3 : V)) (hne : i ≠ j) : e ‘ i ≠ e ‘ j := by
    intro h
    exact hne (hInj i j (e ‘ j) (h ▸ hPair i hi) (hPair j hj))
  exact binaryDifferencePartition_splits_triple hκ hH
    (range_subset_of_mem_function he _ (value_mem_range he h0))
    (range_subset_of_mem_function he _ (value_mem_range he h1))
    (range_subset_of_mem_function he _ (value_mem_range he h2))
    (hNe 0 1 h0 h1 zero_ne_one) (hNe 0 2 h0 h2 (ne_of_mem (by simp)))
    (hNe 1 2 h1 h2 (ne_of_mem (by simp)))

/-- In ZF, a κ-sized partition of [2^κ]^2 has no homogeneous subset of size
three or greater. This includes zero and finite cardinals. -/
theorem exists_binary_pair_partition {κ : V} (hκ : IsCardinal κ) :
    ∃ P, IsPartitionOn P (subsetsOfCardinality ((2 : V) ^ κ) 2) ∧ P ≋ κ ∧
      ∀ H ⊆ (2 : V) ^ κ, (3 : V) ≤# H →
        ∃ p ∈ subsetsOfCardinality H 2, ∃ q ∈ subsetsOfCardinality H 2,
          ∃ B ∈ P, ∃ D ∈ P, B ≠ D ∧ p ∈ B ∧ q ∈ D :=
  ⟨binaryDifferencePartition κ,binaryDifferencePartition_isPartition hκ.1,
    binaryDifferencePartition_cardEQ hκ.1,
    fun _H hH hThree ↦ binaryDifferencePartition_splits_of_three_cardLE hκ.1 hH hThree⟩

end LO.FirstOrder.SetTheory
