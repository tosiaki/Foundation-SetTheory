module

public import Foundation.FirstOrder.SetTheory.AsymmetricPairTransport
public import Foundation.FirstOrder.SetTheory.BinaryTwoColorPartition
public import Foundation.FirstOrder.SetTheory.PowerBelowCofinality

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem IsTwoColorPairPartition.of_subset {X R : V} (hR : R ⊆ subsetsOfCardinality X 2) :
    IsTwoColorPairPartition X R (subsetsOfCardinality X 2 \ R) := by
  constructor
  · apply subset_antisymm
    · intro p hp
      exact (mem_union_iff.mp hp).elim (hR p) (fun h ↦ (mem_sdiff_iff.mp h).1)
    · intro p hp
      by_cases hr : p ∈ R
      · exact mem_union_iff.mpr (Or.inl hr)
      · exact mem_union_iff.mpr (Or.inr (mem_sdiff_iff.mpr ⟨hp,hr⟩))
  · apply subset_empty_iff_eq_empty.mp
    intro p hp
    have hh := mem_inter_iff.mp hp
    exact False.elim ((mem_sdiff_iff.mp hh.2).2 hh.1)

omit [V ⊧ₘ* 𝗭𝗙] in
theorem HasAsymmetricPairPartitionRelation.mono_targets {X μ ν μ' ν' : V}
    (h : HasAsymmetricPairPartitionRelation X μ ν) (hμ : μ' ≤# μ) (hν : ν' ≤# ν) :
    HasAsymmetricPairPartitionRelation X μ' ν' := by
  have shrink {H C τ σ : V} (hH : H ⊆ X) (hSize : H ≋ τ)
      (hHom : subsetsOfCardinality H 2 ⊆ C) (hστ : σ ≤# τ) :
      ∃ K, K ⊆ X ∧ K ≋ σ ∧ subsetsOfCardinality K 2 ⊆ C := by
    obtain ⟨K,hK⟩ := isNonempty_subsetsOfCardinality_iff.mpr (hστ.trans hSize.ge)
    have hk := mem_subsetsOfCardinality.mp hK
    refine ⟨K,subset_trans hk.1 hH,hk.2,fun p hp ↦ ?_⟩
    have hh := mem_subsetsOfCardinality.mp hp
    exact hHom p (mem_subsetsOfCardinality.mpr ⟨subset_trans hh.1 hk.1,hh.2⟩)
  intro R B hPart
  rcases h R B hPart with ⟨H,hH,hS,hHom⟩ | ⟨H,hH,hS,hHom⟩
  · exact Or.inl (shrink hH hS hHom hμ)
  · exact Or.inr (shrink hH hS hHom hν)

/-- Color pairs according to equality of their images. A full-sized
homogeneous set either lies in one fiber or meets each fiber at most once. -/
theorem HasAsymmetricPairPartitionRelation.large_constant_or_injective {X Y κ f : V}
    (h : HasAsymmetricPairPartitionRelation X κ κ) (hf : f ∈ Y ^ X) :
    ∃ H, H ⊆ X ∧ H ≋ κ ∧
      ((∀ x ∈ H, ∀ y ∈ H, f ‘ x = f ‘ y) ∨ Injective (f ↾ H)) := by
  let R := {p ∈ subsetsOfCardinality X 2 ; ∀ x ∈ p, ∀ y ∈ p, f ‘ x = f ‘ y}
  have hp {x y : V} (hx : x ∈ X) (hy : y ∈ X) (hne : x ≠ y) :
      insert x ({y} : V) ∈ R ↔ f ‘ x = f ‘ y := by
    constructor
    · intro hh
      exact (mem_sep_iff.mp hh).2 x (by simp) y (by simp)
    · intro he
      refine mem_sep_iff.mpr ⟨pair_mem_subsetsOfCardinality_two hx hy hne,?_⟩
      intro a ha b hb
      simp only [mem_insert,mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · rfl
      · exact he
      · exact he.symm
      · rfl
  rcases h R _ (IsTwoColorPairPartition.of_subset (show R ⊆ subsetsOfCardinality X 2 from sep_subset))
    with ⟨H,hH,hSize,hHom⟩ | ⟨H,hH,hSize,hHom⟩
  · refine ⟨H,hH,hSize,Or.inl (fun x hx y hy ↦ ?_)⟩
    by_cases he : x = y
    · rw [he]
    · exact (hp (hH _ hx) (hH _ hy) he).mp
        (hHom _ (pair_mem_subsetsOfCardinality_two hx hy he))
  · refine ⟨H,hH,hSize,Or.inr ?_⟩
    intro x y z hxz hyz
    have hx := (kpair_mem_restrict_iff.mp hxz).2
    have hy := (kpair_mem_restrict_iff.mp hyz).2
    by_contra hne
    have hn := (mem_sdiff_iff.mp (hHom _ (pair_mem_subsetsOfCardinality_two hx hy hne))).2
    apply hn
    apply (hp (hH _ hx) (hH _ hy) hne).mpr
    exact (value_eq_of_kpair_mem hf (kpair_mem_restrict_iff.mp hxz).1).trans
      (value_eq_of_kpair_mem hf (kpair_mem_restrict_iff.mp hyz).1).symm

/-- Sierpinski's coloring obstructs a symmetric successor-sized homogeneous set. -/
theorem not_binary_symmetric_pair_partition (hAC : HasChoice V) {μ : V}
    (hμ : IsCardinal μ) (hω : (ω : V) ⊆ μ) :
    ¬ HasAsymmetricPairPartitionRelation ((2 : V) ^ μ) (hartogs μ) (hartogs μ) := by
  intro h
  obtain ⟨W,hW⟩ := hAC.hasWellOrdering ((2 : V) ^ μ)
  let R := binaryAgreementPairs μ W
  rcases h R _ (IsTwoColorPairPartition.of_subset
    (show R ⊆ subsetsOfCardinality ((2 : V) ^ μ) 2 from sep_subset))
    with ⟨H,hH,hSize,hHom⟩ | ⟨H,hH,hSize,hHom⟩
  · obtain ⟨p,hp,hn⟩ := (binaryAgreementPairs_splits hAC hμ hω hW hH hSize).2
    exact hn (hHom p hp)
  · obtain ⟨p,hp,hr⟩ := (binaryAgreementPairs_splits hAC hμ hω hW hH hSize).1
    exact (mem_sdiff_iff.mp (hHom p hp)).2 hr

end LO.FirstOrder.SetTheory
