module

public import Foundation.FirstOrder.SetTheory.AsymmetricPairPartition
public import Foundation.FirstOrder.SetTheory.FiniteSubsetTransport

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- An asymmetric partition relation transfers along an injection of the
ambient set. In particular it depends only on the ambient cardinality. -/
theorem HasAsymmetricPairPartitionRelation.of_cardLE {X Y μ ν : V}
    (h : HasAsymmetricPairPartitionRelation X μ ν) (hXY : X ≤# Y) :
    HasAsymmetricPairPartitionRelation Y μ ν := by
  obtain ⟨f,hf,hInj⟩ := hXY
  intro R B hPart
  let R' := {s ∈ subsetsOfCardinality X 2 ; (f “ s) ∈ R}
  let B' := {s ∈ subsetsOfCardinality X 2 ; (f “ s) ∈ B}
  have hImage {s : V} (hs : s ∈ subsetsOfCardinality X 2) :
      (f “ s) ∈ subsetsOfCardinality Y 2 := by
    have hh := mem_subsetsOfCardinality.mp hs
    exact mem_subsetsOfCardinality.mpr
      ⟨subset_trans (image_mono hh.1) (image_subset_of_mem_function hf),
        (image_cardEQ_of_injective hf hInj hh.1).trans hh.2⟩
  have hPull : IsTwoColorPairPartition X R' B' := by
    constructor
    · apply subset_antisymm
      · intro s hs
        rcases mem_union_iff.mp hs with hs | hs
        · exact (mem_sep_iff.mp hs).1
        · exact (mem_sep_iff.mp hs).1
      · intro s hs
        have him := hImage hs
        rw [← hPart.1] at him
        rcases mem_union_iff.mp him with hr | hb
        · exact mem_union_iff.mpr (Or.inl (mem_sep_iff.mpr ⟨hs,hr⟩))
        · exact mem_union_iff.mpr (Or.inr (mem_sep_iff.mpr ⟨hs,hb⟩))
    · apply subset_antisymm _ (empty_subset _)
      intro s hs
      have hh := mem_inter_iff.mp hs
      have him := mem_inter_iff.mpr ⟨(mem_sep_iff.mp hh.1).2,(mem_sep_iff.mp hh.2).2⟩
      exact False.elim (not_mem_empty (hPart.2 ▸ him))
  have hTransfer {C C' H : V} (hC : ∀ s ∈ C', (f “ s) ∈ C)
      (hHom : subsetsOfCardinality H 2 ⊆ C') :
      subsetsOfCardinality (f “ H) 2 ⊆ C := by
    intro q hq
    have hq' := mem_subsetsOfCardinality.mp hq
    obtain ⟨a,ha,he,haq⟩ := exists_subset_preimage_of_injective hf hInj hq'.1
    exact he ▸ hC a (hHom _ (mem_subsetsOfCardinality.mpr ⟨ha,haq.trans hq'.2⟩))
  rcases h R' B' hPull with ⟨H,hH,hSize,hHom⟩ | ⟨H,hH,hSize,hHom⟩
  · exact Or.inl ⟨(f “ H),subset_trans (image_mono hH) (image_subset_of_mem_function hf),
      (image_cardEQ_of_injective hf hInj hH).trans hSize,
      hTransfer (fun s hs ↦ (mem_sep_iff.mp hs).2) hHom⟩
  · exact Or.inr ⟨(f “ H),subset_trans (image_mono hH) (image_subset_of_mem_function hf),
      (image_cardEQ_of_injective hf hInj hH).trans hSize,
      hTransfer (fun s hs ↦ (mem_sep_iff.mp hs).2) hHom⟩

theorem HasAsymmetricPairPartitionRelation.cardEQ_iff {X Y μ ν : V} (hXY : X ≋ Y) :
    HasAsymmetricPairPartitionRelation X μ ν ↔ HasAsymmetricPairPartitionRelation Y μ ν :=
  ⟨fun h ↦ h.of_cardLE hXY.le,fun h ↦ h.of_cardLE hXY.ge⟩

end LO.FirstOrder.SetTheory
