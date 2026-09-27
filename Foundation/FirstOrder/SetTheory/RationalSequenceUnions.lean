module

public import Foundation.FirstOrder.SetTheory.BoundedRationalSequences

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A directed family of increasing rational sequences has a coherent union.
The domain is specified by coverage, allowing arbitrary cofinal indexing. -/
theorem increasingRationalSequence_sUnion {C α : V} (hα : IsOrdinal α)
    (hseq : ∀ f ∈ C, IsIncreasingRationalSequence f (domain f))
    (hdir : ∀ f ∈ C, ∀ g ∈ C, ∃ h ∈ C, f ⊆ h ∧ g ⊆ h)
    (hdom : ∀ i, i ∈ α ↔ ∃ f ∈ C, i ∈ domain f) :
    IsIncreasingRationalSequence (⋃ˢ C) α := by
  have hcoh : ∀ f ∈ C, ∀ g ∈ C, ∀ x y z,
      ⟨x,y⟩ₖ ∈ f → ⟨x,z⟩ₖ ∈ g → y = z := by
    intro f hf g hg x y z hxy hxz
    obtain ⟨h, hh, hfh, hgh⟩ := hdir f hf g hg
    exact (value_eq_of_kpair_mem (hseq h hh).2.1 (hfh _ hxy)).symm.trans
      (value_eq_of_kpair_mem (hseq h hh).2.1 (hgh _ hxz))
  letI : IsFunction (⋃ˢ C) := IsFunction.sUnion_of_coherent
    (fun f hf ↦ IsFunction.of_mem (hseq f hf).2.1) hcoh
  have hd : domain (⋃ˢ C) = α := by
    apply mem_ext_iff.mpr
    intro i
    constructor
    · intro hi
      obtain ⟨q, hq⟩ := mem_domain_iff.mp hi
      obtain ⟨f, hf, hif⟩ := mem_sUnion_iff.mp hq
      exact (hdom i).mpr ⟨f, hf, mem_domain_of_kpair_mem hif⟩
    · intro hi
      obtain ⟨f, hf, hif⟩ := (hdom i).mp hi
      obtain ⟨q, hq⟩ := mem_domain_iff.mp hif
      exact mem_domain_of_kpair_mem (mem_sUnion_iff.mpr ⟨f, hf, hq⟩)
  have hr : range (⋃ˢ C) ⊆ (rationals : V) := by
    intro q hq
    obtain ⟨i, hi⟩ := mem_range_iff.mp hq
    obtain ⟨f, hf, hif⟩ := mem_sUnion_iff.mp hi
    exact (mem_of_mem_functions (hseq f hf).2.1 hif).2
  have hu : ⋃ˢ C ∈ (rationals : V) ^ α := by
    have hh := mem_function_of_mem_function_of_subset (IsFunction.mem_function (⋃ˢ C)) hr
    rwa [hd] at hh
  refine ⟨hα, hu, ?_⟩
  intro i hi j hj hij
  obtain ⟨f, hf, hif⟩ := (hdom i).mp hi
  obtain ⟨g, hg, hjg⟩ := (hdom j).mp hj
  obtain ⟨h, hh, hfh, hgh⟩ := hdir f hf g hg
  obtain ⟨qi, _, hqi⟩ := exists_of_mem_function (hseq f hf).2.1 i hif
  obtain ⟨qj, _, hqj⟩ := exists_of_mem_function (hseq g hg).2.1 j hjg
  have hiH := hfh _ hqi
  have hjH := hgh _ hqj
  have hlt := (hseq h hh).2.2 i (mem_domain_of_kpair_mem hiH)
    j (mem_domain_of_kpair_mem hjH) hij
  rw [value_eq_of_kpair_mem (hseq h hh).2.1 hiH,
    value_eq_of_kpair_mem (hseq h hh).2.1 hjH] at hlt
  rw [value_eq_of_kpair_mem hu (mem_sUnion_iff.mpr ⟨f, hf, hqi⟩),
    value_eq_of_kpair_mem hu (mem_sUnion_iff.mpr ⟨g, hg, hqj⟩)]
  exact hlt

theorem rationalUpperBound_sUnion {C q : V} (hq : q ∈ (rationals : V))
    (hbound : ∀ f ∈ C, IsRationalUpperBound f q) :
    IsRationalUpperBound (⋃ˢ C) q := by
  refine ⟨hq, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := mem_range_iff.mp hx
  obtain ⟨f, hf, hif⟩ := mem_sUnion_iff.mp hi
  exact (hbound f hf).2 x (mem_range_of_kpair_mem hif)

/-- A common reserved bound, not merely individual headroom, persists at limits. -/
theorem rationalHeadroom_sUnion {C r q : V} (hrq : rationalLT r q)
    (hbound : ∀ f ∈ C, IsRationalUpperBound f r) :
    HasRationalHeadroom (⋃ˢ C) q :=
  ⟨rationalLT_mem_right hrq, r,
    rationalUpperBound_sUnion (rationalLT_mem_left hrq) hbound, hrq⟩

/-- Every stage of a coherent union is exactly the corresponding restriction. -/
theorem increasingRationalSequence_sUnion_restrict {C α f : V}
    (hu : IsIncreasingRationalSequence (⋃ˢ C) α)
    (hf : f ∈ C) (hseq : IsIncreasingRationalSequence f (domain f)) :
    (⋃ˢ C) ↾ (domain f) = f := by
  have hd : domain f ⊆ α := by
    intro i hi
    obtain ⟨q, hq⟩ := mem_domain_iff.mp hi
    exact (mem_of_mem_functions hu.2.1 (mem_sUnion_iff.mpr ⟨f, hf, hq⟩)).1
  apply Eq.symm
  apply function_eq_of_subset hseq.2.1 (restrict_mem_function_of_subset hu.2.1 hd)
  intro p hp
  obtain ⟨i, hi, q, _, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hseq.2.1 p hp)
  exact kpair_mem_restrict_iff.mpr ⟨mem_sUnion_iff.mpr ⟨f, hf, hp⟩, hi⟩

end LO.FirstOrder.SetTheory
