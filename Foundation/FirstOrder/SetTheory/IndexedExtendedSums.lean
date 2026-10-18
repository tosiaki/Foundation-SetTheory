module

public import Foundation.FirstOrder.SetTheory.ExtendedSeriesComparison
public import Foundation.FirstOrder.SetTheory.Cardinal

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A finite subsum is witnessed by an enumeration without repeated
indices. Terms beyond that enumeration do not affect the subsum. -/
def IsFiniteIndexedExtendedSubsum (a I s : V) : Prop :=
  ∃ J, J ⊆ I ∧ ∃ n ∈ (ω : V), ∃ e, Bijective e n J ∧
    ∃ t p, IsExtendedNonnegativePartialSumSequence t p ∧
      (∀ m ∈ n, t ‘ m = a ‘ (e ‘ m)) ∧ s = p ‘ n

instance IsFiniteIndexedExtendedSubsum.definable :
    ℒₛₑₜ-relation₃[V] IsFiniteIndexedExtendedSubsum := by
  unfold IsFiniteIndexedExtendedSubsum
  definability

noncomputable def finiteExtendedSubsums (a I : V) : V :=
  {s ∈ (extendedNonnegativeReals : V); IsFiniteIndexedExtendedSubsum a I s}

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem mem_finiteExtendedSubsums {a I s : V} :
    s ∈ finiteExtendedSubsums a I ↔ s ∈ (extendedNonnegativeReals : V) ∧
      IsFiniteIndexedExtendedSubsum a I s := mem_sep_iff

instance finiteExtendedSubsums.definable : ℒₛₑₜ-function₂[V] finiteExtendedSubsums := by
  have h : ℒₛₑₜ-relation₃[V] (fun S a I ↦ ∀ s, s ∈ S ↔
      s ∈ (extendedNonnegativeReals : V) ∧ IsFiniteIndexedExtendedSubsum a I s) := by
    definability
  apply h.of_iff
  intro v
  change v 0 = finiteExtendedSubsums (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_finiteExtendedSubsums]

/-- Indexed nonnegative sums are the extended supremum of all finite subsums. -/
def HasIndexedExtendedSum (a I s : V) : Prop :=
  a ∈ (extendedNonnegativeReals : V) ^ I ∧
    IsExtendedNonnegativeSupremum (finiteExtendedSubsums a I) s

instance HasIndexedExtendedSum.definable : ℒₛₑₜ-relation₃[V] HasIndexedExtendedSum := by
  unfold HasIndexedExtendedSum
  definability

theorem exists_indexedExtendedSum {a I : V}
    (ha : a ∈ (extendedNonnegativeReals : V) ^ I) :
    ∃ s, HasIndexedExtendedSum a I s :=
  ⟨extendedNonnegativeSupremum (finiteExtendedSubsums a I), ha,
    extendedNonnegativeSupremum_spec (fun _ hs ↦ (mem_finiteExtendedSubsums.mp hs).1)⟩

theorem HasIndexedExtendedSum.unique {a I s t : V}
    (hs : HasIndexedExtendedSum a I s) (ht : HasIndexedExtendedSum a I t) : s = t :=
  hs.2.unique ht.2

theorem IsExtendedNonnegativePartialSumSequence.partialSum_mem_finiteExtendedSubsums
    {a p n : V} (hp : IsExtendedNonnegativePartialSumSequence a p) (hn : n ∈ (ω : V)) :
    p ‘ n ∈ finiteExtendedSubsums a ω := by
  have hid : Bijective (identity n) n n := by
    refine ⟨identity_mem_function n, identity_injective n, ?_⟩
    apply mem_ext_iff.mpr
    intro x
    simp only [mem_range_iff, kpair_mem_identity_iff]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  refine mem_finiteExtendedSubsums.mpr ⟨range_subset_of_mem_function hp.2.1 _
    (value_mem_range hp.2.1 hn), n, IsOrdinal.ω.transitive _ hn,
    n, hn, identity n, hid, a, p, hp, ?_, rfl⟩
  intro m hm
  rw [value_eq_of_kpair_mem (identity_mem_function n)
    (kpair_mem_identity_iff.mpr ⟨hm, rfl⟩)]

theorem HasExtendedNonnegativeSum.le_indexedExtendedSum {a s t : V}
    (hs : HasExtendedNonnegativeSum a s) (ht : HasIndexedExtendedSum a ω t) :
    extendedNonnegativeRealLE s t := by
  obtain ⟨p, hp, hSup⟩ := hs
  apply hSup.2
  refine ⟨ht.2.1.1, ?_⟩
  intro x hx
  obtain ⟨n, hnx⟩ := mem_range_iff.mp hx
  have hn := (mem_of_mem_functions hp.2.1 hnx).1
  exact ht.2.1.2 x ((value_eq_of_kpair_mem hp.2.1 hnx) ▸
    hp.partialSum_mem_finiteExtendedSubsums hn)

end LO.FirstOrder.SetTheory
