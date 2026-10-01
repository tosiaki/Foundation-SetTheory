module

public import Foundation.FirstOrder.SetTheory.RealPartialSums
public import Foundation.FirstOrder.SetTheory.Cardinal

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Sum over a finite subfamily, witnessed by a finite enumeration. Only the
first n terms of t are relevant; its remaining terms do not affect p(n). -/
def IsFiniteIndexedRealSubsum (a I s : V) : Prop :=
  ∃ J, J ⊆ I ∧ ∃ n ∈ (ω : V), ∃ e, Bijective e n J ∧
    ∃ t p, IsRealPartialSumSequence t p ∧
      (∀ m ∈ n, t ‘ m = a ‘ (e ‘ m)) ∧ s = p ‘ n

instance IsFiniteIndexedRealSubsum.definable :
    ℒₛₑₜ-relation₃[V] IsFiniteIndexedRealSubsum := by
  unfold IsFiniteIndexedRealSubsum
  definability

noncomputable def finiteRealSubsums (a I : V) : V :=
  {s ∈ (reals : V); IsFiniteIndexedRealSubsum a I s}

@[simp] theorem mem_finiteRealSubsums {a I s : V} :
    s ∈ finiteRealSubsums a I ↔ s ∈ (reals : V) ∧ IsFiniteIndexedRealSubsum a I s := mem_sep_iff

instance finiteRealSubsums.definable : ℒₛₑₜ-function₂[V] finiteRealSubsums := by
  have hd : ℒₛₑₜ-relation₃[V] (fun S a I ↦ ∀ s,
      s ∈ S ↔ s ∈ (reals : V) ∧ IsFiniteIndexedRealSubsum a I s) := by definability
  apply hd.of_iff
  intro v
  change v 0 = finiteRealSubsums (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_finiteRealSubsums]

/-- The requested supremum-of-finite-subsums convention. For signed terms this
is not the ordinary signed series sum; no finite value is assigned when unbounded. -/
def HasIndexedRealSum (a I s : V) : Prop :=
  a ∈ (reals : V) ^ I ∧ IsLeastUpperBound (finiteRealSubsums a I) s

instance HasIndexedRealSum.definable : ℒₛₑₜ-relation₃[V] HasIndexedRealSum := by
  unfold HasIndexedRealSum IsLeastUpperBound IsUpperBound
  definability

theorem zero_mem_finiteRealSubsums (a I : V) : (realZero : V) ∈ finiteRealSubsums a I := by
  obtain ⟨e, he⟩ := (CardEQ.refl (∅ : V)).exists_bijective
  obtain ⟨t, ht, _⟩ := graph_exists_mem_function_of_definableFunction (ω : V) reals
    (fun _ ↦ (realZero : V)) (by unfold realZero; definability) (fun _ _ ↦ realZero_mem_reals)
  obtain ⟨p, hp⟩ := exists_realPartialSumSequence ht
  exact mem_finiteRealSubsums.mpr ⟨realZero_mem_reals, ∅, empty_subset I, 0, zero_mem_ω,
    e, he, t, p, hp, (fun _ hh ↦ (not_mem_empty hh).elim), hp.2.2.1.symm⟩

theorem HasIndexedRealSum.unique {a I s t : V}
    (hs : HasIndexedRealSum a I s) (ht : HasIndexedRealSum a I t) : s = t :=
  realLE_antisymm (hs.2.2 t ht.2.1) (ht.2.2 s hs.2.1)

theorem HasIndexedRealSum.nonneg {a I s : V} (h : HasIndexedRealSum a I s) :
    realLE realZero s := h.2.1.2 _ (zero_mem_finiteRealSubsums a I)

theorem IsFiniteIndexedRealSubsum.eq_zero {a I s : V}
    (h : IsFiniteIndexedRealSubsum a I s) (hz : ∀ i ∈ I, a ‘ i = realZero) : s = realZero := by
  obtain ⟨J, hJI, n, hn, e, he, t, p, hp, ht, rfl⟩ := h
  have hv : ∀ m ∈ (ω : V), m ⊆ n → p ‘ m = realZero := by
    apply naturalNumber_induction (fun m ↦ m ⊆ n → p ‘ m = realZero) (by unfold realZero; definability)
    · intro _; exact hp.2.2.1
    · intro m hm ih hmn
      have hmN : m ∈ n := hmn m (mem_succ_self m)
      have hmSub : m ⊆ n := fun x hx ↦ hmn x (mem_succ_iff.mpr (Or.inr hx))
      have hem : e ‘ m ∈ J := range_subset_of_mem_function he.mem_function _ (value_mem_range he.mem_function hmN)
      rw [hp.2.2.2 m hm, ih hmSub, ht m hmN, hz _ (hJI _ hem), realAdd_zero_right realZero_mem_reals]
  exact hv n hn (subset_refl n)

theorem HasIndexedRealSum.eq_zero_of_terms_zero {a I s : V}
    (h : HasIndexedRealSum a I s) (hz : ∀ i ∈ I, a ‘ i = realZero) : s = realZero := by
  apply realLE_antisymm _ h.nonneg
  apply h.2.2
  refine ⟨realZero_mem_reals, ?_⟩
  intro t ht
  rw [(mem_finiteRealSubsums.mp ht).2.eq_zero hz]
  exact realLE_refl realZero_mem_reals

theorem hasIndexedRealSum_zero {a I : V} (ha : a ∈ (reals : V) ^ I)
    (hz : ∀ i ∈ I, a ‘ i = realZero) : HasIndexedRealSum a I realZero := by
  refine ⟨ha, ⟨realZero_mem_reals, ?_⟩, ?_⟩
  · intro s hs
    rw [(mem_finiteRealSubsums.mp hs).2.eq_zero hz]
    exact realLE_refl realZero_mem_reals
  · intro u hu
    exact hu.2 _ (zero_mem_finiteRealSubsums a I)

/-- Every ordinary partial sum is one of the finite indexed subsums. -/
theorem IsRealPartialSumSequence.partialSum_mem_finiteRealSubsums {a p n : V}
    (hp : IsRealPartialSumSequence a p) (hn : n ∈ (ω : V)) :
    p ‘ n ∈ finiteRealSubsums a ω := by
  have hid : Bijective (identity n) n n := by
    refine ⟨identity_mem_function n, identity_injective n, ?_⟩
    apply mem_ext_iff.mpr
    intro x
    simp only [mem_range_iff, kpair_mem_identity_iff]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  refine mem_finiteRealSubsums.mpr ⟨range_subset_of_mem_function hp.2.1 _
    (value_mem_range hp.2.1 hn), n, ?_, n, hn, identity n, hid, a, p, hp, ?_, rfl⟩
  · exact IsOrdinal.ω.transitive _ hn
  · intro m hm
    have hv : (identity n) ‘ m = m := value_eq_of_kpair_mem (identity_mem_function n)
      (kpair_mem_identity_iff.mpr ⟨hm, rfl⟩)
    rw [hv]

/-- The sequential sum cannot exceed the supremum of all finite subsums. -/
theorem HasNonnegativeRealSum.le_indexedRealSum {a s t : V}
    (hs : HasNonnegativeRealSum a s) (ht : HasIndexedRealSum a ω t) : realLE s t := by
  obtain ⟨_, p, hp, hlub⟩ := hs
  apply hlub.2
  refine ⟨ht.2.1.1, ?_⟩
  intro x hx
  obtain ⟨n, hnx⟩ := mem_range_iff.mp hx
  have hn := (mem_of_mem_functions hp.2.1 hnx).1
  have he := value_eq_of_kpair_mem hp.2.1 hnx
  exact ht.2.1.2 x (he ▸ hp.partialSum_mem_finiteRealSubsums hn)

end LO.FirstOrder.SetTheory
