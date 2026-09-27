module

public import Foundation.FirstOrder.SetTheory.BoundedRationalSequences

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

noncomputable def rationalSequenceAppend (f α s : V) : V := insert ⟨α,s⟩ₖ f

instance rationalSequenceAppend.definable : ℒₛₑₜ-function₃[V] rationalSequenceAppend := by
  unfold rationalSequenceAppend
  definability

theorem rationalSequenceAppend_mem_function {f α s : V}
    (hf : f ∈ (rationals : V) ^ α) (hs : s ∈ (rationals : V)) :
    rationalSequenceAppend f α s ∈ (rationals : V) ^ succ α := by
  letI : IsFunction f := IsFunction.of_mem hf
  have hn : α ∉ domain f := by rw [domain_eq_of_mem_function hf]; exact mem_irrefl _
  letI : IsFunction (rationalSequenceAppend f α s) := IsFunction.insert f α s hn
  have hd : domain (rationalSequenceAppend f α s) = succ α := by
    simp only [rationalSequenceAppend, domain_insert, domain_eq_of_mem_function hf]
    rfl
  have hr : range (rationalSequenceAppend f α s) ⊆ (rationals : V) := by
    intro q hq
    rw [rationalSequenceAppend, range_insert] at hq
    exact (mem_insert.mp hq).elim (fun he ↦ he ▸ hs) (range_subset_of_mem_function hf q)
  have hh := IsFunction.mem_function (rationalSequenceAppend f α s)
  rw [hd] at hh
  exact mem_function_of_mem_function_of_subset hh hr

theorem rationalSequenceAppend_value_old {f α s i : V}
    (hf : f ∈ (rationals : V) ^ α) (hs : s ∈ (rationals : V)) (hi : i ∈ α) :
    (rationalSequenceAppend f α s) ‘ i = f ‘ i := by
  obtain ⟨q, _hq, hiq⟩ := exists_of_mem_function hf i hi
  exact (value_eq_of_kpair_mem (rationalSequenceAppend_mem_function hf hs)
    (mem_insert.mpr (Or.inr hiq))).trans (value_eq_of_kpair_mem hf hiq).symm

theorem rationalSequenceAppend_value_last {f α s : V}
    (hf : f ∈ (rationals : V) ^ α) (hs : s ∈ (rationals : V)) :
    (rationalSequenceAppend f α s) ‘ α = s :=
  value_eq_of_kpair_mem (rationalSequenceAppend_mem_function hf hs) (mem_insert.mpr (Or.inl rfl))

theorem IsIncreasingRationalSequence.append {f α s : V}
    (h : IsIncreasingRationalSequence f α) (hs : IsRationalUpperBound f s) :
    IsIncreasingRationalSequence (rationalSequenceAppend f α s) (succ α) := by
  letI := h.1
  refine ⟨IsOrdinal.succ, rationalSequenceAppend_mem_function h.2.1 hs.1, ?_⟩
  intro i _hi j hj hij
  rcases mem_succ_iff.mp hj with rfl | hjα
  · rw [rationalSequenceAppend_value_old h.2.1 hs.1 hij,
      rationalSequenceAppend_value_last h.2.1 hs.1]
    exact hs.2 _ (value_mem_range h.2.1 hij)
  · have hiα := h.1.transitive _ hjα _ hij
    rw [rationalSequenceAppend_value_old h.2.1 hs.1 hiα,
      rationalSequenceAppend_value_old h.2.1 hs.1 hjα]
    exact h.2.2 i hiα j hjα hij

theorem IsRationalUpperBound.append {f α s q : V}
    (h : IsRationalUpperBound f q) (hsq : rationalLT s q) :
    IsRationalUpperBound (rationalSequenceAppend f α s) q := by
  refine ⟨h.1, ?_⟩
  intro x hx
  rw [rationalSequenceAppend, range_insert] at hx
  exact (mem_insert.mp hx).elim (fun he ↦ he ▸ hsq) (h.2 x)

/-- Appending a rational between a uniform old bound and q preserves a
uniform bound strictly below q. This is the successor extension invariant. -/
theorem IsIncreasingRationalSequence.exists_append_with_headroom {f α q : V}
    (h : IsIncreasingRationalSequence f α) (hq : HasRationalHeadroom f q) :
    ∃ s ∈ (rationals : V), IsRationalUpperBound f s ∧
      IsIncreasingRationalSequence (rationalSequenceAppend f α s) (succ α) ∧
      HasRationalHeadroom (rationalSequenceAppend f α s) q := by
  obtain ⟨hqQ, r, hr, hrq⟩ := hq
  obtain ⟨s, hs, hrs, hsq⟩ := exists_rational_between hrq
  obtain ⟨t, ht, hst, htq⟩ := exists_rational_between hsq
  have hfs := hr.mono hrs
  exact ⟨s, hs, hfs, h.append hfs,
    hqQ, t, (hfs.mono hst).append hst, htq⟩

theorem rationalSequenceAppend_restrict {f α s : V} (hf : f ∈ (rationals : V) ^ α) :
    (rationalSequenceAppend f α s) ↾ α = f := by
  letI : IsFunction f := IsFunction.of_mem hf
  rw [rationalSequenceAppend, restrict_insert_kpair_eq_restrict_of_not_mem (mem_irrefl α)]
  exact IsFunction.restrict_eq_self f α (by rw [domain_eq_of_mem_function hf])

end LO.FirstOrder.SetTheory
