module

public import Foundation.FirstOrder.SetTheory.Real

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Internal partial sums, with the empty partial sum at index zero. -/
def IsRealPartialSumSequence (a p : V) : Prop :=
  a ∈ (reals : V) ^ (ω : V) ∧ p ∈ (reals : V) ^ (ω : V) ∧
  p ‘ (0 : V) = realZero ∧
  ∀ n ∈ (ω : V), p ‘ (succ n) = realAdd (p ‘ n) (a ‘ n)

instance IsRealPartialSumSequence.definable :
    ℒₛₑₜ-relation[V] IsRealPartialSumSequence := by
  unfold IsRealPartialSumSequence realZero
  definability

/-- A finite real sum for a nonnegative series. Divergent series have no such sum.
The supremum is over all finite initial partial sums, including zero. -/
def HasNonnegativeRealSum (a s : V) : Prop :=
  (∀ n ∈ (ω : V), realLE realZero (a ‘ n)) ∧
  ∃ p, IsRealPartialSumSequence a p ∧ IsLeastUpperBound (range p) s

instance HasNonnegativeRealSum.definable :
    ℒₛₑₜ-relation[V] HasNonnegativeRealSum := by
  unfold HasNonnegativeRealSum IsLeastUpperBound IsUpperBound realZero
  definability

theorem IsRealPartialSumSequence.value_unique {a p q : V}
    (hp : IsRealPartialSumSequence a p) (hq : IsRealPartialSumSequence a q) :
    ∀ n ∈ (ω : V), p ‘ n = q ‘ n := by
  apply naturalNumber_induction (fun n ↦ p ‘ n = q ‘ n) (by definability)
  · exact hp.2.2.1.trans hq.2.2.1.symm
  · intro n hn ih
    rw [hp.2.2.2 n hn, hq.2.2.2 n hn, ih]

theorem IsRealPartialSumSequence.unique {a p q : V}
    (hp : IsRealPartialSumSequence a p) (hq : IsRealPartialSumSequence a q) : p = q := by
  apply function_ext hp.2.1 hq.2.1
  intro n hn y _ hny
  have he := value_eq_of_kpair_mem hp.2.1 hny
  have hval := hp.value_unique hq n hn
  have hy : q ‘ n = y := hval.symm.trans he
  obtain ⟨z, _, hz⟩ := exists_of_mem_function hq.2.1 n hn
  have hzy : z = y := (value_eq_of_kpair_mem hq.2.1 hz).symm.trans hy
  exact hzy ▸ hz

theorem HasNonnegativeRealSum.mem_reals {a s : V} (h : HasNonnegativeRealSum a s) :
    s ∈ (reals : V) := h.2.choose_spec.2.1.1

theorem HasNonnegativeRealSum.unique {a s t : V}
    (hs : HasNonnegativeRealSum a s) (ht : HasNonnegativeRealSum a t) : s = t := by
  obtain ⟨p, hp, hps⟩ := hs.2
  obtain ⟨q, hq, hqt⟩ := ht.2
  have he := hp.unique hq
  subst q
  exact realLE_antisymm (hps.2 t hqt.1) (hqt.2 s hps.1)

theorem HasNonnegativeRealSum.nonneg {a s : V} (h : HasNonnegativeRealSum a s) :
    realLE realZero s := by
  obtain ⟨p, hp, hs⟩ := h.2
  have hh := hs.1.2 _ (value_mem_range hp.2.1 zero_mem_ω)
  simpa only [hp.2.2.1] using hh

end LO.FirstOrder.SetTheory
