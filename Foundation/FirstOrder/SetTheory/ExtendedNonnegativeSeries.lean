module

public import Foundation.FirstOrder.SetTheory.ExtendedNonnegativeSupremum
public import Foundation.FirstOrder.SetTheory.Recursion

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

def IsExtendedNonnegativePartialSumSequence (a p : V) : Prop :=
  a ∈ (extendedNonnegativeReals : V) ^ (ω : V) ∧
  p ∈ (extendedNonnegativeReals : V) ^ (ω : V) ∧ p ‘ (0 : V) = realZero ∧
  ∀ n ∈ (ω : V), p ‘ (succ n) = extendedNonnegativeRealAdd (p ‘ n) (a ‘ n)

instance IsExtendedNonnegativePartialSumSequence.definable :
    ℒₛₑₜ-relation[V] IsExtendedNonnegativePartialSumSequence := by
  unfold IsExtendedNonnegativePartialSumSequence realZero
  definability

/-- Unlike finite real series, every extended nonnegative series has a sum. -/
def HasExtendedNonnegativeSum (a s : V) : Prop :=
  ∃ p, IsExtendedNonnegativePartialSumSequence a p ∧ IsExtendedNonnegativeSupremum (range p) s

instance HasExtendedNonnegativeSum.definable : ℒₛₑₜ-relation[V] HasExtendedNonnegativeSum := by
  unfold HasExtendedNonnegativeSum
  definability

theorem exists_extendedNonnegativePartialSumSequence {a : V}
    (ha : a ∈ (extendedNonnegativeReals : V) ^ (ω : V)) :
    ∃ p, IsExtendedNonnegativePartialSumSequence a p := by
  let F : V → V := fun z ↦
    ⟨succ (kpair.π₁ z), extendedNonnegativeRealAdd (kpair.π₂ z) (a ‘ (kpair.π₁ z))⟩ₖ
  have hF : ℒₛₑₜ-function₁[V] F := by dsimp [F]; definability
  let S := IsOrdinal.SuccLimitRecursionStep (⟨(0 : V), (realZero : V)⟩ₖ) F
  have hS : ℒₛₑₜ-function₁[V] S := IsOrdinal.succLimitRecursionStep_definable _ F hF
  let T := IsOrdinal.transfiniteRecursionValueFn S
  letI hT : ℒₛₑₜ-function₁[V] T := IsOrdinal.transfiniteRecursionValueFn_definable S hS
  have h0 : T 0 = ⟨(0 : V), (realZero : V)⟩ₖ :=
    IsOrdinal.succLimitRecursionStep_zero_transfiniteRecursionValueFn _ F hF
  have hsucc (n : V) (hn : n ∈ (ω : V)) : T (succ n) = F (T n) :=
    IsOrdinal.succLimitRecursionStep_successor_transfiniteRecursionValueFn _ F hF (IsOrdinal.nat hn)
  have hinv : ∀ n ∈ (ω : V), kpair.π₁ (T n) = n ∧
      kpair.π₂ (T n) ∈ (extendedNonnegativeReals : V) := by
    apply naturalNumber_induction (fun n ↦ kpair.π₁ (T n) = n ∧
      kpair.π₂ (T n) ∈ (extendedNonnegativeReals : V)) (by definability)
    · simpa only [h0, kpair.π₁_kpair, kpair.π₂_kpair] using
        And.intro (rfl : (0 : V) = 0) (zero_mem_extendedNonnegativeReals (V := V))
    · intro n hn ih
      have haR := range_subset_of_mem_function ha _ (value_mem_range ha hn)
      simpa [hsucc n hn, F, ih.1] using
        And.intro (rfl : succ n = succ n) (extendedNonnegativeRealAdd_mem ih.2 haR)
  obtain ⟨p, hp, hg⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) extendedNonnegativeReals (fun n ↦ kpair.π₂ (T n))
    (by definability) (fun n hn ↦ (hinv n hn).2)
  have hv (n : V) (hn : n ∈ (ω : V)) : p ‘ n = kpair.π₂ (T n) :=
    value_eq_of_kpair_mem hp ((hg n hn _).mpr rfl)
  refine ⟨p, ha, hp, ?_, ?_⟩
  · simpa [h0] using hv 0 zero_mem_ω
  · intro n hn
    rw [hv (succ n) (ω_succ_closed hn), hsucc n hn, hv n hn]
    simp [F, (hinv n hn).1]

theorem IsExtendedNonnegativePartialSumSequence.value_unique {a p q : V}
    (hp : IsExtendedNonnegativePartialSumSequence a p)
    (hq : IsExtendedNonnegativePartialSumSequence a q) :
    ∀ n ∈ (ω : V), p ‘ n = q ‘ n := by
  apply naturalNumber_induction (fun n ↦ p ‘ n = q ‘ n) (by definability)
  · exact hp.2.2.1.trans hq.2.2.1.symm
  · intro n hn ih
    rw [hp.2.2.2 n hn, hq.2.2.2 n hn, ih]

theorem IsExtendedNonnegativePartialSumSequence.unique {a p q : V}
    (hp : IsExtendedNonnegativePartialSumSequence a p)
    (hq : IsExtendedNonnegativePartialSumSequence a q) : p = q := by
  apply function_ext hp.2.1 hq.2.1
  intro n hn y _ hny
  have he := value_eq_of_kpair_mem hp.2.1 hny
  have hy : q ‘ n = y := (hp.value_unique hq n hn).symm.trans he
  obtain ⟨z, _, hz⟩ := exists_of_mem_function hq.2.1 n hn
  exact ((value_eq_of_kpair_mem hq.2.1 hz).symm.trans hy) ▸ hz

theorem exists_extendedNonnegativeSum {a : V}
    (ha : a ∈ (extendedNonnegativeReals : V) ^ (ω : V)) :
    ∃ s, HasExtendedNonnegativeSum a s := by
  obtain ⟨p, hp⟩ := exists_extendedNonnegativePartialSumSequence ha
  exact ⟨extendedNonnegativeSupremum (range p), p, hp,
    extendedNonnegativeSupremum_spec (range_subset_of_mem_function hp.2.1)⟩

theorem HasExtendedNonnegativeSum.unique {a s t : V}
    (hs : HasExtendedNonnegativeSum a s) (ht : HasExtendedNonnegativeSum a t) : s = t := by
  obtain ⟨p, hp, hps⟩ := hs
  obtain ⟨q, hq, hqt⟩ := ht
  rw [← hp.unique hq] at hqt
  exact hps.unique hqt

theorem HasExtendedNonnegativeSum.mem_extendedNonnegativeReals {a s : V}
    (hs : HasExtendedNonnegativeSum a s) : s ∈ (extendedNonnegativeReals : V) :=
  hs.choose_spec.2.1.1

theorem HasExtendedNonnegativeSum.eq_infinity_of_term {a s n : V}
    (hs : HasExtendedNonnegativeSum a s) (hn : n ∈ (ω : V))
    (hTerm : a ‘ n = nonnegativeRealInfinity) : s = nonnegativeRealInfinity := by
  obtain ⟨p, hp, hSup⟩ := hs
  have hNext : p ‘ (succ n) = nonnegativeRealInfinity := by
    rw [hp.2.2.2 n hn, hTerm, extendedNonnegativeRealAdd_infinity_right]
  have hTop : (nonnegativeRealInfinity : V) ∈ range p :=
    hNext ▸ value_mem_range hp.2.1 (ω_succ_closed hn)
  exact extendedNonnegativeRealLE_antisymm
    (extendedNonnegativeRealLE_infinity hSup.1.1) (hSup.1.2 _ hTop)

end LO.FirstOrder.SetTheory
