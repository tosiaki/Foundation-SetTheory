module

public import Foundation.FirstOrder.SetTheory.RealSeries
public import Foundation.FirstOrder.SetTheory.Recursion

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Partial sums exist internally, without any choice of infinitely many witnesses. -/
theorem exists_realPartialSumSequence {a : V} (ha : a ∈ (reals : V) ^ (ω : V)) :
    ∃ p, IsRealPartialSumSequence a p := by
  let F : V → V := fun z ↦
    ⟨succ (kpair.π₁ z), realAdd (kpair.π₂ z) (a ‘ (kpair.π₁ z))⟩ₖ
  have hF : ℒₛₑₜ-function₁[V] F := by dsimp [F]; definability
  let S := IsOrdinal.SuccLimitRecursionStep (⟨(0 : V), (realZero : V)⟩ₖ) F
  have hS : ℒₛₑₜ-function₁[V] S :=
    IsOrdinal.succLimitRecursionStep_definable _ F hF
  let T := IsOrdinal.transfiniteRecursionValueFn S
  letI hT : ℒₛₑₜ-function₁[V] T := IsOrdinal.transfiniteRecursionValueFn_definable S hS
  have h0 : T 0 = ⟨(0 : V), (realZero : V)⟩ₖ :=
    IsOrdinal.succLimitRecursionStep_zero_transfiniteRecursionValueFn _ F hF
  have hsucc (n : V) (hn : n ∈ (ω : V)) : T (succ n) = F (T n) :=
    IsOrdinal.succLimitRecursionStep_successor_transfiniteRecursionValueFn _ F hF (IsOrdinal.nat hn)
  have hinv : ∀ n ∈ (ω : V), kpair.π₁ (T n) = n ∧ kpair.π₂ (T n) ∈ (reals : V) := by
    apply naturalNumber_induction (fun n ↦ kpair.π₁ (T n) = n ∧
      kpair.π₂ (T n) ∈ (reals : V)) (by definability)
    · simpa only [h0, kpair.π₁_kpair, kpair.π₂_kpair] using
        And.intro (rfl : (0 : V) = 0) (realZero_mem_reals (V := V))
    · intro n hn ih
      have haR := range_subset_of_mem_function ha _ (value_mem_range ha hn)
      simpa [hsucc n hn, F, ih.1] using
        And.intro (rfl : succ n = succ n) (realAdd_mem_reals ih.2 haR)
  obtain ⟨p, hp, hg⟩ := graph_exists_mem_function_of_definableFunction (ω : V) reals
    (fun n ↦ kpair.π₂ (T n)) (by definability) (fun n hn ↦ (hinv n hn).2)
  have hv (n : V) (hn : n ∈ (ω : V)) : p ‘ n = kpair.π₂ (T n) :=
    value_eq_of_kpair_mem hp ((hg n hn _).mpr rfl)
  refine ⟨p, ha, hp, ?_, ?_⟩
  · simpa [h0] using hv 0 zero_mem_ω
  · intro n hn
    rw [hv (succ n) (ω_succ_closed hn), hsucc n hn, hv n hn]
    simp [F, (hinv n hn).1]

/-- Bounded partial sums of a nonnegative real sequence have a unique real sum. -/
theorem exists_nonnegativeRealSum_of_bounded {a p : V}
    (hp : IsRealPartialSumSequence a p)
    (hn : ∀ n ∈ (ω : V), realLE realZero (a ‘ n))
    (hb : IsBoundedAbove (range p)) : ∃ s, HasNonnegativeRealSum a s := by
  obtain ⟨s, hs⟩ := exists_isLeastUpperBound_of_exists_mem_of_boundedAbove
    ⟨p ‘ (0 : V), value_mem_range hp.2.1 zero_mem_ω⟩ hb
  exact ⟨s, hn, p, hp, hs⟩

end LO.FirstOrder.SetTheory
