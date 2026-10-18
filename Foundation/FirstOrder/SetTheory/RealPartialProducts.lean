module

public import Foundation.FirstOrder.SetTheory.RealSeriesScaling
public import Foundation.FirstOrder.SetTheory.Recursion

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Internal partial products; the product of no factors is one. -/
def IsRealPartialProductSequence (a p : V) : Prop :=
  a ∈ (reals : V) ^ (ω : V) ∧ p ∈ (reals : V) ^ (ω : V) ∧
  p ‘ (0 : V) = realOne ∧
  ∀ n ∈ (ω : V), p ‘ (succ n) = realMul (p ‘ n) (a ‘ n)

instance IsRealPartialProductSequence.definable :
    ℒₛₑₜ-relation[V] IsRealPartialProductSequence := by
  unfold IsRealPartialProductSequence realOne
  definability

/-- Recursion constructs the entire product sequence in ZF. -/
theorem exists_realPartialProductSequence {a : V} (ha : a ∈ (reals : V) ^ (ω : V)) :
    ∃ p, IsRealPartialProductSequence a p := by
  let F : V → V := fun z ↦
    ⟨succ (kpair.π₁ z), realMul (kpair.π₂ z) (a ‘ (kpair.π₁ z))⟩ₖ
  have hF : ℒₛₑₜ-function₁[V] F := by dsimp [F]; definability
  let S := IsOrdinal.SuccLimitRecursionStep (⟨(0 : V), (realOne : V)⟩ₖ) F
  have hS : ℒₛₑₜ-function₁[V] S :=
    IsOrdinal.succLimitRecursionStep_definable _ F hF
  let T := IsOrdinal.transfiniteRecursionValueFn S
  letI hT : ℒₛₑₜ-function₁[V] T := IsOrdinal.transfiniteRecursionValueFn_definable S hS
  have h0 : T 0 = ⟨(0 : V), (realOne : V)⟩ₖ :=
    IsOrdinal.succLimitRecursionStep_zero_transfiniteRecursionValueFn _ F hF
  have hsucc (n : V) (hn : n ∈ (ω : V)) : T (succ n) = F (T n) :=
    IsOrdinal.succLimitRecursionStep_successor_transfiniteRecursionValueFn _ F hF (IsOrdinal.nat hn)
  have hinv : ∀ n ∈ (ω : V), kpair.π₁ (T n) = n ∧ kpair.π₂ (T n) ∈ (reals : V) := by
    apply naturalNumber_induction (fun n ↦ kpair.π₁ (T n) = n ∧
      kpair.π₂ (T n) ∈ (reals : V)) (by definability)
    · simpa only [h0, kpair.π₁_kpair, kpair.π₂_kpair] using
        And.intro (rfl : (0 : V) = 0) (realOne_mem_reals (V := V))
    · intro n hn ih
      have haR := range_subset_of_mem_function ha _ (value_mem_range ha hn)
      simpa [hsucc n hn, F, ih.1] using
        And.intro (rfl : succ n = succ n) (realMul_mem_reals ih.2 haR)
  obtain ⟨p, hp, hg⟩ := graph_exists_mem_function_of_definableFunction (ω : V) reals
    (fun n ↦ kpair.π₂ (T n)) (by definability) (fun n hn ↦ (hinv n hn).2)
  have hv (n : V) (hn : n ∈ (ω : V)) : p ‘ n = kpair.π₂ (T n) :=
    value_eq_of_kpair_mem hp ((hg n hn _).mpr rfl)
  refine ⟨p, ha, hp, ?_, ?_⟩
  · simpa [h0] using hv 0 zero_mem_ω
  · intro n hn
    rw [hv (succ n) (ω_succ_closed hn), hsucc n hn, hv n hn]
    simp [F, (hinv n hn).1]

/-- A finite product is independent of factors beyond its endpoint. -/
theorem IsRealPartialProductSequence.prefix_congr {a b p q N : V}
    (hp : IsRealPartialProductSequence a p) (hq : IsRealPartialProductSequence b q)
    (hN : N ∈ (ω : V)) (hTerms : ∀ i ∈ N, a ‘ i = b ‘ i) : p ‘ N = q ‘ N := by
  have h : ∀ n ∈ (ω : V), n ⊆ N → p ‘ n = q ‘ n := by
    apply naturalNumber_induction (fun n ↦ n ⊆ N → p ‘ n = q ‘ n) (by definability)
    · intro _
      rw [hp.2.2.1, hq.2.2.1]
    · intro n hn ih hs
      have hnN : n ∈ N := hs n (mem_succ_self n)
      have hsub : n ⊆ N := by
        intro i hi
        exact hs i (mem_succ_iff.mpr (Or.inr hi))
      rw [hp.2.2.2 n hn, hq.2.2.2 n hn, ih hsub, hTerms n hnN]
  exact h N hN (subset_refl N)

theorem IsRealPartialProductSequence.unique_values {a p q : V}
    (hp : IsRealPartialProductSequence a p) (hq : IsRealPartialProductSequence a q) :
    ∀ n ∈ (ω : V), p ‘ n = q ‘ n := by
  intro n hn
  exact hp.prefix_congr hq hn (fun _ _ ↦ rfl)

theorem IsRealPartialProductSequence.prefix_nonnegative {a p N : V}
    (hp : IsRealPartialProductSequence a p) (hN : N ∈ (ω : V))
    (hTerms : ∀ i ∈ N, realLE realZero (a ‘ i)) : realLE realZero (p ‘ N) := by
  have h : ∀ n ∈ (ω : V), n ⊆ N → realLE realZero (p ‘ n) := by
    apply naturalNumber_induction (fun n ↦ n ⊆ N → realLE realZero (p ‘ n)) (by definability)
    · intro _
      rw [hp.2.2.1]
      exact realZero_le_realOne
    · intro n hn ih hs
      have hnN : n ∈ N := hs n (mem_succ_self n)
      have hsub : n ⊆ N := fun i hi ↦ hs i (mem_succ_iff.mpr (Or.inr hi))
      rw [hp.2.2.2 n hn, realMul_eq_realMulNonneg_of_nonneg (ih hsub) (hTerms n hnN)]
      exact realZero_le_realMulNonneg (ih hsub) (hTerms n hnN)
  exact h N hN (subset_refl N)

/-- The value of an internal finite real product, witnessed by recursion. -/
def HasRealFiniteProduct (a n r : V) : Prop :=
  n ∈ (ω : V) ∧ ∃ p, IsRealPartialProductSequence a p ∧ p ‘ n = r

instance HasRealFiniteProduct.definable : ℒₛₑₜ-relation₃[V] HasRealFiniteProduct := by
  unfold HasRealFiniteProduct
  definability

theorem exists_realFiniteProduct {a n : V} (ha : a ∈ (reals : V) ^ (ω : V))
    (hn : n ∈ (ω : V)) : ∃ r ∈ (reals : V), HasRealFiniteProduct a n r := by
  obtain ⟨p, hp⟩ := exists_realPartialProductSequence ha
  exact ⟨p ‘ n, range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hn),
    hn, p, hp, rfl⟩

theorem HasRealFiniteProduct.unique {a n r s : V}
    (hr : HasRealFiniteProduct a n r) (hs : HasRealFiniteProduct a n s) : r = s := by
  obtain ⟨hn, p, hp, hpr⟩ := hr
  obtain ⟨_, q, hq, hqs⟩ := hs
  exact hpr.symm.trans ((hp.unique_values hq n hn).trans hqs)

theorem HasRealFiniteProduct.zero_iff {a r : V} (ha : a ∈ (reals : V) ^ (ω : V)) :
    HasRealFiniteProduct a 0 r ↔ r = realOne := by
  constructor
  · rintro ⟨_, p, hp, hpr⟩
    exact hpr.symm.trans hp.2.2.1
  · rintro rfl
    obtain ⟨p, hp⟩ := exists_realPartialProductSequence ha
    exact ⟨zero_mem_ω, p, hp, hp.2.2.1⟩

end LO.FirstOrder.SetTheory
