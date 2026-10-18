module

public import Foundation.FirstOrder.SetTheory.RealPartialProducts

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem realMul_shuffle {x y z w : V}
    (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V))
    (hz : z ∈ (reals : V)) (hw : w ∈ (reals : V)) :
    realMul (realMul x y) (realMul z w) = realMul (realMul x z) (realMul y w) := by
  rw [realMul_assoc hx hy (realMul_mem_reals hz hw),
    ← realMul_assoc hy hz hw, realMul_comm hy hz,
    realMul_assoc hz hy hw, ← realMul_assoc hx hz (realMul_mem_reals hy hw)]

/-- Finite products commute with pointwise multiplication. Only the finite
prefix needs to satisfy the pointwise product equation. -/
theorem IsRealPartialProductSequence.prefix_mul {a b c p q r N : V}
    (hp : IsRealPartialProductSequence a p) (hq : IsRealPartialProductSequence b q)
    (hr : IsRealPartialProductSequence c r) (hN : N ∈ (ω : V))
    (hTerms : ∀ i ∈ N, c ‘ i = realMul (a ‘ i) (b ‘ i)) :
    r ‘ N = realMul (p ‘ N) (q ‘ N) := by
  have h : ∀ n ∈ (ω : V), n ⊆ N → r ‘ n = realMul (p ‘ n) (q ‘ n) := by
    apply naturalNumber_induction
      (fun n ↦ n ⊆ N → r ‘ n = realMul (p ‘ n) (q ‘ n)) (by definability)
    · intro _
      rw [hp.2.2.1, hq.2.2.1, hr.2.2.1, realMul_one_right realOne_mem_reals]
    · intro n hn ih hs
      have hnN := hs n (mem_succ_self n)
      have hsub : n ⊆ N := fun i hi ↦ hs i (mem_succ_iff.mpr (Or.inr hi))
      rw [hr.2.2.2 n hn, hp.2.2.2 n hn, hq.2.2.2 n hn, ih hsub, hTerms n hnN]
      exact realMul_shuffle
        (range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hn))
        (range_subset_of_mem_function hq.2.1 _ (value_mem_range hq.2.1 hn))
        (range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hn))
        (range_subset_of_mem_function hq.1 _ (value_mem_range hq.1 hn))
  exact h N hN (subset_refl N)

theorem HasRealFiniteProduct.mul {a b c N x y z : V}
    (hx : HasRealFiniteProduct a N x) (hy : HasRealFiniteProduct b N y)
    (hz : HasRealFiniteProduct c N z)
    (hTerms : ∀ i ∈ N, c ‘ i = realMul (a ‘ i) (b ‘ i)) : z = realMul x y := by
  obtain ⟨hN, p, hp, hpx⟩ := hx
  obtain ⟨_, q, hq, hqy⟩ := hy
  obtain ⟨_, r, hr, hrz⟩ := hz
  rw [← hpx, ← hqy, ← hrz]
  exact hp.prefix_mul hq hr hN hTerms

/-- Pointwise multiplication and its partial products are internal functions,
constructed once rather than choosing separate witnesses for finite products. -/
theorem exists_realProductSequence {a b p q : V}
    (hp : IsRealPartialProductSequence a p) (hq : IsRealPartialProductSequence b q) :
    ∃ c r, IsRealPartialProductSequence c r ∧
      (∀ n ∈ (ω : V), c ‘ n = realMul (a ‘ n) (b ‘ n)) ∧
      ∀ n ∈ (ω : V), r ‘ n = realMul (p ‘ n) (q ‘ n) := by
  have hF : ℒₛₑₜ-function₁[V] (fun n ↦ realMul (a ‘ n) (b ‘ n)) :=
    Language.DefinableFunction₂.comp (F := realMul)
      (Language.DefinableFunction₂.comp (F := value) (.const a) (.projection 0))
      (Language.DefinableFunction₂.comp (F := value) (.const b) (.projection 0))
  obtain ⟨c, hc, hcg⟩ := graph_exists_mem_function_of_definableFunction ω reals
    (fun n ↦ realMul (a ‘ n) (b ‘ n)) hF (fun n hn ↦ realMul_mem_reals
      (range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hn))
      (range_subset_of_mem_function hq.1 _ (value_mem_range hq.1 hn)))
  have hcv : ∀ n ∈ (ω : V), c ‘ n = realMul (a ‘ n) (b ‘ n) := fun n hn ↦
    value_eq_of_kpair_mem hc ((hcg n hn _).mpr rfl)
  obtain ⟨r, hr⟩ := exists_realPartialProductSequence hc
  exact ⟨c, r, hr, hcv, fun n hn ↦ hp.prefix_mul hq hr hn
    (fun i hi ↦ hcv i (IsOrdinal.ω.transitive _ hn _ hi))⟩

end LO.FirstOrder.SetTheory
