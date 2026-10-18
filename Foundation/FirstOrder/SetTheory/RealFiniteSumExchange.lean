module

public import Foundation.FirstOrder.SetTheory.RealFiniteSumAddition

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A finite prefix of zero terms has zero sum, regardless of the tail. -/
theorem IsRealPartialSumSequence.prefix_zero {a p N : V}
    (hp : IsRealPartialSumSequence a p) (hN : N ∈ (ω : V))
    (hTerms : ∀ i ∈ N, a ‘ i = realZero) : p ‘ N = realZero := by
  have h : ∀ n ∈ (ω : V), n ⊆ N → p ‘ n = realZero := by
    apply naturalNumber_induction (fun n ↦ n ⊆ N → p ‘ n = realZero) (by definability)
    · intro _
      exact hp.2.2.1
    · intro n hn ih hs
      have hnN := hs n (mem_succ_self n)
      have hsub : n ⊆ N := fun i hi ↦ hs i (mem_succ_iff.mpr (Or.inr hi))
      rw [hp.2.2.2 n hn, ih hsub, hTerms n hnN, realAdd_zero_right realZero_mem_reals]
  exact h N hN (subset_refl N)

/-- Summing a finite real matrix by rows or by columns gives the same result.
Only entries and totals in the finite rectangle are constrained. Neither
nonnegativity nor a choice axiom is needed. -/
theorem real_finite_sum_exchange {T P U Q a p b q N K : V}
    (hp : IsRealPartialSumSequence a p) (hq : IsRealPartialSumSequence b q)
    (hN : N ∈ (ω : V)) (hK : K ∈ (ω : V))
    (hRows : ∀ i ∈ N, IsRealPartialSumSequence (T ‘ i) (P ‘ i))
    (hCols : ∀ j ∈ K, IsRealPartialSumSequence (U ‘ j) (Q ‘ j))
    (hTranspose : ∀ i ∈ N, ∀ j ∈ K, (T ‘ i) ‘ j = (U ‘ j) ‘ i)
    (hRowTotals : ∀ i ∈ N, a ‘ i = (P ‘ i) ‘ K)
    (hColTotals : ∀ j ∈ K, b ‘ j = (Q ‘ j) ‘ N) : p ‘ N = q ‘ K := by
  classical
  have h : ∀ n ∈ (ω : V), n ⊆ N → ∀ d r,
      IsRealPartialSumSequence d r →
      (∀ j ∈ K, d ‘ j = (Q ‘ j) ‘ n) → r ‘ K = p ‘ n := by
    apply naturalNumber_induction (fun n ↦ n ⊆ N → ∀ d r,
      IsRealPartialSumSequence d r →
      (∀ j ∈ K, d ‘ j = (Q ‘ j) ‘ n) → r ‘ K = p ‘ n) (by definability)
    · intro _ d r hr hd
      rw [hp.2.2.1]
      exact hr.prefix_zero hK (fun j hj ↦ (hd j hj).trans (hCols j hj).2.2.1)
    · intro n hn ih hs d r hr hd
      have hnN := hs n (mem_succ_self n)
      have hsub : n ⊆ N := fun i hi ↦ hs i (mem_succ_iff.mpr (Or.inr hi))
      let F : V → V := fun j ↦ if j ∈ K then (Q ‘ j) ‘ n else realZero
      have hF : ℒₛₑₜ-function₁[V] F := by
        have hd : ℒₛₑₜ-relation[V] (fun z j ↦
          (j ∈ K ∧ z = (Q ‘ j) ‘ n) ∨ (j ∉ K ∧ z = realZero)) := by
          unfold realZero
          definability
        apply hd.of_iff
        intro v
        change v 0 = F (v 1) ↔ _
        dsimp [F]
        split <;> simp_all
      have hInto : ∀ j ∈ (ω : V), F j ∈ (reals : V) := by
        intro j _
        by_cases hj : j ∈ K
        · simpa only [F, if_pos hj] using
            range_subset_of_mem_function (hCols j hj).2.1 _
              (value_mem_range (hCols j hj).2.1 hn)
        · simpa only [F, if_neg hj] using (realZero_mem_reals (V := V))
      obtain ⟨e, he, heg⟩ := graph_exists_mem_function_of_definableFunction
        ω reals F hF hInto
      have hev : ∀ j ∈ K, e ‘ j = (Q ‘ j) ‘ n := by
        intro j hj
        have hjω := IsOrdinal.ω.transitive _ hK _ hj
        simpa only [F, if_pos hj] using
          value_eq_of_kpair_mem he ((heg j hjω (F j)).mpr rfl)
      obtain ⟨s, hsum⟩ := exists_realPartialSumSequence he
      have hprev := ih hsub e s hsum hev
      have hstep : r ‘ K = realAdd (s ‘ K) ((P ‘ n) ‘ K) := by
        apply hsum.prefix_add (hRows n hnN) hr hK
        intro j hj
        rw [hd j hj, (hCols j hj).2.2.2 n hn, hev j hj, hTranspose n hnN j hj]
      rw [hstep, hprev, hp.2.2.2 n hn, hRowTotals n hnN]
  exact (h N hN (subset_refl N) b q hq hColTotals).symm

end LO.FirstOrder.SetTheory
