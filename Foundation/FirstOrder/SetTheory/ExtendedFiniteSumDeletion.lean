module

public import Foundation.FirstOrder.SetTheory.ExtendedFiniteSumComparison

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Replacing one term by zero splits that term off from every finite
sum containing its index. No cancellation is used, so infinity is allowed. -/
theorem IsExtendedNonnegativePartialSumSequence.delete_term {a b p q k : V}
    (hp : IsExtendedNonnegativePartialSumSequence a p)
    (hq : IsExtendedNonnegativePartialSumSequence b q)
    (hk : k ∈ (ω : V)) (hZero : b ‘ k = realZero)
    (hOther : ∀ i ∈ (ω : V), i ≠ k → b ‘ i = a ‘ i) :
    ∀ N ∈ (ω : V), k ∈ N →
      p ‘ N = extendedNonnegativeRealAdd (q ‘ N) (a ‘ k) := by
  have hak := range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hk)
  apply naturalNumber_induction
    (fun N ↦ k ∈ N → p ‘ N = extendedNonnegativeRealAdd (q ‘ N) (a ‘ k)) (by definability)
  · intro h; exact (not_mem_empty h).elim
  · intro n hn ih hkn
    rcases mem_succ_iff.mp hkn with hEq | hkn
    · subst k
      have hPrefix : ∀ i ∈ n, a ‘ i = b ‘ i := by
        intro i hi
        exact (hOther i (IsOrdinal.ω.transitive _ hn _ hi)
          (fun he ↦ mem_irrefl n (he ▸ hi))).symm
      have hpq := hp.prefix_eq hq hn hPrefix
      have hqn := range_subset_of_mem_function hq.2.1 _ (value_mem_range hq.2.1 hn)
      rw [hp.2.2.2 n hn, hq.2.2.2 n hn, hZero,
        extendedNonnegativeRealAdd_zero_right hqn, hpq]
    · have hnk : n ≠ k := fun he ↦ mem_irrefl k (he ▸ hkn)
      have hqn := range_subset_of_mem_function hq.2.1 _ (value_mem_range hq.2.1 hn)
      have han := range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hn)
      rw [hp.2.2.2 n hn, hq.2.2.2 n hn, ih hkn, hOther n hn hnk,
        extendedNonnegativeRealAdd_assoc hqn hak han,
        extendedNonnegativeRealAdd_comm hak han,
        ← extendedNonnegativeRealAdd_assoc hqn han hak]

/-- The zeroed sequence and its running sums exist internally in ZF. -/
theorem exists_deletedTermSequence {a p k : V}
    (hp : IsExtendedNonnegativePartialSumSequence a p) (hk : k ∈ (ω : V)) :
    ∃ b q, IsExtendedNonnegativePartialSumSequence b q ∧ b ‘ k = realZero ∧
      (∀ i ∈ (ω : V), i ≠ k → b ‘ i = a ‘ i) ∧
      ∀ N ∈ (ω : V), k ∈ N → p ‘ N = extendedNonnegativeRealAdd (q ‘ N) (a ‘ k) := by
  classical
  let F : V → V := fun i ↦ if i = k then realZero else a ‘ i
  have hDef : ℒₛₑₜ-function₁[V] F := by
    have h : ℒₛₑₜ-relation[V] (fun z i ↦
      (i = k ∧ z = realZero) ∨ (i ≠ k ∧ z = a ‘ i)) := by unfold realZero; definability
    apply h.of_iff
    intro v
    change v 0 = F (v 1) ↔ _
    dsimp [F]
    split_ifs <;> simp_all
  obtain ⟨b, hb, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) extendedNonnegativeReals F hDef (by
      intro i hi
      dsimp [F]
      split_ifs
      · exact zero_mem_extendedNonnegativeReals
      · exact range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hi))
  have hVal : ∀ i ∈ (ω : V), b ‘ i = F i :=
    fun i hi ↦ value_eq_of_kpair_mem hb ((hGraph i hi _).mpr rfl)
  have hZero : b ‘ k = realZero := by simpa only [F, if_pos rfl] using hVal k hk
  have hOther : ∀ i ∈ (ω : V), i ≠ k → b ‘ i = a ‘ i := by
    intro i hi hik
    simpa only [F, if_neg hik] using hVal i hi
  obtain ⟨q, hq⟩ := exists_extendedNonnegativePartialSumSequence hb
  exact ⟨b, q, hq, hZero, hOther, hp.delete_term hq hk hZero hOther⟩

end LO.FirstOrder.SetTheory
