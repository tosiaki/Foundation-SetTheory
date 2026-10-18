module

public import Foundation.FirstOrder.SetTheory.ExtendedFiniteSumComparison

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem extendedNonnegativeRealAdd_shuffle {x y z w : V}
    (hx : x ∈ (extendedNonnegativeReals : V)) (hy : y ∈ (extendedNonnegativeReals : V))
    (hz : z ∈ (extendedNonnegativeReals : V)) (hw : w ∈ (extendedNonnegativeReals : V)) :
    extendedNonnegativeRealAdd (extendedNonnegativeRealAdd x y) (extendedNonnegativeRealAdd z w) =
      extendedNonnegativeRealAdd (extendedNonnegativeRealAdd x z) (extendedNonnegativeRealAdd y w) := by
  rw [extendedNonnegativeRealAdd_assoc hx hy (extendedNonnegativeRealAdd_mem hz hw),
    ← extendedNonnegativeRealAdd_assoc hy hz hw,
    extendedNonnegativeRealAdd_comm hy hz,
    extendedNonnegativeRealAdd_assoc hz hy hw,
    ← extendedNonnegativeRealAdd_assoc hx hz (extendedNonnegativeRealAdd_mem hy hw)]

/-- Finite sums commute with componentwise addition. Only terms before
the finite endpoint need satisfy the componentwise equation. -/
theorem IsExtendedNonnegativePartialSumSequence.prefix_add {a b c p q r N : V}
    (hp : IsExtendedNonnegativePartialSumSequence a p)
    (hq : IsExtendedNonnegativePartialSumSequence b q)
    (hr : IsExtendedNonnegativePartialSumSequence c r)
    (hN : N ∈ (ω : V))
    (hTerms : ∀ i ∈ N, c ‘ i = extendedNonnegativeRealAdd (a ‘ i) (b ‘ i)) :
    r ‘ N = extendedNonnegativeRealAdd (p ‘ N) (q ‘ N) := by
  have h : ∀ n ∈ (ω : V), n ⊆ N →
      r ‘ n = extendedNonnegativeRealAdd (p ‘ n) (q ‘ n) := by
    apply naturalNumber_induction
      (fun n ↦ n ⊆ N → r ‘ n = extendedNonnegativeRealAdd (p ‘ n) (q ‘ n)) (by definability)
    · intro _
      rw [hp.2.2.1, hq.2.2.1, hr.2.2.1,
        extendedNonnegativeRealAdd_zero_right zero_mem_extendedNonnegativeReals]
    · intro n hn ih hSub
      have hnN : n ∈ N := hSub n (mem_succ_self n)
      have hnSub : n ⊆ N := fun x hx ↦ hSub x (mem_succ_iff.mpr (Or.inr hx))
      rw [hr.2.2.2 n hn, hp.2.2.2 n hn, hq.2.2.2 n hn, ih hnSub, hTerms n hnN]
      exact extendedNonnegativeRealAdd_shuffle
        (range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hn))
        (range_subset_of_mem_function hq.2.1 _ (value_mem_range hq.2.1 hn))
        (range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hn))
        (range_subset_of_mem_function hq.1 _ (value_mem_range hq.1 hn))
  exact h N hN (subset_refl N)

/-- Componentwise addition admits an internal sequence and compatible
running sums without selecting infinitely many witnesses. -/
theorem exists_extendedSumSequence {a b p q : V}
    (hp : IsExtendedNonnegativePartialSumSequence a p)
    (hq : IsExtendedNonnegativePartialSumSequence b q) :
    ∃ c r, IsExtendedNonnegativePartialSumSequence c r ∧
      (∀ n ∈ (ω : V), c ‘ n = extendedNonnegativeRealAdd (a ‘ n) (b ‘ n)) ∧
      ∀ n ∈ (ω : V), r ‘ n = extendedNonnegativeRealAdd (p ‘ n) (q ‘ n) := by
  obtain ⟨c, hc, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) extendedNonnegativeReals
    (fun n ↦ extendedNonnegativeRealAdd (a ‘ n) (b ‘ n)) (by definability)
    (fun n hn ↦ extendedNonnegativeRealAdd_mem
      (range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hn))
      (range_subset_of_mem_function hq.1 _ (value_mem_range hq.1 hn)))
  have hVal : ∀ n ∈ (ω : V), c ‘ n = extendedNonnegativeRealAdd (a ‘ n) (b ‘ n) :=
    fun n hn ↦ value_eq_of_kpair_mem hc ((hGraph n hn _).mpr rfl)
  obtain ⟨r, hr⟩ := exists_extendedNonnegativePartialSumSequence hc
  exact ⟨c, r, hr, hVal, fun n hn ↦ hp.prefix_add hq hr hn
    (fun i hi ↦ hVal i (IsOrdinal.ω.transitive _ hn _ hi))⟩

end LO.FirstOrder.SetTheory
