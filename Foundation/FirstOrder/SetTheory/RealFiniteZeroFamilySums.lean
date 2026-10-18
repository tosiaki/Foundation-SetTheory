module

public import Foundation.FirstOrder.SetTheory.FiniteZeroFamilySums
public import Foundation.FirstOrder.SetTheory.RealFiniteSumTelescoping

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Only the finite prefix must be nonnegative. Padding the tail with zero
allows the indexed-sum bridge to ignore every unused value of the sequence. -/
theorem real_finite_zero_family_indexed_sum {b p D Y N μ : V}
    (hp : IsRealPartialSumSequence b p) (hD : D ∈ Y ^ (ω : V)) (hN : N ∈ (ω : V))
    (hNonneg : ∀ i ∈ N, realLE realZero (b ‘ i))
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ (D “ N))
    (hTerms : ∀ i ∈ N, b ‘ i = μ ‘ (D ‘ i))
    (hColl : ∀ i ∈ N, ∀ j ∈ N, D ‘ i = D ‘ j →
      i = j ∨ b ‘ i = realZero ∨ b ‘ j = realZero) :
    HasIndexedExtendedSum μ (D “ N) (p ‘ N) := by
  classical
  let F := fun i : V ↦ if i ∈ N then b ‘ i else realZero
  have hF : ℒₛₑₜ-function₁[V] F := by
    have hd : ℒₛₑₜ-relation[V] (fun z i ↦
      (i ∈ N ∧ z = b ‘ i) ∨ (i ∉ N ∧ z = realZero)) := by unfold realZero; definability
    apply hd.of_iff
    intro v
    change v 0 = F (v 1) ↔ _
    dsimp [F]
    split <;> simp_all
  obtain ⟨a, ha, hag⟩ := graph_exists_mem_function_of_definableFunction ω reals F hF (by
    intro i hi
    dsimp [F]
    split
    · exact range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hi)
    · exact realZero_mem_reals)
  have hav : ∀ i ∈ (ω : V), a ‘ i = F i := fun i hi ↦
    value_eq_of_kpair_mem ha ((hag i hi _).mpr rfl)
  have hPrefix : ∀ i ∈ N, a ‘ i = b ‘ i := by
    intro i hi
    rw [hav i (IsOrdinal.ω.transitive _ hN _ hi)]
    simp only [F, if_pos hi]
  have haNonneg : ∀ i ∈ (ω : V), realLE realZero (a ‘ i) := by
    intro i hi
    rw [hav i hi]
    dsimp [F]
    split
    · next hiN => exact hNonneg i hiN
    · exact realLE_refl realZero_mem_reals
  obtain ⟨q, hq⟩ := exists_realPartialSumSequence ha
  have hEq : q ‘ N = p ‘ N := hq.prefix_of_zero_increments hp.2.1 hN hp.2.2.1 (by
    intro i hi
    rw [hPrefix i hi]
    exact hp.2.2.2 i (IsOrdinal.ω.transitive _ hN _ hi))
  rw [← hEq]
  refine finite_zero_family_indexed_sum (hq.to_extended_partial haNonneg) hD hN hμ
    (fun i hi ↦ (hPrefix i hi).trans (hTerms i hi)) ?_
  intro i hi j hj he
  simpa only [hPrefix i hi, hPrefix j hj] using hColl i hi j hj he

end LO.FirstOrder.SetTheory
