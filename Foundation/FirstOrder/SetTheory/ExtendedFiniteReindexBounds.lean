module

public import Foundation.FirstOrder.SetTheory.ExtendedFiniteSumDeletion
public import Foundation.FirstOrder.SetTheory.FinitePairPrefixBounds

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A finite sum dominated by selected prefix terms is bounded by the
prefix sum. Repeated indices are allowed only for zero contributions. -/
theorem finite_dominatedReindexedPartialSum_le {a b p q e N K : V}
    (hN : N ∈ (ω : V)) (hK : K ∈ (ω : V))
    (hp : IsExtendedNonnegativePartialSumSequence b p)
    (hq : IsExtendedNonnegativePartialSumSequence a q)
    (he : e ∈ (ω : V) ^ (ω : V))
    (hBound : ∀ i ∈ N, e ‘ i ∈ K)
    (hInj : ∀ i ∈ N, ∀ j ∈ N, e ‘ i = e ‘ j → i = j ∨ b ‘ i = realZero ∨ b ‘ j = realZero)
    (hTerms : ∀ i ∈ N, extendedNonnegativeRealLE (b ‘ i) (a ‘ (e ‘ i))) :
    extendedNonnegativeRealLE (p ‘ N) (q ‘ K) := by
  classical
  let R : V → V → V → V → Prop := fun e b n K ↦
    (∀ i ∈ n, e ‘ i ∈ K) ∧
      (∀ i ∈ n, ∀ j ∈ n, e ‘ i = e ‘ j → i = j ∨ b ‘ i = realZero ∨ b ‘ j = realZero)
  let S : V → V → V → V → Prop := fun a b e n ↦
    ∀ i ∈ n, extendedNonnegativeRealLE (b ‘ i) (a ‘ (e ‘ i))
  have hR : ℒₛₑₜ-relation₄[V] R := by dsimp [R]; unfold realZero; definability
  have hS : ℒₛₑₜ-relation₄[V] S := by dsimp [S]; definability
  letI := hR
  letI := hS
  letI : ℒₛₑₜ-relation[V] (fun x y : V ↦ x ∈ y) := by definability
  let P : V → Prop := fun n ↦ ∀ (a b p q e K : V), K ∈ (ω : V) →
    IsExtendedNonnegativePartialSumSequence b p →
    IsExtendedNonnegativePartialSumSequence a q → e ∈ (ω : V) ^ (ω : V) →
    R e b n K → S a b e n → extendedNonnegativeRealLE (p ‘ n) (q ‘ K)
  have hP : ℒₛₑₜ-predicate[V] P := by
    unfold P
    apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.imp
      (Language.DefinableRel.comp (P := fun x y : V ↦ x ∈ y) (.projection _) (.const (ω : V)))
    apply Language.Definable.imp
      (Language.DefinableRel.comp (P := IsExtendedNonnegativePartialSumSequence) (.projection _) (.projection _))
    apply Language.Definable.imp
      (Language.DefinableRel.comp (P := IsExtendedNonnegativePartialSumSequence) (.projection _) (.projection _))
    apply Language.Definable.imp
      (Language.DefinableRel.comp (P := fun x y : V ↦ x ∈ y) (.projection _)
        (.const ((ω : V) ^ (ω : V))))
    apply Language.Definable.imp
      (Language.DefinableRel₄.comp (P := R) (.projection _) (.projection _) (.projection _) (.projection _))
    apply Language.Definable.imp
      (Language.DefinableRel₄.comp (P := S) (.projection _) (.projection _) (.projection _) (.projection _))
    exact Language.DefinableRel.comp (P := extendedNonnegativeRealLE)
      (Language.DefinableFunction₂.comp (F := value) (.projection _) (.projection _))
      (Language.DefinableFunction₂.comp (F := value) (.projection _) (.projection _))
  have hAll : ∀ n ∈ (ω : V), P n := by
    apply naturalNumber_induction P hP
    · intro a b p q e K hK hp hq he hIndices hTerms
      rw [hp.2.2.1]
      exact zero_extendedNonnegativeRealLE
        (range_subset_of_mem_function hq.2.1 _ (value_mem_range hq.2.1 hK))
    · intro n hn ih a b p q e K hK hp hq he hIndices hTerms
      obtain ⟨hBound, hInj⟩ := hIndices
      have hen := range_subset_of_mem_function he _ (value_mem_range he hn)
      obtain ⟨a', q', hq', hZero, hOther, hDelete⟩ := exists_deletedTermSequence hq hen
      have hnS : n ∈ succ n := mem_succ_self n
      have hEmbed : ∀ i ∈ n, i ∈ succ n := fun i hi ↦ mem_succ_iff.mpr (Or.inr hi)
      by_cases hbnZero : b ‘ n = realZero
      · rw [hp.2.2.2 n hn, hbnZero, extendedNonnegativeRealAdd_zero_right
          (range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hn))]
        exact ih a b p q e K hK hp hq he
          ⟨fun i hi ↦ hBound i (hEmbed i hi),
            fun i hi j hj ↦ hInj i (hEmbed i hi) j (hEmbed j hj)⟩
          (fun i hi ↦ hTerms i (hEmbed i hi))
      have hSmall : extendedNonnegativeRealLE (p ‘ n) (q' ‘ K) := by
        apply ih a' b p q' e K hK hp hq' he
        · exact ⟨fun i hi ↦ hBound i (hEmbed i hi),
            fun i hi j hj ↦ hInj i (hEmbed i hi) j (hEmbed j hj)⟩
        · intro i hi
          have hei := range_subset_of_mem_function he _
            (value_mem_range he (IsOrdinal.ω.transitive _ hn _ hi))
          by_cases hEq : e ‘ i = e ‘ n
          · rcases hInj i (hEmbed i hi) n hnS hEq with hin | hz | hz
            · exact (mem_irrefl n (hin ▸ hi)).elim
            · rw [hz, hEq, hZero]
              exact extendedNonnegativeRealLE_refl zero_mem_extendedNonnegativeReals
            · exact (hbnZero hz).elim
          · rw [hOther (e ‘ i) hei hEq]
            exact hTerms i (hEmbed i hi)
      rw [hp.2.2.2 n hn]
      have hbn := range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hn)
      have hqK := range_subset_of_mem_function hq'.2.1 _ (value_mem_range hq'.2.1 hK)
      have hAdd := extendedNonnegativeRealLE_trans
        (extendedNonnegativeRealLE_add_right hSmall hbn)
        (extendedNonnegativeRealLE_add_left hqK (hTerms n hnS))
      rw [← hDelete K hK (hBound n hnS)] at hAdd
      exact hAdd
  exact hAll N hN a b p q e K hK hp hq he ⟨hBound, hInj⟩ hTerms

/-- The injective, exact-term version of the general dominated bound. -/
theorem finite_reindexedPartialSum_le {a b p q e N K : V}
    (hN : N ∈ (ω : V)) (hK : K ∈ (ω : V))
    (hp : IsExtendedNonnegativePartialSumSequence b p)
    (hq : IsExtendedNonnegativePartialSumSequence a q)
    (he : e ∈ (ω : V) ^ (ω : V)) (hBound : ∀ i ∈ N, e ‘ i ∈ K)
    (hInj : ∀ i ∈ N, ∀ j ∈ N, e ‘ i = e ‘ j → i = j)
    (hTerms : ∀ i ∈ N, b ‘ i = a ‘ (e ‘ i)) :
    extendedNonnegativeRealLE (p ‘ N) (q ‘ K) := by
  apply finite_dominatedReindexedPartialSum_le hN hK hp hq he hBound
    (fun i hi j hj hEq ↦ Or.inl (hInj i hi j hj hEq))
  intro i hi
  rw [hTerms i hi]
  exact extendedNonnegativeRealLE_refl
    (range_subset_of_mem_function hq.1 _ (value_mem_range hq.1
      (range_subset_of_mem_function he _ (value_mem_range he (IsOrdinal.ω.transitive _ hN _ hi)))))

/-- Zero-padded selections of distinct contributing terms are bounded
by the source series, without requiring increasing selected indices. -/
theorem HasExtendedNonnegativeSum.le_of_zeroPadded_reindexing {a b s t e : V}
    (hs : HasExtendedNonnegativeSum b s) (ht : HasExtendedNonnegativeSum a t)
    (he : e ∈ (ω : V) ^ (ω : V))
    (hInj : ∀ i ∈ (ω : V), ∀ j ∈ (ω : V),
      e ‘ i = e ‘ j → i = j ∨ b ‘ i = realZero ∨ b ‘ j = realZero)
    (hTerms : ∀ i ∈ (ω : V), extendedNonnegativeRealLE (b ‘ i) (a ‘ (e ‘ i))) :
    extendedNonnegativeRealLE s t := by
  obtain ⟨p, hp, hS⟩ := hs
  obtain ⟨q, hq, hT⟩ := ht
  apply hS.2
  refine ⟨hT.1.1, ?_⟩
  intro x hx
  obtain ⟨n, hnx⟩ := mem_range_iff.mp hx
  have hn := (mem_of_mem_functions hp.2.1 hnx).1
  obtain ⟨K, hK, hBound⟩ := finite_prefix_bounded he n hn
  rw [← value_eq_of_kpair_mem hp.2.1 hnx]
  exact extendedNonnegativeRealLE_trans
    (finite_dominatedReindexedPartialSum_le hn hK hp hq he hBound
      (fun i hi j hj ↦ hInj i (IsOrdinal.ω.transitive _ hn _ hi)
        j (IsOrdinal.ω.transitive _ hn _ hj))
      (fun i hi ↦ hTerms i (IsOrdinal.ω.transitive _ hn _ hi)))
    (hT.1.2 _ (value_mem_range hq.2.1 hK))

end LO.FirstOrder.SetTheory
