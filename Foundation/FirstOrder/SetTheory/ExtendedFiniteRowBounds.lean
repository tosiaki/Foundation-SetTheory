module

public import Foundation.FirstOrder.SetTheory.ExtendedFlattenedRowBounds
public import Foundation.FirstOrder.SetTheory.ExtendedSeriesAdditionBounds
public import Foundation.FirstOrder.SetTheory.ExtendedOneTermSeries

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem exists_zeroMaskedSeries {b : V}
    (hb : b ∈ (extendedNonnegativeReals : V) ^ (ω : V))
    (R : V → Prop) (hR : ℒₛₑₜ-predicate[V] R) :
    ∃ x s, HasExtendedNonnegativeSum x s ∧
      ∀ j ∈ (ω : V), (R j → x ‘ j = b ‘ j) ∧ (¬ R j → x ‘ j = realZero) := by
  classical
  letI := hR
  let F : V → V := fun j ↦ if R j then b ‘ j else realZero
  have hDef : ℒₛₑₜ-function₁[V] F := by
    have hh : ℒₛₑₜ-relation[V] (fun z j ↦
      (R j ∧ z = b ‘ j) ∨ (¬ R j ∧ z = realZero)) := by unfold realZero; definability
    apply hh.of_iff
    intro v
    change v 0 = F (v 1) ↔ _
    dsimp [F]
    split_ifs <;> simp_all
  obtain ⟨x, hx, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (ω : V) extendedNonnegativeReals F hDef (by
      intro j hj; dsimp [F]; split_ifs
      · exact range_subset_of_mem_function hb _ (value_mem_range hb hj)
      · exact zero_mem_extendedNonnegativeReals)
  obtain ⟨s, hs⟩ := exists_extendedNonnegativeSum hx
  refine ⟨x, s, hs, ?_⟩
  intro j hj
  have hVal := value_eq_of_kpair_mem hx ((hGraph j hj _).mpr rfl)
  constructor
  · intro h; simpa only [F, if_pos h] using hVal
  · intro h; simpa only [F, if_neg h] using hVal

def IsRowPrefixSeries (e b M x : V) : Prop :=
  ∀ j ∈ (ω : V), (kpair.π₁ (e ‘ j) ∈ M → x ‘ j = b ‘ j) ∧
    (kpair.π₁ (e ‘ j) ∉ M → x ‘ j = realZero)

instance IsRowPrefixSeries.definable : ℒₛₑₜ-relation₄[V] IsRowPrefixSeries := by
  unfold IsRowPrefixSeries realZero
  definability

/-- The series supported on the first M rows is bounded by the first M
row costs. This finite grouping bound is independent of the pair enumeration. -/
theorem finiteRowPrefixSum_le {A b e c q : V}
    (hb : b ∈ (extendedNonnegativeReals : V) ^ (ω : V))
    (he : e ∈ ((ω : V) ×ˢ (ω : V)) ^ (ω : V)) (hInj : Injective e)
    (hTerms : ∀ j ∈ (ω : V), b ‘ j =
      (A ‘ (kpair.π₁ (e ‘ j))) ‘ (kpair.π₂ (e ‘ j)))
    (hCosts : ∀ i ∈ (ω : V), HasExtendedNonnegativeSum (A ‘ i) (c ‘ i))
    (hq : IsExtendedNonnegativePartialSumSequence c q) :
    ∀ M ∈ (ω : V), ∀ x s, HasExtendedNonnegativeSum x s →
      IsRowPrefixSeries e b M x → extendedNonnegativeRealLE s (q ‘ M) := by
  classical
  let P : V → Prop := fun M ↦ ∀ x s, HasExtendedNonnegativeSum x s →
    IsRowPrefixSeries e b M x → extendedNonnegativeRealLE s (q ‘ M)
  have hP : ℒₛₑₜ-predicate[V] P := by
    unfold P
    apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.imp
      (Language.DefinableRel.comp (P := HasExtendedNonnegativeSum) (.projection _) (.projection _))
    apply Language.Definable.imp
      (Language.DefinableRel₄.comp (P := IsRowPrefixSeries) (.const e) (.const b) (.projection _) (.projection _))
    exact Language.DefinableRel.comp (P := extendedNonnegativeRealLE) (.projection _)
      (Language.DefinableFunction₂.comp (F := value) (.const q) (.projection _))
  apply naturalNumber_induction P hP
  · intro x s hs hMask
    have hZero : ∀ j ∈ (ω : V), x ‘ j = realZero :=
      fun j hj ↦ (hMask j hj).2 (fun h ↦ not_mem_empty h)
    obtain ⟨r, hr, hSup⟩ := hs
    have hs0 : s = realZero := (show HasExtendedNonnegativeSum x s from ⟨r, hr, hSup⟩).unique
      (hasExtendedNonnegativeSum_of_one_term hr.1 zero_mem_extendedNonnegativeReals
        (hZero 0 zero_mem_ω) (fun j hj _ ↦ hZero j hj))
    rw [hs0, hq.2.2.1]
    exact extendedNonnegativeRealLE_refl zero_mem_extendedNonnegativeReals
  · intro M hM ih x s hs hMask
    obtain ⟨y, u, hu, hY⟩ := exists_zeroMaskedSeries hb
      (fun j ↦ kpair.π₁ (e ‘ j) ∈ M) (by definability)
    obtain ⟨z, v, hv, hZ⟩ := exists_zeroMaskedSeries hb
      (fun j ↦ kpair.π₁ (e ‘ j) = M) (by definability)
    have huq : extendedNonnegativeRealLE u (q ‘ M) := ih y u hu hY
    have hvc : extendedNonnegativeRealLE v (c ‘ M) := hv.flattenedRow_le (hCosts M hM) he hInj
      (by intro j hj hRow; rw [(hZ j hj).1 hRow, hTerms j hj, hRow])
      (fun j hj hRow ↦ (hZ j hj).2 hRow)
    have hSplit : ∀ j ∈ (ω : V), x ‘ j = extendedNonnegativeRealAdd (y ‘ j) (z ‘ j) := by
      intro j hj
      have hbj := range_subset_of_mem_function hb _ (value_mem_range hb hj)
      by_cases hOld : kpair.π₁ (e ‘ j) ∈ M
      · have hNe : kpair.π₁ (e ‘ j) ≠ M := fun h ↦ mem_irrefl M (h ▸ hOld)
        rw [(hMask j hj).1 (mem_succ_iff.mpr (Or.inr hOld)), (hY j hj).1 hOld,
          (hZ j hj).2 hNe, extendedNonnegativeRealAdd_zero_right hbj]
      · by_cases hLast : kpair.π₁ (e ‘ j) = M
        · rw [(hMask j hj).1 (mem_succ_iff.mpr (Or.inl hLast)), (hY j hj).2 hOld,
            (hZ j hj).1 hLast, extendedNonnegativeRealAdd_comm zero_mem_extendedNonnegativeReals hbj,
            extendedNonnegativeRealAdd_zero_right hbj]
        · have hOutside : kpair.π₁ (e ‘ j) ∉ succ M := by
            intro h; exact (mem_succ_iff.mp h).elim hLast hOld
          rw [(hMask j hj).2 hOutside, (hY j hj).2 hOld, (hZ j hj).2 hLast,
            extendedNonnegativeRealAdd_zero_right zero_mem_extendedNonnegativeReals]
    have hSum := hu.add_le hv hs hSplit
    rw [hq.2.2.2 M hM]
    exact extendedNonnegativeRealLE_trans hSum (extendedNonnegativeRealLE_trans
      (extendedNonnegativeRealLE_add_right huq hv.mem_extendedNonnegativeReals)
      (extendedNonnegativeRealLE_add_left
        (range_subset_of_mem_function hq.2.1 _ (value_mem_range hq.2.1 hM)) hvc))

/-- Flattening a nonnegative double sequence cannot exceed the sum of
its row costs. Surjectivity of the pair enumeration is not needed. -/
theorem HasExtendedNonnegativeSum.flatten_le {A b e c s t : V}
    (hs : HasExtendedNonnegativeSum b s) (ht : HasExtendedNonnegativeSum c t)
    (he : e ∈ ((ω : V) ×ˢ (ω : V)) ^ (ω : V)) (hInj : Injective e)
    (hTerms : ∀ j ∈ (ω : V), b ‘ j =
      (A ‘ (kpair.π₁ (e ‘ j))) ‘ (kpair.π₂ (e ‘ j)))
    (hCosts : ∀ i ∈ (ω : V), HasExtendedNonnegativeSum (A ‘ i) (c ‘ i)) :
    extendedNonnegativeRealLE s t := by
  obtain ⟨p, hp, hS⟩ := hs
  obtain ⟨q, hq, hT⟩ := ht
  apply hS.2
  refine ⟨hT.1.1, ?_⟩
  intro value hValue
  obtain ⟨n, hnValue⟩ := mem_range_iff.mp hValue
  have hn := (mem_of_mem_functions hp.2.1 hnValue).1
  obtain ⟨M, hM, K, hK, hRectangle⟩ := finite_pair_prefix_in_rectangle he hn
  obtain ⟨x, u, hu, hMask⟩ := exists_zeroMaskedSeries hp.1
    (fun j ↦ kpair.π₁ (e ‘ j) ∈ M) (by definability)
  have huq := finiteRowPrefixSum_le hp.1 he hInj hTerms hCosts hq M hM x u hu hMask
  obtain ⟨r, hr, hU⟩ := hu
  have hEq : p ‘ n = r ‘ n := hp.prefix_eq hr hn (by
    intro j hj
    obtain ⟨i, hi, k, hk, hPair⟩ := mem_prod_iff.mp (hRectangle j hj)
    have hRow : kpair.π₁ (e ‘ j) ∈ M := by
      simpa only [hPair, kpair.π₁_kpair] using hi
    exact ((hMask j (IsOrdinal.ω.transitive _ hn _ hj)).1 hRow).symm)
  rw [← value_eq_of_kpair_mem hp.2.1 hnValue, hEq]
  exact extendedNonnegativeRealLE_trans (hU.1.2 _ (value_mem_range hr.2.1 hn))
    (extendedNonnegativeRealLE_trans huq (hT.1.2 _ (value_mem_range hq.2.1 hM)))

end LO.FirstOrder.SetTheory
