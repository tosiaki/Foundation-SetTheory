module

public import Foundation.FirstOrder.SetTheory.RealPartialSums
public import Foundation.FirstOrder.SetTheory.CountablePowerChoice
public import Foundation.FirstOrder.SetTheory.ExtendedRealSeriesCompatibility

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Strictly positive summable errors below any positive budget. Increasing
partial sums below a fixed smaller real avoid a separate geometric-series API. -/
theorem exists_positive_summable_budget_zf {b : V}
    (hb : realLT realZero b) :
    ∃ a ∈ (reals : V) ^ (ω : V), ∃ s,
      HasNonnegativeRealSum a s ∧ realLT s b ∧
      ∀ n ∈ (ω : V), realLT realZero (a ‘ n) := by
  obtain ⟨q, _, h0r, hrb⟩ := exists_rational_between_reals hb
  let r := realOfRational q
  obtain ⟨g, hg, hgg⟩ := graph_exists_mem_function_of_definableFunction
    (rationals : V) reals realOfRational (by infer_instance)
    (fun _ hx ↦ realOfRational_mem_reals hx)
  let Q := range g
  have hQ : Q ≤# (ω : V) :=
    range_cardLE_omega_of_mem_function_of_cardLE_omega rationals_cardEQ_omega.le hg
  let C : V → V := fun x ↦ {y ∈ Q; realLT x y ∧ realLT y r}
  letI hCd : ℒₛₑₜ-function₁[V] C := by
    have hd : ℒₛₑₜ-relation[V] (fun A x ↦ ∀ y, y ∈ A ↔ y ∈ Q ∧ realLT x y ∧ realLT y r) := by definability
    apply hd.of_iff
    intro v
    change v 0 = C (v 1) ↔ _
    simp only [C, mem_ext_iff, mem_sep_iff]
  obtain ⟨c, _, hc⟩ := exists_countablePowerChoice hQ
  let F : V → V := fun x ↦ c ‘ (C x)
  have hFd : ℒₛₑₜ-function₁[V] F := by dsimp [F]; definability
  have hstep {x : V} (hx : realLT x r) : realLT x (F x) ∧ realLT (F x) r := by
    have hne : IsNonempty (C x) := by
      obtain ⟨t, ht, hxt, htr⟩ := exists_rational_between_reals hx
      have hgv : g ‘ t = realOfRational t :=
        value_eq_of_kpair_mem hg ((hgg t ht _).mpr rfl)
      have htQ : realOfRational t ∈ Q := by
        rw [← hgv]
        exact value_mem_range hg ht
      exact ⟨realOfRational t, mem_sep_iff.mpr ⟨htQ, hxt, htr⟩⟩
    exact (mem_sep_iff.mp (hc (C x) (fun _ hy ↦ (mem_sep_iff.mp hy).1) hne)).2
  let S := IsOrdinal.SuccLimitRecursionStep (realZero : V) F
  have hSd : ℒₛₑₜ-function₁[V] S := IsOrdinal.succLimitRecursionStep_definable _ F hFd
  let T := IsOrdinal.transfiniteRecursionValueFn S
  letI hTd : ℒₛₑₜ-function₁[V] T := IsOrdinal.transfiniteRecursionValueFn_definable S hSd
  have h0 : T 0 = realZero := IsOrdinal.succLimitRecursionStep_zero_transfiniteRecursionValueFn _ F hFd
  have hsucc (n : V) (hn : n ∈ (ω : V)) : T (succ n) = F (T n) :=
    IsOrdinal.succLimitRecursionStep_successor_transfiniteRecursionValueFn _ F hFd (IsOrdinal.nat hn)
  have hTr : ∀ n ∈ (ω : V), realLT (T n) r := by
    apply naturalNumber_induction (fun n ↦ realLT (T n) r) (by definability)
    · rw [h0]; exact h0r
    · intro n hn ih
      rw [hsucc n hn]
      exact (hstep ih).2
  obtain ⟨p, hp, hpg⟩ := graph_exists_mem_function_of_definableFunction (ω : V) reals T
    (by infer_instance) (fun n hn ↦ (hTr n hn).1)
  have hpv (n : V) (hn : n ∈ (ω : V)) : p ‘ n = T n :=
    value_eq_of_kpair_mem hp ((hpg n hn _).mpr rfl)
  have hpR (n : V) (hn : n ∈ (ω : V)) : p ‘ n ∈ (reals : V) :=
    range_subset_of_mem_function hp _ (value_mem_range hp hn)
  obtain ⟨a, ha, hag⟩ := graph_exists_mem_function_of_definableFunction (ω : V) reals
    (fun n ↦ realAdd (p ‘ (succ n)) (realNeg (p ‘ n))) (by definability) (by
      intro n hn
      exact realAdd_mem_reals (hpR _ (ω_succ_closed hn)) (realNeg_mem_reals (hpR n hn)))
  have hav (n : V) (hn : n ∈ (ω : V)) :
      a ‘ n = realAdd (p ‘ (succ n)) (realNeg (p ‘ n)) :=
    value_eq_of_kpair_mem ha ((hag n hn _).mpr rfl)
  have hpos : ∀ n ∈ (ω : V), realLT realZero (a ‘ n) := by
    intro n hn
    rw [hav n hn]
    apply (realLT_iff_realZero_LT_add_neg (hpR n hn) (hpR _ (ω_succ_closed hn))).mp
    rw [hpv n hn, hpv _ (ω_succ_closed hn), hsucc n hn]
    exact (hstep (hTr n hn)).1
  have hpart : IsRealPartialSumSequence a p := by
    refine ⟨ha, hp, (hpv 0 zero_mem_ω).trans h0, ?_⟩
    intro n hn
    rw [hav n hn, realAdd_comm (hpR n hn)
      (realAdd_mem_reals (hpR _ (ω_succ_closed hn)) (realNeg_mem_reals (hpR n hn))),
      realAdd_assoc (hpR _ (ω_succ_closed hn)) (realNeg_mem_reals (hpR n hn)) (hpR n hn),
      realAdd_left_neg (hpR n hn), realAdd_zero_right (hpR _ (ω_succ_closed hn))]
  have hub : IsUpperBound (range p) r := by
    refine ⟨h0r.2.1, ?_⟩
    intro z hz
    obtain ⟨n, hnz⟩ := mem_range_iff.mp hz
    have hn := (mem_of_mem_functions hp hnz).1
    rw [← value_eq_of_kpair_mem hp hnz, hpv n hn]
    exact realLE_of_realLT (hTr n hn)
  obtain ⟨s, hs⟩ := exists_nonnegativeRealSum_of_bounded hpart
    (fun n hn ↦ realLE_of_realLT (hpos n hn)) ⟨r, hub⟩
  have hsr : realLE s r := by
    obtain ⟨p', hp', hlub⟩ := hs.2
    have he := hp'.unique hpart
    rw [he] at hlub
    exact hlub.2 r hub
  exact ⟨a, ha, s, hs, realLT_of_realLE_of_realLT hsr hrb, hpos⟩

/-- The same choice-free budgets in the extended nonnegative series API. -/
theorem exists_positive_extendedSummable_budget_zf {b : V}
    (hb : realLT realZero b) :
    ∃ a ∈ (extendedNonnegativeReals : V) ^ (ω : V), ∃ s,
      HasExtendedNonnegativeSum a s ∧ realLT s b ∧
      ∀ n ∈ (ω : V), realLT realZero (a ‘ n) := by
  obtain ⟨a, ha, s, hs, hsb, hpos⟩ := exists_positive_summable_budget_zf hb
  exact ⟨a, mem_extendedSequence_of_nonnegative ha
    (fun n hn ↦ realLE_of_realLT (hpos n hn)), s, hs.to_extended, hsb, hpos⟩

end LO.FirstOrder.SetTheory
