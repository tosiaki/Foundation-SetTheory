module

public import Foundation.FirstOrder.SetTheory.BooleanStableSaturation
public import Foundation.FirstOrder.SetTheory.CardinalExponentiation

@[expose] public section

namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

namespace IsBooleanAlgebraOn
variable {B j m c z o p q : V} (h : IsBooleanAlgebraOn B j m c z o)
include h

/-- Splitting an interval embeds it into the product of its two pieces. -/
theorem interval_cardLE_split (hp : p ∈ B) (hq : q ∈ B) :
    booleanInterval B m p ≤#
      booleanInterval B m q ×ˢ booleanInterval B m (booleanDifference m c p q) := by
  let F : V → V := fun x ↦ ⟨m ‘ ⟨x, q⟩ₖ, booleanDifference m c x q⟩ₖ
  have hv : ∀ x ∈ B,
      j ‘ ⟨m ‘ ⟨x, q⟩ₖ, booleanDifference m c x q⟩ₖ = x := by
    intro x hx
    unfold booleanDifference
    rw [← h.meet_distrib hx hq (h.compl_mem hq), h.join_compl hq, h.meet_one hx]
  have hMap : ∀ x ∈ booleanInterval B m p,
      F x ∈ booleanInterval B m q ×ˢ booleanInterval B m (booleanDifference m c p q) := by
    intro x hx
    obtain ⟨hxB, hxp⟩ := (h.mem_interval_iff_le hp).mp hx
    apply kpair_mem_iff.mpr
    refine ⟨(h.mem_interval_iff_le hq).mpr
      ⟨h.meet_mem hxB hq, h.meet_le_right hxB hq⟩, ?_⟩
    apply (h.mem_interval_iff_le (h.difference_mem hp hq)).mpr
    refine ⟨h.difference_mem hxB hq, ?_⟩
    letI := h.carrierAlgebra
    change (⟨x, hxB⟩ : {a : V // a ∈ B}) ⊓ (⟨q, hq⟩ : {a : V // a ∈ B})ᶜ ≤
      (⟨p, hp⟩ : {a : V // a ∈ B}) ⊓ (⟨q, hq⟩ : {a : V // a ∈ B})ᶜ
    exact inf_le_inf_right _ (show (⟨x, hxB⟩ : {a : V // a ∈ B}) ≤ ⟨p, hp⟩ from hxp)
  obtain ⟨f, hf, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    (booleanInterval B m p)
    (booleanInterval B m q ×ˢ booleanInterval B m (booleanDifference m c p q)) F
    (by dsimp [F, booleanDifference]; definability) hMap
  refine ⟨f, hf, ?_⟩
  intro x y a hxa hya
  have hx := (mem_of_mem_functions hf hxa).1
  have hy := (mem_of_mem_functions hf hya).1
  have he : F x = F y := ((hGraph x hx a).mp hxa).symm.trans ((hGraph y hy a).mp hya)
  obtain ⟨hL, hR⟩ := kpair_inj he
  have hxB := (mem_booleanInterval.mp hx).1
  have hyB := (mem_booleanInterval.mp hy).1
  calc
    x = j ‘ ⟨m ‘ ⟨x, q⟩ₖ, booleanDifference m c x q⟩ₖ := (hv x hxB).symm
    _ = j ‘ ⟨m ‘ ⟨y, q⟩ₖ, booleanDifference m c y q⟩ₖ := by rw [hL, hR]
    _ = y := hv y hyB

theorem infinite_interval_nonzero (hp : p ∈ B) (hInf : ¬ IsFinite (booleanInterval B m p)) :
    p ≠ z := by
  intro he
  apply hInf
  rw [he, h.interval_zero]
  exact IsFinite.singleton z

/-- An infinite interval has a proper infinite subinterval. If one side
of a nontrivial split is finite, the other must be infinite. -/
theorem infinite_interval_has_smaller (hp : p ∈ B) (hInf : ¬ IsFinite (booleanInterval B m p)) :
    ∃ q ∈ booleanInterval B m p, q ≠ p ∧ ¬ IsFinite (booleanInterval B m q) := by
  have hpz := h.infinite_interval_nonzero hp hInf
  have hNotAtom : ¬ IsBooleanAtom B m z p := by
    intro ha
    apply hInf
    rw [(h.atom_iff_interval_eq_pair hp hpz).mp ha]
    have hFin := (IsFinite.singleton z).union (IsFinite.singleton p)
    simpa using hFin
  have hSplit : ∃ q ∈ booleanInterval B m p, q ≠ z ∧ q ≠ p := by
    by_contra hn
    apply hNotAtom
    refine ⟨hp, hpz, ?_⟩
    intro q hq
    by_cases hqz : q = z
    · exact Or.inl hqz
    · exact Or.inr (by by_contra hqp; exact hn ⟨q, hq, hqz, hqp⟩)
  obtain ⟨q, hq, hqz, hqp⟩ := hSplit
  by_cases hqFin : IsFinite (booleanInterval B m q)
  · have hqB := (mem_booleanInterval.mp hq).1
    let d := booleanDifference m c p q
    have hdI : d ∈ booleanInterval B m p := h.interval_relativeComplement_mem hp hq
    have hdNe : d ≠ p := by
      intro he
      have hdp : m ‘ ⟨d, q⟩ₖ = z := by
        unfold d booleanDifference
        rw [h.meet_assoc hp (h.compl_mem hqB) hqB,
          h.meet_comm (h.compl_mem hqB) hqB, h.meet_compl hqB, h.meet_zero hp]
      rw [he, h.meet_comm hp hqB, (mem_booleanInterval.mp hq).2] at hdp
      exact hqz hdp
    refine ⟨d, hdI, hdNe, ?_⟩
    intro hdFin
    exact hInf ((hqFin.prod hdFin).of_cardLE (h.interval_cardLE_split hp hqB))
  · exact ⟨q, hq, hqp, hqFin⟩

end IsBooleanAlgebraOn

/-- The possible next steps when refining an infinite interval. -/
noncomputable def infiniteBooleanSubintervals (B m p : V) : V :=
  sep (booleanInterval B m p)
    (fun q ↦ q ≠ p ∧ ¬ IsFinite (booleanInterval B m q)) (by definability)

@[simp] theorem mem_infiniteBooleanSubintervals {B m p q : V} :
    q ∈ infiniteBooleanSubintervals B m p ↔
      q ∈ booleanInterval B m p ∧ q ≠ p ∧ ¬ IsFinite (booleanInterval B m q) := mem_sep_iff

instance infiniteBooleanSubintervals.definable : ℒₛₑₜ-function₃[V] infiniteBooleanSubintervals := by
  have hd : ℒₛₑₜ-relation₄[V] (fun S B m p : V ↦ ∀ q,
      q ∈ S ↔ q ∈ booleanInterval B m p ∧ q ≠ p ∧ ¬ IsFinite (booleanInterval B m q)) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = infiniteBooleanSubintervals (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_infiniteBooleanSubintervals]

private theorem infiniteDescendingInvariant_definable (T : V → V)
    (hT : ℒₛₑₜ-function₁[V] T) (B m c z : V) :
    ℒₛₑₜ-predicate[V] (fun n ↦ T n ∈ B ∧ ¬ IsFinite (booleanInterval B m (T n)) ∧
      ∀ i ∈ n, ⟨T n, T i⟩ₖ ∈ booleanOrder B m c z ∧ T n ≠ T i) := by
  letI := hT
  unfold booleanOrder booleanDifference
  definability

/-- AC supplies one selector on subsets of the carrier. The resulting
omega-sequence is then built by internal recursion and Replacement. -/
theorem IsBooleanAlgebraOn.exists_infinite_descending_sequence
    {B j m c z o : V} (h : IsBooleanAlgebraOn B j m c z o)
    (hAC : HasChoice V) (hInf : ¬ IsFinite B) :
    ∃ f : V, IsStrictlyDescendingBooleanSequence f (ω : V) B m c z := by
  obtain ⟨s, _, hSelect⟩ := hAC.exists_power_choiceFunction B
  let F : V → V := fun p ↦ s ‘ (infiniteBooleanSubintervals B m p)
  have hF : ℒₛₑₜ-function₁[V] F := by dsimp [F]; definability
  have hStep : ∀ p ∈ B, ¬ IsFinite (booleanInterval B m p) →
      F p ∈ booleanInterval B m p ∧ F p ≠ p ∧ ¬ IsFinite (booleanInterval B m (F p)) := by
    intro p hp hIp
    apply mem_infiniteBooleanSubintervals.mp
    apply hSelect
    · intro q hq
      exact (mem_booleanInterval.mp (mem_infiniteBooleanSubintervals.mp hq).1).1
    · obtain ⟨q, hq, hqp, hIq⟩ := h.infinite_interval_has_smaller hp hIp
      exact ⟨q, mem_infiniteBooleanSubintervals.mpr ⟨hq, hqp, hIq⟩⟩
  let T : V → V := IsOrdinal.transfiniteRecursionValueFn (IsOrdinal.SuccLimitRecursionStep o F)
  have hT : ℒₛₑₜ-function₁[V] T := IsOrdinal.transfiniteRecursionValueFn_definable _
    (IsOrdinal.succLimitRecursionStep_definable o F hF)
  letI : ℒₛₑₜ-function₁[V] T := hT
  have hZero : T 0 = o := IsOrdinal.succLimitRecursionStep_zero_transfiniteRecursionValueFn o F hF
  have hSucc : ∀ n ∈ (ω : V), T (succ n) = F (T n) := fun n hn ↦
    IsOrdinal.succLimitRecursionStep_successor_transfiniteRecursionValueFn o F hF (IsOrdinal.of_mem hn)
  let P : V → Prop := fun n ↦ T n ∈ B ∧ ¬ IsFinite (booleanInterval B m (T n)) ∧
    ∀ i ∈ n, ⟨T n, T i⟩ₖ ∈ booleanOrder B m c z ∧ T n ≠ T i
  have hP : ℒₛₑₜ-predicate[V] P := infiniteDescendingInvariant_definable T hT B m c z
  have hAll : ∀ n ∈ (ω : V), P n := by
    apply naturalNumber_induction P hP
    · refine ⟨hZero ▸ h.one_mem, ?_, ?_⟩
      · simpa only [hZero, h.interval_one] using hInf
      · intro i hi
        exact (not_mem_empty (by simpa only [zero_def] using hi)).elim
    · intro n hn ih
      have hs := hStep (T n) ih.1 ih.2.1
      have hNewB := (mem_booleanInterval.mp hs.1).1
      have hLe := ((h.mem_interval_iff_le ih.1).mp hs.1).2
      refine ⟨(hSucc n hn) ▸ hNewB, ?_, ?_⟩
      · simpa only [hSucc n hn] using hs.2.2
      · intro i hi
        rw [hSucc n hn]
        rcases mem_succ_iff.mp hi with rfl | hin
        · exact ⟨hLe, hs.2.1⟩
        · obtain ⟨hOld, _⟩ := ih.2.2 i hin
          have hiB := (mem_booleanOrder.mp hOld).2.1
          refine ⟨h.order_trans hNewB ih.1 hiB hLe hOld, ?_⟩
          intro he
          have hBack : ⟨T n, F (T n)⟩ₖ ∈ booleanOrder B m c z := by simpa only [he] using hOld
          exact hs.2.1 (h.order_antisymm hNewB ih.1 hLe hBack)
  obtain ⟨f, hf, hGraph⟩ := graph_exists_mem_function_of_definableFunction (ω : V) B T hT
    (fun n hn ↦ (hAll n hn).1)
  have hv : ∀ n ∈ (ω : V), f ‘ n = T n := fun n hn ↦
    value_eq_of_kpair_mem hf ((hGraph n hn _).mpr rfl)
  refine ⟨f, hf, ?_⟩
  intro i hi n hn hin
  rw [hv i hi, hv n hn]
  exact (hAll n hn).2.2 i hin

theorem IsBooleanAlgebraOn.exists_countably_infinite_antichain
    {B j m c z o : V} (h : IsBooleanAlgebraOn B j m c z o)
    (hAC : HasChoice V) (hInf : ¬ IsFinite B) :
    ∃ H : V, IsBooleanAntichainOn H B m z ∧ H ≋ (ω : V) := by
  obtain ⟨f, hf⟩ := h.exists_infinite_descending_sequence hAC hInf
  exact h.descending_sequence_antichain
    (isLimitOrdinal_of_isCardinal_of_ω_subset isCardinal_ω (subset_refl (ω : V))) hf

/-- Every infinite complete Boolean algebra has saturation greater than
omega. Completeness is only used to turn its antichain into a partition. -/
theorem IsCompleteBooleanAlgebraOn.omega_mem_saturation
    {B j m c z o : V} (h : IsCompleteBooleanAlgebraOn B j m c z o)
    (hAC : HasChoice V) (hInf : ¬ IsFinite B) :
    (ω : V) ∈ booleanSaturation B m c z o := by
  obtain ⟨H, hH, he⟩ := h.1.exists_countably_infinite_antichain hAC hInf
  letI : IsOrdinal (booleanSaturation B m c z o) := (booleanSaturation_isCardinal B m c z o).1
  rcases IsOrdinal.subset_iff.mp (omega_subset_booleanSaturation B m c z o) with hEq | hMem
  · exact (h.saturation_not_cardLE_antichain hH (hEq ▸ he.ge)).elim
  · exact hMem

end LO.FirstOrder.SetTheory
