module

public import Foundation.FirstOrder.SetTheory.BooleanOpenDense
public import Foundation.FirstOrder.SetTheory.BooleanAntichain
public import Foundation.FirstOrder.SetTheory.CountableChoiceSelection

@[expose] public section
namespace LO.FirstOrder.SetTheory
open Classical
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

private theorem dense_code_definable (E k R : V) :
    ℒₛₑₜ-relation[V] (fun a n ↦ n ∈ (ω : V) ∧
      ∃ e ∈ E, ⟨e, n⟩ₖ ∈ k ∧ ⟨e, a⟩ₖ ∈ R) := by
  definability

private theorem below_some_definable (H R : V) :
    ℒₛₑₜ-predicate[V] (fun e ↦ ∃ a ∈ H, ⟨e, a⟩ₖ ∈ R) := by
  definability

/-- A countable order-dense set of nonzero elements bounds every antichain.
One injection coding the dense set determines a least-code selector; no
family of choices or internal choice axiom is used. -/
theorem IsBooleanAlgebraOn.antichain_countable_of_countable_dense
    {B j m c z o E H : V} (hB : IsBooleanAlgebraOn B j m c z o)
    (hE : IsDenseBooleanSubset E B m c z) (hCount : E ≤# (ω : V))
    (hH : IsBooleanAntichainOn H B m z) : H ≤# (ω : V) := by
  obtain ⟨k, hk, hInj⟩ := hCount
  let P : V → V → Prop := fun a n ↦ n ∈ (ω : V) ∧
    ∃ e ∈ E, ⟨e, n⟩ₖ ∈ k ∧ ⟨e, a⟩ₖ ∈ booleanOrder B m c z
  letI hP : ℒₛₑₜ-relation[V] P := dense_code_definable E k (booleanOrder B m c z)
  let R : V → V → Prop := fun a n ↦ P a n ∧ ∀ i, P a i → n ⊆ i
  letI hR : ℒₛₑₜ-relation[V] R := by
    dsimp [R]
    apply Language.Definable.and
    · exact hP
    · apply Language.Definable.all
      apply Language.Definable.imp
      · exact hP.retraction ![1, 0]
      · definability
  have hPa (a : V) : ℒₛₑₜ-predicate[V] (P a) :=
    Language.DefinableRel.comp (P := P) (.const a) (.projection 0)
  have hFun : ∀ a ∈ H, ∃! n, R a n := by
    intro a ha
    have haz : a ≠ z := fun he ↦ hH.2.1 (he ▸ ha)
    obtain ⟨e, he, hea⟩ := hE.2.2 a (hH.1 a ha) haz
    obtain ⟨n₀, hn₀, hen₀⟩ := exists_of_mem_function hk e he
    obtain ⟨n, _, hn, hLeast⟩ := exists_least_ordinal_of_exists
      (P a) (hPa a)
      ⟨n₀, IsOrdinal.ω.of_mem hn₀, hn₀, e, he, hen₀, hea⟩
    have hnR : R a n := ⟨hn, fun i hi ↦ hLeast i (IsOrdinal.ω.of_mem hi.1) hi⟩
    refine ⟨n, hnR, ?_⟩
    intro i hi
    exact subset_antisymm (hi.2 n hn) (hnR.2 i hi.1)
  have hPairDef : ℒₛₑₜ-predicate[V] (fun p ↦ R (kpair.π₁ p) (kpair.π₂ p)) :=
    Language.DefinableRel.comp (P := R) (by definability) (by definability)
  let f : V := sep (H ×ˢ (ω : V)) (fun p ↦ R (kpair.π₁ p) (kpair.π₂ p)) hPairDef
  have hPair (a n : V) : ⟨a, n⟩ₖ ∈ f ↔ a ∈ H ∧ R a n := by
    simp only [f, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
    exact ⟨fun hh ↦ ⟨hh.1.1, hh.2⟩,
      fun hh ↦ ⟨⟨hh.1, hh.2.1.1⟩, hh.2⟩⟩
  have hf : f ∈ (ω : V) ^ H := by
    apply mem_function.intro sep_subset
    intro a ha
    obtain ⟨n, hn, hUnique⟩ := hFun a ha
    exact ⟨n, (hPair a n).mpr ⟨ha, hn⟩,
      fun i hi ↦ hUnique i ((hPair a i).mp hi).2⟩
  refine ⟨f, hf, ?_⟩
  intro a b n han hbn
  obtain ⟨ha, hRa⟩ := (hPair a n).mp han
  obtain ⟨hb, hRb⟩ := (hPair b n).mp hbn
  obtain ⟨e, he, hen, hea⟩ := hRa.1.2
  obtain ⟨d, hd, hdn, hdb⟩ := hRb.1.2
  have hed : e = d := hInj e d n hen hdn
  have heb : ⟨e, b⟩ₖ ∈ booleanOrder B m c z := hed.symm ▸ hdb
  by_contra hab
  have hBoth := hB.le_meet (hH.1 a ha) (hH.1 b hb) (hE.1 e he) hea heb
  rw [hH.2.2 a ha b hb hab] at hBoth
  have hez := hB.order_antisymm (hE.1 e he) hB.zero_mem hBoth (hB.zero_le (hE.1 e he))
  exact hE.2.1 (hez ▸ he)

/-- In a sigma-complete Boolean algebra, the dense elements lying below
some member of an arbitrary family already have that family's join.
Their countability replaces any use of maximal antichains or full choice. -/
theorem IsSigmaCompleteBooleanAlgebraOn.exists_join_of_countable_dense
    {B j m c z o E H : V} (hB : IsSigmaCompleteBooleanAlgebraOn B j m c z o)
    (hE : IsDenseBooleanSubset E B m c z) (hCount : E ≤# (ω : V))
    (hHB : H ⊆ B) : ∃ s, IsBooleanJoin B m c z H s := by
  let L : V := sep E (fun e ↦ ∃ a ∈ H, ⟨e, a⟩ₖ ∈ booleanOrder B m c z)
    (below_some_definable H (booleanOrder B m c z))
  have hLB : L ⊆ B := subset_trans sep_subset hE.1
  have hLCount : L ≤# (ω : V) := (cardLE_of_subset (show L ⊆ E from sep_subset)).trans hCount
  obtain ⟨⟨s, hs⟩, _⟩ := hB.2 L hLB hLCount
  refine ⟨s, ⟨⟨hs.1.1, ?_⟩, ?_⟩⟩
  · intro a ha
    by_contra hNot
    have hDiff : booleanDifference m c a s ≠ z :=
      fun he ↦ hNot (mem_booleanOrder.mpr ⟨hHB a ha, hs.1.1, he⟩)
    obtain ⟨e, he, heDiff⟩ := hE.2.2 _ (hB.1.difference_mem (hHB a ha) hs.1.1) hDiff
    have heB := hE.1 e he
    have hea := hB.1.order_trans heB (hB.1.difference_mem (hHB a ha) hs.1.1)
      (hHB a ha) heDiff (hB.1.meet_le_left (hHB a ha) (hB.1.compl_mem hs.1.1))
    have heL : e ∈ L := mem_sep_iff.mpr ⟨he, a, ha, hea⟩
    have heComp := hB.1.order_trans heB (hB.1.difference_mem (hHB a ha) hs.1.1)
      (hB.1.compl_mem hs.1.1) heDiff
      (hB.1.meet_le_right (hHB a ha) (hB.1.compl_mem hs.1.1))
    have hBoth := hB.1.le_meet hs.1.1 (hB.1.compl_mem hs.1.1) heB
      (hs.1.2 e heL) heComp
    rw [hB.1.meet_compl hs.1.1] at hBoth
    have hez := hB.1.order_antisymm heB hB.1.zero_mem hBoth (hB.1.zero_le heB)
    exact hE.2.1 (hez ▸ he)
  · intro b hb
    apply hs.2 b
    refine ⟨hb.1, ?_⟩
    intro e heL
    obtain ⟨he, a, ha, hea⟩ := mem_sep_iff.mp heL
    exact hB.1.order_trans (hE.1 e he) (hHB a ha) hb.1 hea (hb.2 a ha)

/-- Complementation turns an existing join of the complements into a meet
of the original family. Supplied internal graphs suffice on any index set. -/
theorem IsBooleanAlgebraOn.meet_of_join_complement_range
    {B j m c z o H g s : V} (hB : IsBooleanAlgebraOn B j m c z o)
    (hHB : H ⊆ B) (hg : g ∈ B ^ H)
    (hVal : ∀ a ∈ H, g ‘ a = c ‘ a)
    (hs : IsBooleanJoin B m c z (range g) s) :
    IsBooleanMeet B m c z H (c ‘ s) := by
  letI := hB.carrierAlgebra
  refine ⟨⟨hB.compl_mem hs.1.1, ?_⟩, ?_⟩
  · intro a ha
    change (⟨s, hs.1.1⟩ : {x : V // x ∈ B})ᶜ ≤ ⟨a, hHB a ha⟩
    apply compl_le_iff_compl_le.mp
    change ⟨c ‘ a, s⟩ₖ ∈ booleanOrder B m c z
    rw [← hVal a ha]
    exact hs.1.2 _ (value_mem_range hg ha)
  · intro b hb
    change (⟨b, hb.1⟩ : {x : V // x ∈ B}) ≤ (⟨s, hs.1.1⟩ : {x : V // x ∈ B})ᶜ
    apply le_compl_comm.mp
    apply hs.2 _ ⟨hB.compl_mem hb.1, ?_⟩
    intro d hd
    obtain ⟨a, ha, rfl⟩ := function_range_preimage hg hd
    rw [hVal a ha]
    change (⟨a, hHB a ha⟩ : {x : V // x ∈ B})ᶜ ≤ (⟨b, hb.1⟩ : {x : V // x ∈ B})ᶜ
    exact compl_le_compl (show (⟨b, hb.1⟩ : {x : V // x ∈ B}) ≤ ⟨a, hHB a ha⟩ from hb.2 a ha)

/-- Sigma completeness and a countable order-dense set imply full
completeness in ZF. Arbitrary meets follow by complementing the constructed
arbitrary joins; no internal choice premise is introduced. -/
theorem IsSigmaCompleteBooleanAlgebraOn.complete_of_countable_dense
    {B j m c z o E : V} (hB : IsSigmaCompleteBooleanAlgebraOn B j m c z o)
    (hE : IsDenseBooleanSubset E B m c z) (hCount : E ≤# (ω : V)) :
    IsCompleteBooleanAlgebraOn B j m c z o := by
  refine ⟨hB.1, ?_⟩
  intro H hHB
  have hJoin := hB.exists_join_of_countable_dense hE hCount hHB
  obtain ⟨g, hg, hGraph⟩ := graph_exists_mem_function_of_definableFunction
    H B (fun a ↦ c ‘ a) (by definability) (fun a ha ↦ hB.1.compl_mem (hHB a ha))
  have hVal a ha : g ‘ a = c ‘ a :=
    value_eq_of_kpair_mem hg ((hGraph a ha _).mpr rfl)
  obtain ⟨s, hs⟩ := hB.exists_join_of_countable_dense hE hCount (range_subset_of_mem_function hg)
  exact ⟨hJoin, c ‘ s, hB.1.meet_of_join_complement_range hHB hg hVal hs⟩

end LO.FirstOrder.SetTheory
