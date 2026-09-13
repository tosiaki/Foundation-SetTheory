module

public import Foundation.FirstOrder.SetTheory.BooleanDistributivityHelpers

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Bounded definable choice, with the resulting graph internal to the model. -/
theorem HasChoice.exists_function_of_definableRelation (hAC : HasChoice V)
    (I Y : V) (R : V → V → Prop) (hR : ℒₛₑₜ-relation[V] R)
    (hex : ∀ i ∈ I, ∃ y ∈ Y, R i y) : ∃ f ∈ Y ^ I, ∀ i ∈ I, R i (f ‘ i) := by
  letI := hR
  let C : V → V := fun i ↦ sep Y (R i) (by definability)
  letI hCdef : ℒₛₑₜ-function₁[V] C := by
    have hd : ℒₛₑₜ-relation[V] (fun S i ↦ ∀ y, y ∈ S ↔ y ∈ Y ∧ R i y) := by definability
    apply hd.of_iff
    intro v
    change v 0 = C (v 1) ↔ _
    simp only [C, mem_ext_iff, mem_sep_iff]
  obtain ⟨q, _, hq⟩ := hAC.exists_power_choiceFunction Y
  have hqi (i : V) (hi : i ∈ I) : q ‘ (C i) ∈ C i := by
    apply hq _ sep_subset
    obtain ⟨y, hy, hRy⟩ := hex i hi
    exact ⟨y, mem_sep_iff.mpr ⟨hy, hRy⟩⟩
  obtain ⟨f, hf, hGraph⟩ := graph_exists_mem_function_of_definableFunction I Y
    (fun i ↦ q ‘ (C i)) (by definability) (fun i hi ↦ (mem_sep_iff.mp (hqi i hi)).1)
  refine ⟨f, hf, ?_⟩
  intro i hi
  have he := value_eq_of_kpair_mem hf ((hGraph i hi _).mpr rfl)
  exact he.symm ▸ (mem_sep_iff.mp (hqi i hi)).2

private theorem rowPartitionChoice_definable (B m c z o J a u : V) :
    ℒₛₑₜ-relation[V] (fun i P ↦ IsBooleanPartitionOf P B m c z o ∧
      ∀ p ∈ P, ⟨p, c ‘ (u ‘ i)⟩ₖ ∈ booleanOrder B m c z ∨
        ∃ k ∈ J ‘ i, ⟨p, a ‘ ⟨i, k⟩ₖ⟩ₖ ∈ booleanOrder B m c z) := by
  unfold IsBooleanPartitionOf IsBooleanAntichainOn IsBooleanJoin BooleanUpperBound
    booleanOrder booleanDifference
  definability

private theorem columnChoice_definable (B m c z J a q : V) :
    ℒₛₑₜ-relation[V] (fun i k ↦ k ∈ J ‘ i ∧
      ⟨q, a ‘ ⟨i, k⟩ₖ⟩ₖ ∈ booleanOrder B m c z) := by
  unfold booleanOrder booleanDifference
  definability

namespace IsBooleanAlgebraOn
variable {B j m c z o : V} (h : IsBooleanAlgebraOn B j m c z o)
include h

/-- The easy inequality requires neither completeness nor choice. -/
theorem distributiveWitness_join_le_meet {J a u v s t I : V}
    (hw : IsBooleanDistributiveWitness J a u v s t I B m c z) :
    ⟨t, s⟩ₖ ∈ booleanOrder B m c z := by
  obtain ⟨hJ, hDom, ha, hu, hv, hs, ht⟩ := hw
  apply ht.2 s
  refine ⟨hs.1.1, ?_⟩
  intro b hb
  obtain ⟨f, hf, rfl⟩ := function_range_preimage hv.1 hb
  apply hs.2 _
  refine ⟨(hv.2 f hf).1.1, ?_⟩
  intro d hd
  obtain ⟨i, hi, rfl⟩ := function_range_preimage hu.1 hd
  have hfi := (mem_indexedProduct.mp hf).2 i hi
  have hab : a ‘ ⟨i, f ‘ i⟩ₖ ∈ B := range_subset_of_mem_function ha _
    (value_mem_range ha ((mem_indexedDisjointUnion hJ hDom).mpr ⟨hi, hfi⟩))
  exact h.order_trans (hv.2 f hf).1.1 hab (hu.2 i hi).1.1
    ((hv.2 f hf).1.2 _ (mem_booleanBranchValues.mpr ⟨hab, i, hi, rfl⟩))
    ((hu.2 i hi).1.2 _ (mem_booleanRowValues.mpr ⟨hab, f ‘ i, hfi, rfl⟩))

variable [V ⊧ₘ* 𝗭𝗙]

/-- Disjointify a cover by Zorn, keeping a complement piece for the part outside its join. -/
theorem exists_partition_refining_join_cover (hAC : HasChoice V) {H s : V}
    (hH : H ⊆ B) (hs : IsBooleanJoin B m c z H s) :
    ∃ P : V, IsBooleanPartitionOf P B m c z o ∧ ∀ p ∈ P,
      ⟨p, c ‘ s⟩ₖ ∈ booleanOrder B m c z ∨ ∃ a ∈ H, ⟨p, a⟩ₖ ∈ booleanOrder B m c z := by
  have hCov : insert (c ‘ s) H ⊆ B := by
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact h.compl_mem hs.1.1
    · exact hH a ha
  have hJoin : IsBooleanJoin B m c z (insert (c ‘ s) H) o := by
    refine ⟨⟨h.one_mem, fun a ha ↦ h.le_one (hCov a ha)⟩, ?_⟩
    intro d hd
    have hsd := hs.2 d ⟨hd.1, fun a ha ↦ hd.2 a (mem_insert.mpr (Or.inr ha))⟩
    have hcd := hd.2 _ (mem_insert.mpr (Or.inl rfl))
    have hh := h.join_le hs.1.1 (h.compl_mem hs.1.1) hd.1 hsd hcd
    rw [h.join_compl hs.1.1] at hh
    exact hh
  have hOpen := h.downwardClosure_openDense hCov hJoin
  obtain ⟨P, hP, hSub⟩ := h.exists_partition_subset_dense hAC hOpen.1.1 hOpen.1.2.1 hOpen.1.2.2
  refine ⟨P, hP, ?_⟩
  intro p hp
  obtain ⟨_, _, a, ha, hpa⟩ := mem_booleanDownwardClosure.mp (hSub p hp)
  rcases mem_insert.mp ha with rfl | ha
  · exact Or.inl hpa
  · exact Or.inr ⟨a, ha, hpa⟩

/-- Common partition refinements imply the indexed law whenever its bounds exist. -/
theorem distributive_of_partitionRefinement (hAC : HasChoice V) {I : V}
    (hRef : BooleanPartitionRefinementProperty B m c z o I) :
    BooleanIndexedDistributive B m c z I := by
  intro J a u v s t hw
  have hts := h.distributiveWitness_join_le_meet hw
  obtain ⟨hJ, hDom, ha, hu, hv, hs, ht⟩ := hw
  have hval (i k : V) (hi : i ∈ I) (hk : k ∈ J ‘ i) : a ‘ ⟨i, k⟩ₖ ∈ B :=
    range_subset_of_mem_function ha _ (value_mem_range ha ((mem_indexedDisjointUnion hJ hDom).mpr ⟨hi, hk⟩))
  let R : V → V → Prop := fun i P ↦ IsBooleanPartitionOf P B m c z o ∧
    ∀ p ∈ P, ⟨p, c ‘ (u ‘ i)⟩ₖ ∈ booleanOrder B m c z ∨
      ∃ k ∈ J ‘ i, ⟨p, a ‘ ⟨i, k⟩ₖ⟩ₖ ∈ booleanOrder B m c z
  have hRdef : ℒₛₑₜ-relation[V] R := rowPartitionChoice_definable B m c z o J a u
  have hRex : ∀ i ∈ I, ∃ P ∈ ℘ B, R i P := by
    intro i hi
    obtain ⟨P, hP, hCov⟩ := h.exists_partition_refining_join_cover hAC
      (show booleanRowValues B a J i ⊆ B from sep_subset) (hu.2 i hi)
    refine ⟨P, mem_power_iff.mpr hP.1.1, hP, ?_⟩
    intro p hp
    rcases hCov p hp with hc | ⟨b, hb, hpb⟩
    · exact Or.inl hc
    · obtain ⟨k, hk, he⟩ := (mem_booleanRowValues.mp hb).2
      exact Or.inr ⟨k, hk, he.symm ▸ hpb⟩
  obtain ⟨P, hP, hPR⟩ := hAC.exists_function_of_definableRelation I (℘ B) R hRdef hRex
  obtain ⟨Q, hQ, hQP⟩ := hRef P hP (fun i hi ↦ (hPR i hi).1)
  letI := h.carrierAlgebra
  let ss : {x : V // x ∈ B} := ⟨s, hs.1.1⟩
  let tt : {x : V // x ∈ B} := ⟨t, ht.1.1⟩
  have hqBound (q : V) (hq : q ∈ Q) (hqs : m ‘ ⟨q, s⟩ₖ ≠ z) :
      ⟨q, t⟩ₖ ∈ booleanOrder B m c z := by
    have hqB := hQ.1.1 q hq
    let qq : {x : V // x ∈ B} := ⟨q, hqB⟩
    have hColumns : ∀ i ∈ I, ∃ k ∈ J ‘ i, ⟨q, a ‘ ⟨i, k⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
      intro i hi
      obtain ⟨p, hp, hqp⟩ := (hQP i hi).2.2 q hq
      have hpB := (hPR i hi).1.1.1 p hp
      rcases (hPR i hi).2 p hp with hpc | ⟨k, hk, hpk⟩
      · have hqu := h.order_trans hqB hpB (h.compl_mem (hu.2 i hi).1.1) hqp hpc
        have hsu := hs.1.2 _ (value_mem_range hu.1 hi)
        let uu : {x : V // x ∈ B} := ⟨u ‘ i, (hu.2 i hi).1.1⟩
        have hh : qq ≤ ssᶜ := le_trans (show qq ≤ uuᶜ from hqu)
          (compl_le_compl (show ss ≤ uu from hsu))
        have he : qq ⊓ ss = ⊥ := disjoint_iff.mp (le_compl_iff_disjoint_right.mp hh)
        exact (hqs (congrArg Subtype.val he)).elim
      · exact ⟨k, hk, h.order_trans hqB hpB (hval i k hi hk) hqp hpk⟩
    have hColDef : ℒₛₑₜ-relation[V] (fun i k ↦ k ∈ J ‘ i ∧
        ⟨q, a ‘ ⟨i, k⟩ₖ⟩ₖ ∈ booleanOrder B m c z) := columnChoice_definable B m c z J a q
    obtain ⟨f, hf, hfSpec⟩ := hAC.exists_function_of_definableRelation I (indexedCardinalSup J)
      (fun i k ↦ k ∈ J ‘ i ∧ ⟨q, a ‘ ⟨i, k⟩ₖ⟩ₖ ∈ booleanOrder B m c z) hColDef (by
        intro i hi
        obtain ⟨k, hk, hqk⟩ := hColumns i hi
        exact ⟨k, subset_sUnion_of_mem (family_value_mem_range hJ hDom hi) k hk, hk, hqk⟩)
    have hfProd : f ∈ indexedProduct J I := mem_indexedProduct.mpr ⟨hf, fun i hi ↦ (hfSpec i hi).1⟩
    have hqv : ⟨q, v ‘ f⟩ₖ ∈ booleanOrder B m c z := (hv.2 f hfProd).2 q ⟨hqB, by
      intro b hb
      obtain ⟨i, hi, he⟩ := (mem_booleanBranchValues.mp hb).2
      exact he ▸ (hfSpec i hi).2⟩
    exact h.order_trans hqB (hv.2 f hfProd).1.1 ht.1.1 hqv
      (ht.1.2 _ (value_mem_range hv.1 hfProd))
  have hst : ss ≤ tt := by
    by_contra hn
    have hdiff : booleanDifference m c s t ≠ z := by
      intro he
      exact hn (mem_booleanOrder.mpr ⟨hs.1.1, ht.1.1, he⟩)
    have hb := h.meet_mem hs.1.1 (h.compl_mem ht.1.1)
    obtain ⟨q, hq, hqb⟩ := h.partition_meets_nonzero hQ hb hdiff
    let qq : {x : V // x ∈ B} := ⟨q, hQ.1.1 q hq⟩
    have hqs : m ‘ ⟨q, s⟩ₖ ≠ z := by
      intro he
      have he' : qq ⊓ ss = ⊥ := Subtype.ext he
      have hh : qq ⊓ (ss ⊓ ttᶜ) = ⊥ := le_bot_iff.mp (by
        calc qq ⊓ (ss ⊓ ttᶜ) ≤ qq ⊓ ss := inf_le_inf_left qq inf_le_left
             _ = ⊥ := he')
      exact hqb (congrArg Subtype.val hh)
    have hqt : qq ≤ tt := hqBound q hq hqs
    have hh : qq ⊓ (ss ⊓ ttᶜ) = ⊥ := le_bot_iff.mp (by
      calc qq ⊓ (ss ⊓ ttᶜ) ≤ tt ⊓ ttᶜ := inf_le_inf hqt inf_le_right
           _ = ⊥ := inf_compl_eq_bot)
    exact hqb (congrArg Subtype.val hh)
  exact h.order_antisymm hs.1.1 ht.1.1 hst hts

end IsBooleanAlgebraOn
end LO.FirstOrder.SetTheory
