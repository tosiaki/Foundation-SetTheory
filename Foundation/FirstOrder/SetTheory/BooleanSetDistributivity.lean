module

public import Foundation.FirstOrder.SetTheory.BooleanDistributivity

@[expose] public section

namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Columns in a given row whose entries contain the point x. -/
noncomputable def booleanMembershipColumns (J a x i : V) : V :=
  sep (J ‘ i) (fun k ↦ x ∈ a ‘ ⟨i, k⟩ₖ) (by definability)

instance booleanMembershipColumns.definable : ℒₛₑₜ-function₄[V] booleanMembershipColumns := by
  have hd : ℒₛₑₜ-relation₅[V] (fun C J a x i : V ↦
      ∀ k, k ∈ C ↔ k ∈ J ‘ i ∧ x ∈ a ‘ ⟨i, k⟩ₖ) := by definability
  apply hd.of_iff
  intro v
  change v 0 = booleanMembershipColumns (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, booleanMembershipColumns, mem_sep_iff]

/-- Completeness using literal unions and intersections in the ambient power set.
Abstract completeness of an algebra of subsets alone is not sufficient. -/
def IsCompleteAlgebraOfSubsetsOn (B X : V) : Prop :=
  IsAlgebraOfSubsetsOn B X ∧ ∀ H, H ⊆ B →
    ⋃ˢ H ∈ B ∧ intersectionWithin X H ∈ B

instance IsCompleteAlgebraOfSubsetsOn.definable :
    ℒₛₑₜ-relation[V] IsCompleteAlgebraOfSubsetsOn := by
  unfold IsCompleteAlgebraOfSubsetsOn
  definability

theorem powerSet_isCompleteAlgebraOfSubsets (X : V) :
    IsCompleteAlgebraOfSubsetsOn (℘ X) X := by
  refine ⟨powerSet_isAlgebraOfSubsets X, ?_⟩
  intro H hH
  constructor
  · apply mem_power_iff.mpr
    intro x hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
    exact mem_power_iff.mp (hH A hA) x hxA
  · exact mem_power_iff.mpr (fun x hx ↦ (mem_intersectionWithin.mp hx).1)

namespace IsBooleanAlgebraOn
variable {B j m c X : V} (h : IsBooleanAlgebraOn B j m c ∅ X)
  (hSet : IsCompleteAlgebraOfSubsetsOn B X)
  (hM : ∀ a ∈ B, ∀ b ∈ B, m ‘ ⟨a, b⟩ₖ = a ∩ b)

include h hM in
theorem set_order_iff_subset {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    ⟨a, b⟩ₖ ∈ booleanOrder B m c ∅ ↔ a ⊆ b := by
  rw [h.order_iff_meet_eq ha hb, hM a ha b hb]
  constructor
  · intro he x hx
    exact (mem_inter_iff.mp (he.symm ▸ hx)).2
  · intro hab
    apply mem_ext
    intro x
    exact ⟨fun hx ↦ (mem_inter_iff.mp hx).1, fun hx ↦ mem_inter_iff.mpr ⟨hx, hab x hx⟩⟩

include h hSet hM

theorem set_union_isJoin {H : V} (hH : H ⊆ B) :
    IsBooleanJoin B m c ∅ H (⋃ˢ H) := by
  have hs := (hSet.2 H hH).1
  refine ⟨⟨hs, ?_⟩, ?_⟩
  · intro a ha
    exact (h.set_order_iff_subset hM (hH a ha) hs).mpr (subset_sUnion_of_mem ha)
  · intro d hd
    apply (h.set_order_iff_subset hM hs hd.1).mpr
    intro x hx
    obtain ⟨a, ha, hxa⟩ := mem_sUnion_iff.mp hx
    exact (h.set_order_iff_subset hM (hH a ha) hd.1).mp (hd.2 a ha) x hxa

theorem set_intersection_isMeet {H : V} (hH : H ⊆ B) :
    IsBooleanMeet B m c ∅ H (intersectionWithin X H) := by
  have hs := (hSet.2 H hH).2
  refine ⟨⟨hs, ?_⟩, ?_⟩
  · intro a ha
    exact (h.set_order_iff_subset hM hs (hH a ha)).mpr
      (fun x hx ↦ (mem_intersectionWithin.mp hx).2 a ha)
  · intro d hd
    apply (h.set_order_iff_subset hM hd.1 hs).mpr
    intro x hx
    refine mem_intersectionWithin.mpr ⟨hSet.1.subset_space d hd.1 x hx, ?_⟩
    intro a ha
    exact (h.set_order_iff_subset hM hd.1 (hH a ha)).mp (hd.2 a ha) x hx

theorem complete_of_complete_sets : IsCompleteBooleanAlgebraOn B j m c ∅ X :=
  ⟨h, fun _ hH ↦ ⟨⟨_, h.set_union_isJoin hSet hM hH⟩,
    ⟨_, h.set_intersection_isMeet hSet hM hH⟩⟩⟩

/-- Choice is used only to select one column witnessing membership in each row. -/
theorem indexedDistributive_of_complete_sets (hAC : HasChoice V) (I : V) :
    BooleanIndexedDistributive B m c ∅ I := by
  intro J a u v s t hw
  obtain ⟨hJ, hDom, ha, hu, hv, hs, ht⟩ := hw
  have rowSub (i : V) : booleanRowValues B a J i ⊆ B := sep_subset
  have branchSub (f : V) : booleanBranchValues B a I f ⊆ B := sep_subset
  have hrow (i : V) (hi : i ∈ I) : u ‘ i = ⋃ˢ booleanRowValues B a J i :=
    h.booleanJoin_unique (hu.2 i hi) (h.set_union_isJoin hSet hM (rowSub i))
  have hbranch (f : V) (hf : f ∈ indexedProduct J I) :
      v ‘ f = intersectionWithin X (booleanBranchValues B a I f) :=
    h.booleanMeet_unique (hv.2 f hf) (h.set_intersection_isMeet hSet hM (branchSub f))
  have heS : s = intersectionWithin X (range u) :=
    h.booleanMeet_unique hs (h.set_intersection_isMeet hSet hM (range_subset_of_mem_function hu.1))
  have heT : t = ⋃ˢ range v :=
    h.booleanJoin_unique ht (h.set_union_isJoin hSet hM (range_subset_of_mem_function hv.1))
  have hval (i k : V) (hi : i ∈ I) (hk : k ∈ J ‘ i) : a ‘ ⟨i, k⟩ₖ ∈ B :=
    range_subset_of_mem_function ha _ (value_mem_range ha ((mem_indexedDisjointUnion hJ hDom).mpr ⟨hi, hk⟩))
  apply mem_ext
  intro x
  constructor
  · intro hx
    have hxS := mem_intersectionWithin.mp (heS ▸ hx)
    have hwit (i : V) (hi : i ∈ I) : ∃ k ∈ J ‘ i, x ∈ a ‘ ⟨i, k⟩ₖ := by
      have hxu := hxS.2 (u ‘ i) (value_mem_range hu.1 hi)
      obtain ⟨b, hb, hxb⟩ := mem_sUnion_iff.mp (hrow i hi ▸ hxu)
      obtain ⟨k, hk, he⟩ := (mem_booleanRowValues.mp hb).2
      exact ⟨k, hk, he.symm ▸ hxb⟩
    let C : V → V := booleanMembershipColumns J a x
    letI hCdef : ℒₛₑₜ-function₁[V] C := by
      exact Language.DefinableFunction₄.comp (F := booleanMembershipColumns)
        (by definability) (by definability) (by definability) (by definability)
    have hCsub (i : V) (hi : i ∈ I) : C i ⊆ indexedCardinalSup J := by
      intro k hk
      exact subset_sUnion_of_mem (family_value_mem_range hJ hDom hi) k (mem_sep_iff.mp hk).1
    have hCne (i : V) (hi : i ∈ I) : IsNonempty (C i) := by
      obtain ⟨k, hk, hxk⟩ := hwit i hi
      exact ⟨k, mem_sep_iff.mpr ⟨hk, hxk⟩⟩
    obtain ⟨q, _, hq⟩ := hAC.exists_power_choiceFunction (indexedCardinalSup J)
    have hqi (i : V) (hi : i ∈ I) := hq (C i) (hCsub i hi) (hCne i hi)
    obtain ⟨f, hf, hfgraph⟩ := graph_exists_mem_function_of_definableFunction I (indexedCardinalSup J)
      (fun i ↦ q ‘ (C i)) (by definability)
      (fun i hi ↦ hCsub i hi _ (hqi i hi))
    have hfi (i : V) (hi : i ∈ I) : f ‘ i = q ‘ (C i) :=
      value_eq_of_kpair_mem hf ((hfgraph i hi _).mpr rfl)
    have hfP : f ∈ indexedProduct J I := mem_indexedProduct.mpr ⟨hf, fun i hi ↦
      (hfi i hi).symm ▸ (mem_sep_iff.mp (hqi i hi)).1⟩
    have hxvf : x ∈ v ‘ f := by
      rw [hbranch f hfP]
      refine mem_intersectionWithin.mpr ⟨hxS.1, ?_⟩
      intro b hb
      obtain ⟨i, hi, he⟩ := (mem_booleanBranchValues.mp hb).2
      have hxi := (mem_sep_iff.mp (hqi i hi)).2
      rw [← hfi i hi] at hxi
      exact he ▸ hxi
    exact heT.symm ▸ mem_sUnion_iff.mpr ⟨v ‘ f, value_mem_range hv.1 hfP, hxvf⟩
  · intro hx
    obtain ⟨b, hb, hxb⟩ := mem_sUnion_iff.mp (heT ▸ hx)
    obtain ⟨f, hf, rfl⟩ := function_range_preimage hv.1 hb
    have hxf := mem_intersectionWithin.mp (hbranch f hf ▸ hxb)
    apply heS.symm ▸ mem_intersectionWithin.mpr ⟨hxf.1, ?_⟩
    intro d hd
    obtain ⟨i, hi, rfl⟩ := function_range_preimage hu.1 hd
    have hk := (mem_indexedProduct.mp hf).2 i hi
    have hab := hval i (f ‘ i) hi hk
    have hxa := hxf.2 _ (mem_booleanBranchValues.mpr ⟨hab, i, hi, rfl⟩)
    exact (hrow i hi).symm ▸ mem_sUnion_iff.mpr
      ⟨a ‘ ⟨i, f ‘ i⟩ₖ, mem_booleanRowValues.mpr ⟨hab, f ‘ i, hk, rfl⟩, hxa⟩

theorem cardinalDistributive_of_complete_sets (hAC : HasChoice V) {κ : V} (hκ : IsCardinal κ) :
    IsCardinalDistributiveBooleanAlgebraOn B j m c ∅ X κ :=
  ⟨h, hκ, h.indexedDistributive_of_complete_sets hSet hM hAC κ⟩

end IsBooleanAlgebraOn

theorem IsCompleteAlgebraOfSubsetsOn.exists_distributive_booleanAlgebra {B X : V}
    (hSet : IsCompleteAlgebraOfSubsetsOn B X) (hX : IsNonempty X) (hAC : HasChoice V) :
    ∃ j m c : V, IsCompleteBooleanAlgebraOn B j m c ∅ X ∧
      (∀ I : V, BooleanIndexedDistributive B m c ∅ I) ∧
      (∀ a ∈ B, ∀ b ∈ B, j ‘ ⟨a, b⟩ₖ = a ∪ b) ∧
      (∀ a ∈ B, ∀ b ∈ B, m ‘ ⟨a, b⟩ₖ = a ∩ b) ∧
      (∀ a ∈ B, c ‘ a = X \ a) := by
  obtain ⟨j, m, c, h, hj, hm, hc⟩ := hSet.1.exists_booleanAlgebra hX
  exact ⟨j, m, c, h.complete_of_complete_sets hSet hm,
    h.indexedDistributive_of_complete_sets hSet hm hAC, hj, hm, hc⟩

theorem powerSet_exists_distributive_booleanAlgebra {X : V}
    (hX : IsNonempty X) (hAC : HasChoice V) :
    ∃ j m c : V, IsCompleteBooleanAlgebraOn (℘ X) j m c ∅ X ∧
      ∀ κ : V, IsCardinal κ → IsCardinalDistributiveBooleanAlgebraOn (℘ X) j m c ∅ X κ := by
  obtain ⟨j, m, c, h, hd, _⟩ :=
    (powerSet_isCompleteAlgebraOfSubsets X).exists_distributive_booleanAlgebra hX hAC
  exact ⟨j, m, c, h, fun κ hκ ↦ ⟨h.1, hκ, hd κ⟩⟩

end LO.FirstOrder.SetTheory
