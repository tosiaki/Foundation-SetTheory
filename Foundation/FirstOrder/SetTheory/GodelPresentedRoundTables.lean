module

public import Foundation.FirstOrder.SetTheory.GodelPresentedRoundComparison

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Pull a relation on outputs back to *every* pair of guarded presentations,
including deep presentations of already admitted values. -/
noncomputable def godelPresentedOrderTable (A U : V) : V :=
  sep (internalGodelPresentationPool A ×ˢ internalGodelPresentationPool A)
    (fun z ↦ (⟨godelPresentationValue A (kpair.π₁ z),
      godelPresentationValue A (kpair.π₂ z)⟩ₖ : V) ∈ U) (by definability)

theorem mem_godelPresentedOrderTable_iff {A U z : V} :
    z ∈ godelPresentedOrderTable A U ↔
      z ∈ internalGodelPresentationPool A ×ˢ internalGodelPresentationPool A ∧
      (⟨godelPresentationValue A (kpair.π₁ z),godelPresentationValue A (kpair.π₂ z)⟩ₖ : V) ∈ U :=
  mem_sep_iff

instance godelPresentedOrderTable.definable :
    ℒₛₑₜ-function₂[V] godelPresentedOrderTable := by
  have h : ℒₛₑₜ-relation₃[V] (fun T A U : V ↦ ∀ z, z ∈ T ↔
      z ∈ internalGodelPresentationPool A ×ˢ internalGodelPresentationPool A ∧
      (⟨godelPresentationValue A (kpair.π₁ z),godelPresentationValue A (kpair.π₂ z)⟩ₖ : V) ∈ U) := by
    definability
  apply h.of_iff
  intro e
  simp only [mem_ext_iff,mem_godelPresentedOrderTable_iff]
  rfl

theorem kpair_mem_godelPresentedOrderTable_iff {A U p q : V}
    (hp : p ∈ internalGodelPresentationPool A) (hq : q ∈ internalGodelPresentationPool A) :
    (⟨p,q⟩ₖ : V) ∈ godelPresentedOrderTable A U ↔
      (⟨godelPresentationValue A p,godelPresentationValue A q⟩ₖ : V) ∈ U := by
  simp only [mem_godelPresentedOrderTable_iff,kpair_mem_iff,kpair.π₁_kpair,kpair.π₂_kpair,
    hp,hq,true_and]

/-- The ambient exact round table. Its inputs are the carrier, an order on the
seed carrier with the carrier adjoined, and the native round index. -/
noncomputable def godelPresentedRoundTable (A R k : V) : V :=
  godelPresentedOrderTable A (kpair.π₂ (godelOrderingState R (A ∪ {A}) k))

instance godelPresentedRoundTable.definable :
    ℒₛₑₜ-function₃[V] godelPresentedRoundTable := by
  unfold godelPresentedRoundTable
  definability

theorem godelPresentedRoundTable_subset_pool_product (A R k : V) :
    godelPresentedRoundTable A R k ⊆ internalGodelPresentationPool A ×ˢ internalGodelPresentationPool A :=
  fun _ hz ↦ (mem_godelPresentedOrderTable_iff.mp hz).1

theorem kpair_mem_godelPresentedRoundTable_iff {A R k p q : V}
    (hp : p ∈ internalGodelPresentationPool A) (hq : q ∈ internalGodelPresentationPool A) :
    (⟨p,q⟩ₖ : V) ∈ godelPresentedRoundTable A R k ↔
      (⟨godelPresentationValue A p,godelPresentationValue A q⟩ₖ : V) ∈
        kpair.π₂ (godelOrderingState R (A ∪ {A}) k) :=
  kpair_mem_godelPresentedOrderTable_iff hp hq

theorem godelPresentedRoundTable_pullback (A R k : V) :
    IsGodelRoundOrderPullback A k (godelPresentedRoundTable A R k)
      (kpair.π₂ (godelOrderingState R (A ∪ {A}) k)) :=
  fun _ hp _ hq ↦ kpair_mem_godelPresentedRoundTable_iff hp.1 hq.1

@[simp] theorem godelPresentedRoundTable_zero (A R : V) :
    godelPresentedRoundTable A R 0 = godelPresentedOrderTable A R := by
  simp only [godelPresentedRoundTable,godelOrderingState_zero,kpair.π₂_kpair]

/-- Complete recurrence on guarded rows. The old/new tests use membership of
the *value* in the successive carriers, not the depth of its chosen syntax. -/
theorem kpair_mem_godelPresentedRoundTable_succ_iff {A R k p q : V}
    (hk : k ∈ (ω : V)) (hR : IsWellOrderOn R (A ∪ {A}))
    (hp : p ∈ internalGodelPresentationPool A) (hq : q ∈ internalGodelPresentationPool A) :
    (⟨p,q⟩ₖ : V) ∈ godelPresentedRoundTable A R (succ k) ↔
      (⟨p,q⟩ₖ : V) ∈ godelPresentedRoundTable A R k ∨
      (godelPresentationValue A p ∈ godelClosureStage (A ∪ {A}) k ∧
        godelPresentationValue A q ∈ godelClosureStage (A ∪ {A}) (succ k) ∧
        godelPresentationValue A q ∉ godelClosureStage (A ∪ {A}) k) ∨
      (godelPresentationValue A p ∈ godelClosureStage (A ∪ {A}) (succ k) ∧
        godelPresentationValue A p ∉ godelClosureStage (A ∪ {A}) k ∧
        godelPresentationValue A q ∈ godelClosureStage (A ∪ {A}) (succ k) ∧
        godelPresentationValue A q ∉ godelClosureStage (A ∪ {A}) k ∧
        godelPresentedNewRoundLt A k (godelPresentedRoundTable A R k) p q) := by
  classical
  let S := A ∪ ({A} : V)
  let X := godelClosureStage S k
  let Y := godelClosureStage S (succ k)
  let x := godelPresentationValue A p
  let y := godelPresentationValue A q
  let U := kpair.π₂ (godelOrderingState R S k)
  let W := kpair.π₂ (godelOrderingState R S (succ k))
  have he : IsOrderEndExtension U X W Y := godelOrderingState_endExtension_succ hR hk
  have hW : IsWellOrderOn W Y := godelOrderingState_isWellOrderOn hR (ω_succ_closed hk)
  have hNew (z : V) (hz : z ∈ Y) (hn : z ∉ X) : z ∈ godelOrderingNew X := by
    rw [godelOrderingNew_eq_successive_carrier_difference hk]
    exact mem_sdiff_iff.mpr ⟨hz,hn⟩
  have hCompare (hx' : x ∈ Y) (hnx : x ∉ X) (hy' : y ∈ Y) (hny : y ∉ X) :
      godelPresentedNewRoundLt A k (godelPresentedRoundTable A R k) p q ↔
        (⟨x,y⟩ₖ : V) ∈ W :=
    (godelPresentedNewRoundLt_iff_hullOrder hk hR (godelPresentedRoundTable_pullback A R k)
      hp hq (hNew x hx' hnx) (hNew y hy' hny)).trans
      (kpair_mem_godelOrderingHullOrder_iff_of_mem_round hR (ω_succ_closed hk) hx' hy')
  simp only [kpair_mem_godelPresentedRoundTable_iff hp hq]
  change (⟨x,y⟩ₖ : V) ∈ W ↔ (⟨x,y⟩ₖ : V) ∈ U ∨ (x ∈ X ∧ y ∈ Y ∧ y ∉ X) ∨
    (x ∈ Y ∧ x ∉ X ∧ y ∈ Y ∧ y ∉ X ∧
      godelPresentedNewRoundLt A k (godelPresentedRoundTable A R k) p q)
  constructor
  · intro h
    obtain ⟨hx',hy'⟩ := kpair_mem_iff.mp (hW.1.subset_prod _ h)
    by_cases hy : y ∈ X
    · have hx := he.2.2.2 y hy x hx' h
      exact Or.inl ((he.2.2.1 x hx y hy).mp h)
    · by_cases hx : x ∈ X
      · exact Or.inr (Or.inl ⟨hx,hy',hy⟩)
      · exact Or.inr (Or.inr ⟨hx',hx,hy',hy,(hCompare hx' hx hy' hy).mpr h⟩)
  · rintro (h | ⟨hx,hy',hy⟩ | ⟨hx',hx,hy',hy,h⟩)
    · exact he.2.1 _ h
    · exact (kpair_mem_godelOrderingHullOrder_iff_of_mem_round hR (ω_succ_closed hk)
        (he.1 x hx) hy').mp (godelOrderingHullOrder_old_before_new_round hR hk hx (hNew y hy' hy))
    · exact (hCompare hx' hx hy' hy).mp h

end LO.FirstOrder.SetTheory
