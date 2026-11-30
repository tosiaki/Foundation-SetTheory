module

public import Foundation.FirstOrder.SetTheory.GodelWellOrderClosure
public import Foundation.FirstOrder.SetTheory.GodelOrderingLeastCode

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Every actual native round remains an initial segment of the unchanged
whole hull order, not merely an order-compatible subset. -/
theorem godelOrderingState_endExtension_hull {R S n : V}
    (hR : IsWellOrderOn R S) (hn : n ∈ (ω : V)) :
    IsOrderEndExtension (kpair.π₂ (godelOrderingState R S n)) (godelClosureStage S n)
      (godelOrderingHullOrder R S) (godelClosure S) := by
  have hRound : (⟨godelClosureStage S n,kpair.π₂ (godelOrderingState R S n)⟩ₖ : V) ∈
      godelOrderingHullFamily R S :=
    kpair_mem_godelOrderingHullFamily.mpr ⟨n,hn,rfl,rfl⟩
  have h := wellOrderFamily_endExtension
    (fun _ _ hXT ↦ godelOrderingHullFamily_isWellOrderOn hR hXT)
    (fun _ _ hXT _ _ hYU ↦ godelOrderingHullFamily_directed hR hXT hYU) hRound
  simpa only [godelOrderingHullOrder,godelOrderingHullFamily_carrier] using h

/-- The new points are exactly the successive carrier difference. This
uses the original simultaneous closure rounds, not expression length. -/
theorem godelOrderingNew_eq_successive_carrier_difference {S n : V}
    (hn : n ∈ (ω : V)) :
    godelOrderingNew (godelClosureStage S n) =
      godelClosureStage S (succ n) \ godelClosureStage S n := by
  apply mem_ext
  intro x
  rw [godelClosureStage_succ S hn,← godelOrderingStep_carrier,mem_sdiff_iff,mem_union_iff]
  constructor
  · intro hx
    exact ⟨Or.inr hx,(mem_sdiff_iff.mp hx).2⟩
  · rintro ⟨hx,hNot⟩
    exact hx.resolve_left hNot

theorem kpair_mem_godelOrderingHullOrder_iff_of_mem_round {R S n x y : V}
    (hR : IsWellOrderOn R S) (hn : n ∈ (ω : V))
    (hx : x ∈ godelClosureStage S n) (hy : y ∈ godelClosureStage S n) :
    (⟨x,y⟩ₖ : V) ∈ godelOrderingHullOrder R S ↔
      (⟨x,y⟩ₖ : V) ∈ kpair.π₂ (godelOrderingState R S n) :=
  (godelOrderingState_endExtension_hull hR hn).2.2.1 x hx y hy

/-- Same-new-round comparison is exactly the original least output-fiber
comparison. Neither a range-only surrogate nor an isomorphic replacement
order is used. Argument order and unary dummy codes remain unchanged. -/
theorem kpair_mem_godelOrderingHullOrder_new_round_iff {R S n x y : V}
    (hR : IsWellOrderOn R S) (hn : n ∈ (ω : V))
    (hx : x ∈ godelOrderingNew (godelClosureStage S n))
    (hy : y ∈ godelOrderingNew (godelClosureStage S n)) :
    (⟨x,y⟩ₖ : V) ∈ godelOrderingHullOrder R S ↔
      orderedImageLt
        (godelOrderingCodeOrder (kpair.π₂ (godelOrderingState R S n)) (godelClosureStage S n))
        (godelOrderingCodeDomain (godelClosureStage S n))
        (godelOrderingEvaluation (godelClosureStage S n)) x y := by
  let X := godelClosureStage S n
  let T := kpair.π₂ (godelOrderingState R S n)
  have hxNext : x ∈ godelClosureStage S (succ n) := by
    rw [godelClosureStage_succ S hn,← godelOrderingStep_carrier]
    exact mem_union_iff.mpr (Or.inr hx)
  have hyNext : y ∈ godelClosureStage S (succ n) := by
    rw [godelClosureStage_succ S hn,← godelOrderingStep_carrier]
    exact mem_union_iff.mpr (Or.inr hy)
  have hStep : kpair.π₂ (godelOrderingState R S (succ n)) = godelOrderingStep T X := by
    simp only [godelOrderingState_succ R S hn,godelOrderingStateStep,kpair.π₂_kpair,
      godelOrderingState_carrier R S hn,T,X]
  have hHull := kpair_mem_godelOrderingHullOrder_iff_of_mem_round hR
    (ω_succ_closed hn) hxNext hyNext
  rw [hStep] at hHull
  change (⟨x,y⟩ₖ : V) ∈ godelOrderingHullOrder R S ↔
    orderedImageLt (godelOrderingCodeOrder T X) (godelOrderingCodeDomain X)
      (godelOrderingEvaluation X) x y
  refine hHull.trans ?_
  rw [godelOrderingStep,orderedUnionRel_right_iff (godelOrderingNew_disjoint X) hx hy]
  have hxRange := godelOrderingNew_subset_range X x hx
  have hyRange := godelOrderingNew_subset_range X y hy
  simp only [mem_inter_iff,kpair_mem_iff,kpair_mem_orderedImageOrder]
  exact ⟨fun h ↦ h.1.2.2,fun h ↦ ⟨⟨hxRange,hyRange,h⟩,hx,hy⟩⟩

/-- The preceding comparison can be read literally as two least original
operation codes, including ties between binary and unary output fibers. -/
theorem kpair_mem_godelOrderingHullOrder_new_round_iff_least_codes {R S n x y : V}
    (hR : IsWellOrderOn R S) (hn : n ∈ (ω : V))
    (hx : x ∈ godelOrderingNew (godelClosureStage S n))
    (hy : y ∈ godelOrderingNew (godelClosureStage S n)) :
    (⟨x,y⟩ₖ : V) ∈ godelOrderingHullOrder R S ↔
      ∃ c ∈ godelOrderingCodeDomain (godelClosureStage S n),
      ∃ d ∈ godelOrderingCodeDomain (godelClosureStage S n),
        IsLeastFiberCode
          (godelOrderingCodeOrder (kpair.π₂ (godelOrderingState R S n)) (godelClosureStage S n))
          (godelOrderingCodeDomain (godelClosureStage S n))
          (godelOrderingEvaluation (godelClosureStage S n)) c x ∧
        IsLeastFiberCode
          (godelOrderingCodeOrder (kpair.π₂ (godelOrderingState R S n)) (godelClosureStage S n))
          (godelOrderingCodeDomain (godelClosureStage S n))
          (godelOrderingEvaluation (godelClosureStage S n)) d y ∧
        (⟨c,d⟩ₖ : V) ∈
          godelOrderingCodeOrder (kpair.π₂ (godelOrderingState R S n)) (godelClosureStage S n) := by
  rw [kpair_mem_godelOrderingHullOrder_new_round_iff hR hn hx hy]
  rfl

/-- All older points precede every point first admitted by the next
round. This is a comparison in the original hull order itself. -/
theorem godelOrderingHullOrder_old_before_new_round {R S n x y : V}
    (hR : IsWellOrderOn R S) (hn : n ∈ (ω : V))
    (hx : x ∈ godelClosureStage S n)
    (hy : y ∈ godelOrderingNew (godelClosureStage S n)) :
    (⟨x,y⟩ₖ : V) ∈ godelOrderingHullOrder R S := by
  let X := godelClosureStage S n
  let T := kpair.π₂ (godelOrderingState R S n)
  have hPair : (⟨x,y⟩ₖ : V) ∈ godelOrderingStep T X :=
    orderedUnionRel_left_before_right hx hy
  have hStep : kpair.π₂ (godelOrderingState R S (succ n)) = godelOrderingStep T X := by
    simp only [godelOrderingState_succ R S hn,godelOrderingStateStep,kpair.π₂_kpair,
      godelOrderingState_carrier R S hn,T,X]
  apply (godelOrderingState_endExtension_hull hR (ω_succ_closed hn)).2.1
  rw [hStep]
  exact hPair

/-- Restricting the unchanged seeded hull to actual typed Def members
preserves the same-round least-code characterization verbatim. This does
not assert compressed-expression/depth agreement or a local stage bound. -/
theorem kpair_mem_godelDefinablePowerSetOrder_new_round_iff {R A n x y : V}
    (hR : IsWellOrderOn R A) (hn : n ∈ (ω : V))
    (hxD : x ∈ transitiveDefinablePowerSet A) (hyD : y ∈ transitiveDefinablePowerSet A)
    (hx : x ∈ godelOrderingNew (godelClosureStage (A ∪ {A}) n))
    (hy : y ∈ godelOrderingNew (godelClosureStage (A ∪ {A}) n)) :
    (⟨x,y⟩ₖ : V) ∈ godelDefinablePowerSetOrder R A ↔
      orderedImageLt
        (godelOrderingCodeOrder
          (kpair.π₂ (godelOrderingState (godelOrderingSeedOrder R A) (A ∪ {A}) n))
          (godelClosureStage (A ∪ {A}) n))
        (godelOrderingCodeDomain (godelClosureStage (A ∪ {A}) n))
        (godelOrderingEvaluation (godelClosureStage (A ∪ {A}) n)) x y := by
  simp only [godelDefinablePowerSetOrder,mem_inter_iff,kpair_mem_iff,hxD,hyD,and_self,and_true]
  exact kpair_mem_godelOrderingHullOrder_new_round_iff
    (godelOrderingSeedOrder_isWellOrderOn hR) hn hx hy

end LO.FirstOrder.SetTheory
