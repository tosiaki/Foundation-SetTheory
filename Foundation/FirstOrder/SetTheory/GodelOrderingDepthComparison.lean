module

public import Foundation.FirstOrder.SetTheory.InternalGodelExpressionDepth
public import Foundation.FirstOrder.SetTheory.GodelOrderingRoundComparison

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- First admission at the successor of round n means that a presentation
of depth at most succ n exists, but none of depth at most n exists. -/
theorem mem_godelOrderingNew_iff_depthPresentation {A n x : V} (hn : n ∈ (ω : V)) :
    x ∈ godelOrderingNew (godelClosureStage (A ∪ ({A} : V)) n) ↔
      IsInternalGodelDepthPresentation A (succ n) x ∧
        ¬ IsInternalGodelDepthPresentation A n x := by
  rw [godelOrderingNew_eq_successive_carrier_difference hn,mem_sdiff_iff,
    mem_godelClosureStage_iff_internalGodelDepthPresentation (ω_succ_closed hn),
    mem_godelClosureStage_iff_internalGodelDepthPresentation hn]

/-- For points of Def(A), the depth comparison agrees with the original
order whenever one is available by round n and the other is first
available in the next round. This is the different-depth branch, not a
replacement of the original same-depth least-code comparison. -/
theorem godelDefinablePowerSetOrder_depth_before_new {R A n x y : V}
    (hR : IsWellOrderOn R A) (hn : n ∈ (ω : V))
    (hxD : x ∈ transitiveDefinablePowerSet A) (hyD : y ∈ transitiveDefinablePowerSet A)
    (hx : IsInternalGodelDepthPresentation A n x)
    (hy : IsInternalGodelDepthPresentation A (succ n) y)
    (hyNot : ¬ IsInternalGodelDepthPresentation A n y) :
    (⟨x,y⟩ₖ : V) ∈ godelDefinablePowerSetOrder R A := by
  apply mem_inter_iff.mpr
  exact ⟨godelOrderingHullOrder_old_before_new_round
    (godelOrderingSeedOrder_isWellOrderOn hR) hn
    ((mem_godelClosureStage_iff_internalGodelDepthPresentation hn).mpr hx)
    ((mem_godelOrderingNew_iff_depthPresentation hn).mpr ⟨hy,hyNot⟩),
    kpair_mem_iff.mpr ⟨hxD,hyD⟩⟩

end LO.FirstOrder.SetTheory
