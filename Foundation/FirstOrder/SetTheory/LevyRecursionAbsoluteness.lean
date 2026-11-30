module

public import Foundation.FirstOrder.SetTheory.LevyUniformOrdinalRecursion
public import Foundation.FirstOrder.SetTheory.LevyAbsoluteness

@[expose] public section
namespace LO.FirstOrder.SetTheory

universe u v
variable {ξ : Type u}
variable {V : Type v} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]
variable {U : Set V} [Nonempty U] [U ⊧ₘ* 𝗭] [U ⊧ₘ* 𝗭𝗙]

namespace IsLevyFormula

/-- A total single-valued uniformly Sigma-one step yields an absolute
ordinal-recursion formula between transitive induced ZF models. Neither an
arbitrary transitive set nor an arbitrary constructible stage is assumed
to satisfy the required model hypotheses. -/
theorem ordinalRecursion_absolute {step : Semiformula ℒₛₑₜ ξ 2}
    (hStep : IsLevyFormula.{u,v} 𝚺 1 step)
    (hUnique : ZFFormulaSingleValued.{u,v} step)
    (hTotal : ZFFormulaTotal.{u,v} step)
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (e : Fin 2 → U) (ε : ξ → U) :
    Semiformula.Evalm U e ε (levyOrdinalRecursionFormula step) ↔
      Semiformula.Evalm V (fun i ↦ (e i).val) (fun i ↦ (ε i).val)
        (levyOrdinalRecursionFormula step) := by
  have hDelta := hStep.ordinalRecursionGraph_delta hUnique hTotal
  exact hDelta.1.delta_one_absolute hU hDelta.2 e ε

/-- Exact step semantics in the two models turns formula absoluteness
into absoluteness of their ordinal-guarded recursive-value graphs. -/
theorem ordinalRecursion_graph_absolute {step : Semiformula ℒₛₑₜ ξ 2}
    (hStep : IsLevyFormula.{u,v} 𝚺 1 step)
    (hUnique : ZFFormulaSingleValued.{u,v} step)
    (hTotal : ZFFormulaTotal.{u,v} step)
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (Fsmall : U → U) (Fbig : V → V) (ε : ξ → U)
    (hSmall : ∀ e, Semiformula.Evalm U e ε step ↔ e 0 = Fsmall (e 1))
    (hBig : ∀ e, Semiformula.Evalm V e (fun i ↦ (ε i).val) step ↔
      e 0 = Fbig (e 1)) (y α : U) :
    IsOrdinal.IsTransfiniteRecursionValue Fsmall y α ↔
      IsOrdinal.IsTransfiniteRecursionValue Fbig y.val α.val := by
  have hAbs := hStep.ordinalRecursion_absolute hUnique hTotal hU ![y,α] ε
  have hSmallEval :=
    eval_levyOrdinalRecursionFormula step Fsmall ε hSmall ![y,α]
  have hBigEval :=
    eval_levyOrdinalRecursionFormula step Fbig (fun i ↦ (ε i).val) hBig
      (fun i ↦ (![y,α] i).val)
  exact hSmallEval.symm.trans (hAbs.trans hBigEval)

/-- At an ordinal in the transitive ZF submodel, both recursions have
the same actual value after applying the inclusion of the submodel. -/
theorem ordinalRecursion_values_agree {step : Semiformula ℒₛₑₜ ξ 2}
    (hStep : IsLevyFormula.{u,v} 𝚺 1 step)
    (hUnique : ZFFormulaSingleValued.{u,v} step)
    (hTotal : ZFFormulaTotal.{u,v} step)
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (Fsmall : U → U) (Fbig : V → V) (ε : ξ → U)
    (hSmall : ∀ e, Semiformula.Evalm U e ε step ↔ e 0 = Fsmall (e 1))
    (hBig : ∀ e, Semiformula.Evalm V e (fun i ↦ (ε i).val) step ↔
      e 0 = Fbig (e 1)) (α : U) (hα : IsOrdinal α.val) :
    (IsOrdinal.transfiniteRecursionValueFn Fsmall α).val =
      IsOrdinal.transfiniteRecursionValueFn Fbig α.val := by
  have hαSmall : IsOrdinal α := (isOrdinal_subtype_iff hU α).mpr hα
  have hValue : IsOrdinal.IsTransfiniteRecursionValue Fsmall
      (IsOrdinal.transfiniteRecursionValueFn Fsmall α) α := ⟨hαSmall,rfl⟩
  exact ((hStep.ordinalRecursion_graph_absolute hUnique hTotal hU
    Fsmall Fbig ε hSmall hBig _ α).mp hValue).2

end IsLevyFormula
end LO.FirstOrder.SetTheory

