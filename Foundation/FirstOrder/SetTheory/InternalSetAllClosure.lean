module

public import Foundation.FirstOrder.SetTheory.InternalSetFormula
public import Foundation.FirstOrder.SetTheory.InternalSetSyntaxDefinitions
public import Foundation.FirstOrder.SetTheory.RecursionParameterDefinitions

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- The canonical successor/limit step for iterating the native universal
quantifier. The initial code is an explicit native parameter. -/
noncomputable def internalSetAllIterationStep (p r : V) : V :=
  IsOrdinal.SuccLimitRecursionStep p internalSetAll r

def internalSetAllIterationStep.dfn : Semisentence ℒₛₑₜ 3 := f“y p r.
  ((!isEmpty (!domain.dfn r)) ∧ y = p) ∨
  (∃ β, !domain.dfn r = !succ.dfn β ∧
    !internalSetAll.dfn y (!value.dfn r β)) ∨
  ((¬ !isEmpty (!domain.dfn r)) ∧ (∀ β, !domain.dfn r ≠ !succ.dfn β) ∧
    y = !sUnion.dfn (!range.dfn r))”

instance internalSetAllIterationStep.defined :
    ℒₛₑₜ-function₂[V] internalSetAllIterationStep via internalSetAllIterationStep.dfn :=
  ⟨fun v ↦ by
    simpa [internalSetAllIterationStep.dfn, internalSetAllIterationStep,
      isEmpty_iff_eq_empty] using
      (IsOrdinal.succLimitRecursionStep_eq_iff (v 1) internalSetAll (v 2) (v 0)).symm⟩

instance internalSetAllIterationStep.definable :
    ℒₛₑₜ-function₂[V] internalSetAllIterationStep :=
  internalSetAllIterationStep.defined.to_definable

/-- Iterate universal quantification an internally finite number of times.
Only natural stages are used below; no fixed formula is claimed for the
arbitrary default of ordinal recursion outside its ordinal domain. -/
noncomputable def internalSetAllClosure (p k : V) : V :=
  IsOrdinal.transfiniteRecursionValueFnVar internalSetAllIterationStep p k

instance internalSetAllClosure.definable :
    ℒₛₑₜ-function₂[V] internalSetAllClosure :=
  IsOrdinal.transfiniteRecursionValueFnVar_definable
    internalSetAllIterationStep internalSetAllIterationStep.definable

def IsInternalSetAllClosure.dfn : Semisentence ℒₛₑₜ 3 := f“y p k.
  k ∈ !isω ∧
    !(IsOrdinal.IsTransfiniteRecursionValue.parameterDfn internalSetAllIterationStep.dfn)
      y p k”

variable [V ⊧ₘ* 𝗭𝗙]

/-- Guarded exact graph, including internally nonstandard natural stages. -/
def IsInternalSetAllClosure (y p k : V) : Prop :=
  k ∈ (ω : V) ∧ y = internalSetAllClosure p k

instance IsInternalSetAllClosure.defined :
    ℒₛₑₜ-relation₃[V] IsInternalSetAllClosure via IsInternalSetAllClosure.dfn := by
  letI := IsOrdinal.IsTransfiniteRecursionValue.parameter_defined
    (internalSetAllIterationStep (V := V)) internalSetAllIterationStep.dfn
  refine ⟨fun v ↦ ?_⟩
  have hEval : V ⊧/v IsInternalSetAllClosure.dfn ↔
      v 2 ∈ (ω : V) ∧ IsOrdinal (v 2) ∧
        v 0 = internalSetAllClosure (v 1) (v 2) := by
    simp [IsInternalSetAllClosure.dfn, IsOrdinal.IsTransfiniteRecursionValue,
      internalSetAllClosure, IsOrdinal.transfiniteRecursionValueFnVar]
  rw [hEval]
  exact and_congr_right (fun hk ↦ by simp [IsOrdinal.nat hk])

instance IsInternalSetAllClosure.definable :
    ℒₛₑₜ-relation₃[V] IsInternalSetAllClosure :=
  IsInternalSetAllClosure.defined.to_definable

@[simp] theorem internalSetAllClosure_zero (p : V) :
    internalSetAllClosure p 0 = p := by
  unfold internalSetAllClosure IsOrdinal.transfiniteRecursionValueFnVar
    internalSetAllIterationStep
  exact IsOrdinal.succLimitRecursionStep_zero_transfiniteRecursionValueFn
    p internalSetAll (by definability)

theorem internalSetAllClosure_succ (p : V) {k : V} (hk : k ∈ (ω : V)) :
    internalSetAllClosure p (succ k) = internalSetAll (internalSetAllClosure p k) := by
  unfold internalSetAllClosure IsOrdinal.transfiniteRecursionValueFnVar
    internalSetAllIterationStep
  exact IsOrdinal.succLimitRecursionStep_successor_transfiniteRecursionValueFn
    p internalSetAll (by definability) (IsOrdinal.nat hk)

theorem internalSetAllClosure_all (p : V) {k : V} (hk : k ∈ (ω : V)) :
    internalSetAllClosure (internalSetAll p) k = internalSetAll (internalSetAllClosure p k) := by
  have hPredicate : ℒₛₑₜ-predicate[V] (fun k ↦ ∀ p,
      internalSetAllClosure (internalSetAll p) k = internalSetAll (internalSetAllClosure p k)) := by
    definability
  apply naturalNumber_induction (P := fun k ↦ ∀ p,
    internalSetAllClosure (internalSetAll p) k = internalSetAll (internalSetAllClosure p k))
    hPredicate ?_ ?_ k hk p
  · intro q
    simp only [internalSetAllClosure_zero]
  · intro i hi ih q
    simp only [internalSetAllClosure_succ _ hi, ih]

theorem internalSetAllClosure_succ_commute (p : V) {k : V} (hk : k ∈ (ω : V)) :
    internalSetAllClosure p (succ k) = internalSetAllClosure (internalSetAll p) k := by
  rw [internalSetAllClosure_succ p hk, internalSetAllClosure_all p hk]

/-- This is native natural-number induction, not an induction restricted to
quoted standard contexts. Closing all binders preserves the free-name set. -/
theorem IsInternalSetFormula.allClosure {X k p : V} (hp : IsInternalSetFormula X k p) :
    IsInternalSetFormula X 0 (internalSetAllClosure p k) := by
  have hPredicate : ℒₛₑₜ-predicate[V] (fun k ↦ ∀ p,
      IsInternalSetFormula X k p → IsInternalSetFormula X 0 (internalSetAllClosure p k)) := by
    definability
  apply naturalNumber_induction (P := fun k ↦ ∀ p,
    IsInternalSetFormula X k p → IsInternalSetFormula X 0 (internalSetAllClosure p k))
    hPredicate ?_ ?_ k hp.context_mem_omega p hp
  · intro q hq
    simpa only [internalSetAllClosure_zero] using hq
  · intro i hi ih q hq
    rw [internalSetAllClosure_succ_commute q hi]
    exact ih _ (isInternalSetFormula_all_iff.mpr ⟨hi, hq⟩)

/-- Compatibility with the existing external syntax's binder closure. -/
theorem internalSetAllClosure_quoteFormula {ξ : Type*} (freeCode : ξ → V) {n : ℕ}
    (φ : Semiformula ℒₛₑₜ ξ n) :
    internalSetAllClosure (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode freeCode φ) (n : V) =
    SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode freeCode (∀⁰* φ) := by
  induction n with
  | zero =>
    simpa only [allClosure_zero] using internalSetAllClosure_zero (V := V)
      (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode freeCode φ)
  | succ n ih =>
    rw [num_succ_def, internalSetAllClosure_succ_commute _ (ofNat_mem_ω n)]
    exact ih (∀⁰ φ)

end LO.FirstOrder.SetTheory
