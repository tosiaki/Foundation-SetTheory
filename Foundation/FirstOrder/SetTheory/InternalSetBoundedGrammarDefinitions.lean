module

public import Foundation.FirstOrder.SetTheory.InternalSetBoundedStageReflection

@[expose] public section
namespace LO.FirstOrder.SetTheory

def internalSetMembershipBall.dfn : Semisentence ℒₛₑₜ 3 := f“q t p.
  q = !internalSetAll.dfn (!internalSetOr.dfn (!internalSetNRel.dfn (!((SetCodeExpr.nat 1).name))
    (!internalSetBvar.dfn (!isEmpty)) (!internalSetTermShift.dfn t)) p)”

def internalSetMembershipBex.dfn : Semisentence ℒₛₑₜ 3 := f“q t p.
  q = !internalSetExs.dfn (!internalSetAnd.dfn (!internalSetRel.dfn (!((SetCodeExpr.nat 1).name))
    (!internalSetBvar.dfn (!isEmpty)) (!internalSetTermShift.dfn t)) p)”

/-- The rank-recursion table for membership-bounded native grammar, named
by a fixed parameter-free formula. Its depth and contexts are model-finite. -/
def internalBoundedFormulaStep.dfn : Semisentence ℒₛₑₜ 4 := f“Y X p H.
  ∀ n, n ∈ Y ↔ (n ∈ !isω ∧
    (!internalSetFormulaRelClause.dfn X n p ∨ !internalSetFormulaNRelClause.dfn X n p ∨
     !internalSetVerum.dfn p ∨ !internalSetFalsum.dfn p ∨
     (∃ a b, !internalSetAnd.dfn p a b ∧ n ∈ !value.dfn H a ∧ n ∈ !value.dfn H b) ∨
     (∃ a b, !internalSetOr.dfn p a b ∧ n ∈ !value.dfn H a ∧ n ∈ !value.dfn H b) ∨
     (∃ t a, !internalSetMembershipBall.dfn p t a ∧ !IsInternalSetTerm.dfn X n t ∧
       !succ.dfn n ∈ !value.dfn H a) ∨
     (∃ t a, !internalSetMembershipBex.dfn p t a ∧ !IsInternalSetTerm.dfn X n t ∧
       !succ.dfn n ∈ !value.dfn H a)))”

def internalBoundedFormulaContexts.dfn : Semisentence ℒₛₑₜ 3 :=
  rankRecursion.parameterDfn internalBoundedFormulaStep.dfn

def IsInternalBoundedFormula.dfn : Semisentence ℒₛₑₜ 3 := f“X n p.
  n ∈ !internalBoundedFormulaContexts.dfn X p”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

instance internalSetMembershipBall.defined :
    ℒₛₑₜ-function₂[V] internalSetMembershipBall via internalSetMembershipBall.dfn :=
  ⟨fun e ↦ by simp [internalSetMembershipBall.dfn,internalSetMembershipBall,zero_def]⟩

instance internalSetMembershipBex.defined :
    ℒₛₑₜ-function₂[V] internalSetMembershipBex via internalSetMembershipBex.dfn :=
  ⟨fun e ↦ by simp [internalSetMembershipBex.dfn,internalSetMembershipBex,zero_def]⟩

instance internalBoundedFormulaStep.defined :
    ℒₛₑₜ-function₃[V] internalBoundedFormulaStep via internalBoundedFormulaStep.dfn := by
  refine ⟨fun e ↦ ?_⟩
  simp [internalBoundedFormulaStep.dfn]
  simp only [mem_ext_iff,internalBoundedFormulaStep,mem_sep_iff,internalBoundedFormulaStepBody,
    internalSetFormulaAndClause,internalSetFormulaOrClause,internalBoundedFormulaBallClause,internalBoundedFormulaBexClause]

instance internalBoundedFormulaContexts.defined :
    ℒₛₑₜ-function₂[V] internalBoundedFormulaContexts via internalBoundedFormulaContexts.dfn :=
  rankRecursion.parameter_defined internalBoundedFormulaStep internalBoundedFormulaStep.dfn

instance IsInternalBoundedFormula.defined :
    ℒₛₑₜ-relation₃[V] IsInternalBoundedFormula via IsInternalBoundedFormula.dfn :=
  ⟨fun e ↦ by simp [IsInternalBoundedFormula.dfn,IsInternalBoundedFormula]⟩

end LO.FirstOrder.SetTheory
