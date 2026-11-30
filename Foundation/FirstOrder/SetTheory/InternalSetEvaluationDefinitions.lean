module

public import Foundation.FirstOrder.Basic.BinderGraphEvaluation

public import Foundation.FirstOrder.SetTheory.InternalSetFormulaDefinitions
public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionBasicDefinitions
public import Foundation.FirstOrder.SetTheory.RankRecursionDefinitions

@[expose] public section
namespace LO.FirstOrder.SetTheory

def InternalSetAtomicTruth.dfn : Semisentence ℒₛₑₜ 5 := f“E v r t u.
  ((!isEmpty r) ∧ !internalSetTermValue.dfn E v t = !internalSetTermValue.dfn E v u) ∨
  (!((SetCodeExpr.nat 1).name) r ∧ !internalSetTermValue.dfn E v t ∈ !internalSetTermValue.dfn E v u)”

/-- The uniform satisfaction recursion uses no predicate for truth in a
proper class: both the carrier A and the parameter graph E are sets. -/
def InternalSetTruthClause.dfn : Semisentence ℒₛₑₜ 5 := f“A E p h v.
  (∃ r t u, !internalSetRel.dfn p r t u ∧ !InternalSetAtomicTruth.dfn E v r t u) ∨
  (∃ r t u, !internalSetNRel.dfn p r t u ∧ ¬ !InternalSetAtomicTruth.dfn E v r t u) ∨
  !internalSetVerum.dfn p ∨
  (∃ a b, !internalSetAnd.dfn p a b ∧ v ∈ !value.dfn h a ∧ v ∈ !value.dfn h b) ∨
  (∃ a b, !internalSetOr.dfn p a b ∧ (v ∈ !value.dfn h a ∨ v ∈ !value.dfn h b)) ∨
  (∃ a, !internalSetAll.dfn p a ∧
    ∀ x ∈ A, !assignmentPrepend.dfn A (!domain.dfn v) x v ∈ !value.dfn h a) ∨
  (∃ a, !internalSetExs.dfn p a ∧
    ∃ x ∈ A, !assignmentPrepend.dfn A (!domain.dfn v) x v ∈ !value.dfn h a)”

def internalSetTruthStep.dfn : Semisentence ℒₛₑₜ 4 := f“Y q p h.
  ∃ A X E, A = !kpair.π₁.dfn q ∧ X = !kpair.π₁.dfn (!kpair.π₂.dfn q) ∧
    E = !kpair.π₂.dfn (!kpair.π₂.dfn q) ∧
    ∀ v, v ∈ Y ↔ ((∃ n ∈ !isω, v ∈ !function.dfn A n) ∧
      !IsInternalSetFormula.dfn X (!domain.dfn v) p ∧ !InternalSetTruthClause.dfn A E p h v)”

def internalSetTruthAssignments.dfn : Semisentence ℒₛₑₜ 5 := f“Y A X E p.
  !(rankRecursion.parameterDfn internalSetTruthStep.dfn) Y (!kpair.dfn A (!kpair.dfn X E)) p”

def InternalSetEval.dfn : Semisentence ℒₛₑₜ 5 := f“A X E v p.
  v ∈ !internalSetTruthAssignments.dfn A X E p”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

instance InternalSetAtomicTruth.defined :
    Defined (fun e : Fin 5 → V ↦ InternalSetAtomicTruth (e 0) (e 1) (e 2) (e 3) (e 4))
      InternalSetAtomicTruth.dfn :=
  ⟨fun e ↦ by simp [InternalSetAtomicTruth.dfn,InternalSetAtomicTruth,zero_def]⟩

instance InternalSetTruthClause.defined :
    Defined (fun e : Fin 5 → V ↦ InternalSetTruthClause (e 0) (e 1) (e 2) (e 3) (e 4))
      InternalSetTruthClause.dfn := by
  refine ⟨fun e ↦ ?_⟩
  have hAtom (u : Fin 8 → V) :
      V ⊧/u (InternalSetAtomicTruth.dfn.nestFormulae
        ![“#0 = #5”,“#0 = #8”,“#0 = #3”,“#0 = #2”,“#0 = #1”]) ↔
      InternalSetAtomicTruth (u 4) (u 7) (u 2) (u 1) (u 0) := by
    rw [Semiformula.eval_nestFormulae_of_eq ![u 4,u 7,u 2,u 1,u 0] (by simp [Fin.forall_fin_succ])]
    simp
  simp [InternalSetTruthClause.dfn,InternalSetTruthClause,assignmentPrependAtDomain,hAtom]

instance internalSetTruthStep.defined :
    ℒₛₑₜ-function₃[V] internalSetTruthStep via internalSetTruthStep.dfn := by
  refine ⟨fun e ↦ ?_⟩
  have hClause (u : Fin 8 → V) :
      V ⊧/u (InternalSetTruthClause.dfn.nestFormulae
        ![“#0 = #4”,“#0 = #2”,“#0 = #7”,“#0 = #8”,“#0 = #1”]) ↔
      InternalSetTruthClause (u 3) (u 1) (u 6) (u 7) (u 0) := by
    rw [Semiformula.eval_nestFormulae_of_eq ![u 3,u 1,u 6,u 7,u 0] (by simp [Fin.forall_fin_succ])]
    simp
  simp [internalSetTruthStep.dfn,hClause]
  simp only [internalSetTruthStep,mem_ext_iff,mem_sep_iff,
    mem_internalFiniteAssignments_iff_exists,IsInternalAssignment]

instance internalSetTruthAssignments.defined :
    ℒₛₑₜ-function₄[V] internalSetTruthAssignments via internalSetTruthAssignments.dfn := by
  refine ⟨fun e ↦ ?_⟩
  simp [internalSetTruthAssignments.dfn,internalSetTruthAssignments]

instance InternalSetEval.defined :
    Defined (fun e : Fin 5 → V ↦ InternalSetEval (e 0) (e 1) (e 2) (e 3) (e 4))
      InternalSetEval.dfn :=
  ⟨fun e ↦ by simp [InternalSetEval.dfn,InternalSetEval]⟩

end LO.FirstOrder.SetTheory
