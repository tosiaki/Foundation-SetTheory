module

public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionStateDefinitions
public import Foundation.FirstOrder.SetTheory.RankRecursionDefinitions
public import Foundation.FirstOrder.Basic.BinderGraphEvaluation

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-! Fixed graph formulas for native simultaneous substitution. Only the
internally natural binder depths used by substitution are named in its
ordinal-recursive state. The step returns the entire omega-indexed table,
so the subsequent rank-recursive operation has a total fixed graph. -/

/-- The exact raw projection/tag step, restricted to native natural depths.
The clauses include malformed payloads and the actual empty-set default;
this is not merely a graph on well-formed syntax. -/
def IsInternalSetSubstStepAtValue.dfn : Semisentence ℒₛₑₜ 5 := f“y s p h k.
  k ∈ !isω ∧ ∃ t a z0 z1 z2 z3 z4 z5 z6 z7,
    !kpair.π₁.dfn t p ∧ !kpair.π₂.dfn a p ∧
    !((SetCodeExpr.nat 0).name) z0 ∧ !((SetCodeExpr.nat 1).name) z1 ∧
    !((SetCodeExpr.nat 2).name) z2 ∧ !((SetCodeExpr.nat 3).name) z3 ∧
    !((SetCodeExpr.nat 4).name) z4 ∧ !((SetCodeExpr.nat 5).name) z5 ∧
    !((SetCodeExpr.nat 6).name) z6 ∧ !((SetCodeExpr.nat 7).name) z7 ∧ (
      (t = z0 ∧ ∃ v w,
        !IsInternalSetSubstTermPackedAtValue.dfn v s k
          (!kpair.π₁.dfn (!kpair.π₂.dfn (!kpair.π₂.dfn a))) ∧
        !IsInternalSetSubstTermPackedAtValue.dfn w s k
          (!kpair.π₁.dfn (!kpair.π₂.dfn (!kpair.π₂.dfn (!kpair.π₂.dfn a)))) ∧
        !internalSetRel.dfn y (!kpair.π₁.dfn (!kpair.π₂.dfn a)) v w) ∨
      (t = z1 ∧ ∃ v w,
        !IsInternalSetSubstTermPackedAtValue.dfn v s k
          (!kpair.π₁.dfn (!kpair.π₂.dfn (!kpair.π₂.dfn a))) ∧
        !IsInternalSetSubstTermPackedAtValue.dfn w s k
          (!kpair.π₁.dfn (!kpair.π₂.dfn (!kpair.π₂.dfn (!kpair.π₂.dfn a)))) ∧
        !internalSetNRel.dfn y (!kpair.π₁.dfn (!kpair.π₂.dfn a)) v w) ∨
      (t = z2 ∧ !internalSetVerum.dfn y) ∨
      (t = z3 ∧ !internalSetFalsum.dfn y) ∨
      (t = z4 ∧ !internalSetAnd.dfn y
        (!value.dfn (!value.dfn h (!kpair.π₁.dfn a)) k)
        (!value.dfn (!value.dfn h (!kpair.π₂.dfn a)) k)) ∨
      (t = z5 ∧ !internalSetOr.dfn y
        (!value.dfn (!value.dfn h (!kpair.π₁.dfn a)) k)
        (!value.dfn (!value.dfn h (!kpair.π₂.dfn a)) k)) ∨
      (t = z6 ∧ !internalSetAll.dfn y (!value.dfn (!value.dfn h a) (!succ.dfn k))) ∨
      (t = z7 ∧ !internalSetExs.dfn y (!value.dfn (!value.dfn h a) (!succ.dfn k))) ∨
      (t ≠ z0 ∧ t ≠ z1 ∧ t ≠ z2 ∧ t ≠ z3 ∧
        t ≠ z4 ∧ t ≠ z5 ∧ t ≠ z6 ∧ t ≠ z7 ∧ !isEmpty y))”

/-- The step table is total: it records exactly one output at each
internal natural depth, and does not inspect any off-domain state value. -/
def internalSetSubstStep.dfn : Semisentence ℒₛₑₜ 4 := f“z s p h.
  ∀ a, a ∈ z ↔ ∃ k y, k ∈ !isω ∧ !kpair.dfn a k y ∧
    !IsInternalSetSubstStepAtValue.dfn y s p h k”

/-- Rank-recursion graph for the total native substitution table. -/
def internalSetSubstTable.dfn : Semisentence ℒₛₑₜ 3 :=
  rankRecursion.parameterDfn internalSetSubstStep.dfn

def internalSetSubstPackedAt.dfn : Semisentence ℒₛₑₜ 4 := f“y s k p.
  !value.dfn y (!internalSetSubstTable.dfn s p) k”

def internalSetSubstAt.dfn : Semisentence ℒₛₑₜ 7 := f“y Y m b f k p.
  !internalSetSubstPackedAt.dfn y (!kpair.dfn Y (!kpair.dfn m (!kpair.dfn b f))) k p”

def internalSetSubst.dfn : Semisentence ℒₛₑₜ 6 := f“y Y m b f p.
  ∃ z, !((SetCodeExpr.nat 0).name) z ∧
    !internalSetSubstPackedAt.dfn y (!kpair.dfn Y (!kpair.dfn m (!kpair.dfn b f))) z p”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

def IsInternalSetSubstStepAtValue (y s p h k : V) : Prop :=
  k ∈ (ω : V) ∧ y = internalSetSubstStepAt s p h k

instance IsInternalSetSubstStepAtValue.defined :
    Defined (L := ℒₛₑₜ)
      (fun v : Fin 5 → V ↦ IsInternalSetSubstStepAtValue (v 0) (v 1) (v 2) (v 3) (v 4))
      IsInternalSetSubstStepAtValue.dfn := by
  refine ⟨fun v ↦ ?_⟩
  classical
  simp [IsInternalSetSubstStepAtValue.dfn, IsInternalSetSubstTermPackedAtValue,
    IsInternalSetSubstStepAtValue]
  by_cases hk : v 4 ∈ (ω : V)
  · simp only [hk, true_and]
    unfold internalSetSubstStepAt
    split_ifs <;> simp_all
  · simp [hk]

instance internalSetSubstStep.defined :
    ℒₛₑₜ-function₃[V] internalSetSubstStep via internalSetSubstStep.dfn := by
  refine ⟨fun v ↦ ?_⟩
  have hNest (a k y : V) :
      Semiformula.Eval (standardStructure V) (y :> k :> a :> v) Empty.elim
          (IsInternalSetSubstStepAtValue.dfn.nestFormulae
            ![“#0 = #1”, “#0 = #5”, “#0 = #6”, “#0 = #7”, “#0 = #2”]) ↔
        IsInternalSetSubstStepAtValue y (v 1) (v 2) (v 3) k := by
    rw [Semiformula.eval_nestFormulae_of_eq ![y, v 1, v 2, v 3, k]
      (by simp [Fin.forall_fin_succ])]
    simp
  simp [internalSetSubstStep.dfn, hNest, IsInternalSetSubstStepAtValue]
  simp only [mem_ext_iff, internalSetSubstStep, mem_classFunctionRestriction]
  simp [and_comm]

instance internalSetSubstTable.defined :
    ℒₛₑₜ-function₂[V] internalSetSubstTable via internalSetSubstTable.dfn := by
  unfold internalSetSubstTable internalSetSubstTable.dfn
  infer_instance

instance internalSetSubstPackedAt.defined :
    ℒₛₑₜ-function₃[V] internalSetSubstPackedAt via internalSetSubstPackedAt.dfn :=
  ⟨fun v ↦ by simp [internalSetSubstPackedAt.dfn, internalSetSubstPackedAt]⟩

instance internalSetSubstAt.defined :
    DefinedFunction (L := ℒₛₑₜ)
      (fun v : Fin 6 → V ↦ internalSetSubstAt (v 0) (v 1) (v 2) (v 3) (v 4) (v 5))
      internalSetSubstAt.dfn :=
  ⟨fun v ↦ by simp [internalSetSubstAt.dfn, internalSetSubstAt]⟩

instance internalSetSubst.defined :
    ℒₛₑₜ-function₅[V] internalSetSubst via internalSetSubst.dfn :=
  ⟨fun v ↦ by simp [internalSetSubst.dfn, internalSetSubst, internalSetSubstAt]⟩

end LO.FirstOrder.SetTheory
