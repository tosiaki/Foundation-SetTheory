module

public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionBasicDefinitions
public import Foundation.FirstOrder.SetTheory.RecursionParameterDefinitions
public import Foundation.FirstOrder.SetTheory.InternalSetSubstitution

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- The exact one-binder lift, with all native arguments explicit. -/
def internalSetSubstStateStep.dfn : Semisentence ℒₛₑₜ 3 := f“y Y s.
  y = !kpair.dfn (!succ.dfn (!kpair.π₁.dfn s))
    (!kpair.dfn
      (!internalSetBoundLift.dfn Y (!kpair.π₁.dfn s) (!kpair.π₁.dfn (!kpair.π₂.dfn s)))
      (!internalSetShiftMap.dfn Y (!kpair.π₁.dfn s) (!kpair.π₂.dfn (!kpair.π₂.dfn s))))”

/-- The successor/limit stage operation itself is canonical, including on
nonfunctional inputs. Only its transfinite recursion needs an ordinal guard. -/
def internalSetSubstIterationStep.dfn : Semisentence ℒₛₑₜ 3 := f“y q r.
  ((!isEmpty (!domain.dfn r)) ∧ y = !kpair.π₂.dfn q) ∨
  (∃ β, !domain.dfn r = !succ.dfn β ∧
    !internalSetSubstStateStep.dfn y (!kpair.π₁.dfn q) (!value.dfn r β)) ∨
  ((¬ !isEmpty (!domain.dfn r)) ∧ (∀ β, !domain.dfn r ≠ !succ.dfn β) ∧
    y = !sUnion.dfn (!range.dfn r))”

/-- Guarded packed-state graph. Repacking the projections of s is
intentional: it matches the existing unpacked native state operation even
when s is not a well-formed tuple. -/
def IsInternalSetSubstStateValue.dfn : Semisentence ℒₛₑₜ 3 := f“y s k.
  k ∈ !isω ∧
    !(IsOrdinal.IsTransfiniteRecursionValue.parameterDfn internalSetSubstIterationStep.dfn)
      y (!kpair.dfn (!kpair.π₁.dfn s)
        (!kpair.dfn (!kpair.π₁.dfn (!kpair.π₂.dfn s))
          (!kpair.dfn (!kpair.π₁.dfn (!kpair.π₂.dfn (!kpair.π₂.dfn s)))
            (!kpair.π₂.dfn (!kpair.π₂.dfn (!kpair.π₂.dfn s)))))) k”

def IsInternalSetSubstBoundPackedAtValue.dfn : Semisentence ℒₛₑₜ 3 := f“y s k.
  ∃ v, !IsInternalSetSubstStateValue.dfn v s k ∧
    y = !kpair.π₁.dfn (!kpair.π₂.dfn v)”

def IsInternalSetSubstFreePackedAtValue.dfn : Semisentence ℒₛₑₜ 3 := f“y s k.
  ∃ v, !IsInternalSetSubstStateValue.dfn v s k ∧
    y = !kpair.π₂.dfn (!kpair.π₂.dfn v)”

def IsInternalSetSubstTermPackedAtValue.dfn : Semisentence ℒₛₑₜ 4 := f“y s k t.
  ∃ b f, !IsInternalSetSubstBoundPackedAtValue.dfn b s k ∧
    !IsInternalSetSubstFreePackedAtValue.dfn f s k ∧ !internalSetTermSubst.dfn y b f t”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

instance internalSetSubstStateStep.defined :
    ℒₛₑₜ-function₂[V] internalSetSubstStateStep via internalSetSubstStateStep.dfn :=
  ⟨fun v ↦ by simp [internalSetSubstStateStep.dfn, internalSetSubstStateStep]⟩

instance internalSetSubstIterationStep.defined :
    ℒₛₑₜ-function₂[V] internalSetSubstIterationStep via internalSetSubstIterationStep.dfn :=
  ⟨fun v ↦ by
    simpa [internalSetSubstIterationStep.dfn, internalSetSubstIterationStep,
      isEmpty_iff_eq_empty] using
      (IsOrdinal.succLimitRecursionStep_eq_iff (kpair.π₂ (v 1))
        (internalSetSubstStateStep (kpair.π₁ (v 1))) (v 2) (v 0)).symm⟩

variable [V ⊧ₘ* 𝗭𝗙]

def IsInternalSetSubstStateValue (y s k : V) : Prop :=
  k ∈ (ω : V) ∧ y = internalSetSubstState (kpair.π₁ s) (kpair.π₁ (kpair.π₂ s))
    (kpair.π₁ (kpair.π₂ (kpair.π₂ s))) (kpair.π₂ (kpair.π₂ (kpair.π₂ s))) k

def IsInternalSetSubstBoundPackedAtValue (y s k : V) : Prop :=
  k ∈ (ω : V) ∧ y = internalSetSubstBoundPackedAt s k

def IsInternalSetSubstFreePackedAtValue (y s k : V) : Prop :=
  k ∈ (ω : V) ∧ y = internalSetSubstFreePackedAt s k

def IsInternalSetSubstTermPackedAtValue (y s k t : V) : Prop :=
  k ∈ (ω : V) ∧ y = internalSetSubstTermPackedAt s k t

instance IsInternalSetSubstStateValue.defined :
    ℒₛₑₜ-relation₃[V] IsInternalSetSubstStateValue via IsInternalSetSubstStateValue.dfn := by
  letI := IsOrdinal.IsTransfiniteRecursionValue.parameter_defined
    (internalSetSubstIterationStep (V := V)) internalSetSubstIterationStep.dfn
  refine ⟨fun v ↦ ?_⟩
  have hEval : V ⊧/v IsInternalSetSubstStateValue.dfn ↔
      v 2 ∈ (ω : V) ∧ IsOrdinal (v 2) ∧
        v 0 = internalSetSubstState (kpair.π₁ (v 1)) (kpair.π₁ (kpair.π₂ (v 1)))
          (kpair.π₁ (kpair.π₂ (kpair.π₂ (v 1))))
          (kpair.π₂ (kpair.π₂ (kpair.π₂ (v 1)))) (v 2) := by
    simp [IsInternalSetSubstStateValue.dfn, IsOrdinal.IsTransfiniteRecursionValue,
      internalSetSubstState, IsOrdinal.transfiniteRecursionValueFnVar]
  rw [hEval]
  exact and_congr_right (fun hk ↦ by simp [IsOrdinal.nat hk])

instance IsInternalSetSubstBoundPackedAtValue.defined :
    ℒₛₑₜ-relation₃[V] IsInternalSetSubstBoundPackedAtValue
      via IsInternalSetSubstBoundPackedAtValue.dfn :=
  ⟨fun v ↦ by
    simp [IsInternalSetSubstBoundPackedAtValue.dfn, IsInternalSetSubstStateValue,
      IsInternalSetSubstBoundPackedAtValue, internalSetSubstBoundPackedAt,
      internalSetSubstBoundAt, and_assoc]⟩

instance IsInternalSetSubstFreePackedAtValue.defined :
    ℒₛₑₜ-relation₃[V] IsInternalSetSubstFreePackedAtValue
      via IsInternalSetSubstFreePackedAtValue.dfn :=
  ⟨fun v ↦ by
    simp [IsInternalSetSubstFreePackedAtValue.dfn, IsInternalSetSubstStateValue,
      IsInternalSetSubstFreePackedAtValue, internalSetSubstFreePackedAt,
      internalSetSubstFreeAt, and_assoc]⟩

instance IsInternalSetSubstTermPackedAtValue.defined :
    ℒₛₑₜ-relation₄[V] IsInternalSetSubstTermPackedAtValue
      via IsInternalSetSubstTermPackedAtValue.dfn :=
  ⟨fun v ↦ by
    simp [IsInternalSetSubstTermPackedAtValue.dfn, IsInternalSetSubstBoundPackedAtValue,
      IsInternalSetSubstFreePackedAtValue, IsInternalSetSubstTermPackedAtValue,
      internalSetSubstTermPackedAt, and_assoc]⟩

end LO.FirstOrder.SetTheory
