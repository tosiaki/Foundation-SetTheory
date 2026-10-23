module

public import Foundation.FirstOrder.SetTheory.InternalSetSyntaxDefinitions
public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionLift
public import Foundation.FirstOrder.SetTheory.InternalSetSyntacticOperations

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-! Fixed output-first graph formulas for nonrecursive substitution data.
All formulas describe the actual total operations, without native grammar
or functionhood assumptions on their arguments. -/

def internalSetTermValue.dfn : Semisentence ℒₛₑₜ 4 := f“y ε v t.
  ∃ z, !((SetCodeExpr.nat 0).name) z ∧ (
    ((!kpair.π₁.dfn t = z) ∧ y = !value.dfn v (!kpair.π₂.dfn t)) ∨
    ((!kpair.π₁.dfn t ≠ z) ∧ y = !value.dfn ε (!kpair.π₂.dfn t)))”

def internalSetTermSubst.dfn : Semisentence ℒₛₑₜ 4 := f“y b f t.
  !internalSetTermValue.dfn y f b t”

/-- Every grammatical term already lies in the original bounding product,
so membership in the term set can be stated directly by the fixed grammar. -/
def internalSetTerms.dfn : Semisentence ℒₛₑₜ 3 := f“T X n.
  ∀ t, t ∈ T ↔ !IsInternalSetTerm.dfn X n t”

def internalSetTermShift.dfn : Semisentence ℒₛₑₜ 2 := f“y t.
  ∃ z, !((SetCodeExpr.nat 0).name) z ∧ (
    ((!kpair.π₁.dfn t = z) ∧ !internalSetBvar.dfn y (!succ.dfn (!kpair.π₂.dfn t))) ∨
    ((!kpair.π₁.dfn t ≠ z) ∧ !internalSetFvar.dfn y (!kpair.π₂.dfn t)))”

def internalSetShiftMap.dfn : Semisentence ℒₛₑₜ 4 := f“w Y m s.
  ∀ p, p ∈ w ↔
    p ∈ !prod.dfn (!domain.dfn s) (!internalSetTerms.dfn Y (!succ.dfn m)) ∧
      !kpair.π₂.dfn p = !internalSetTermShift.dfn (!value.dfn s (!kpair.π₁.dfn p))”

def assignmentPrepend.dfn : Semisentence ℒₛₑₜ 5 := f“g A n a v.
  ∃ z, !((SetCodeExpr.nat 0).name) z ∧
    ∀ p, p ∈ g ↔ p ∈ !prod.dfn (!succ.dfn n) A ∧ (
      ((!kpair.π₁.dfn p = z) ∧ !kpair.π₂.dfn p = a) ∨
      ∃ i ∈ n, !kpair.π₁.dfn p = !succ.dfn i ∧ !kpair.π₂.dfn p = !value.dfn v i)”

def internalSetBoundLift.dfn : Semisentence ℒₛₑₜ 4 := f“g Y m b.
  ∃ z, !((SetCodeExpr.nat 0).name) z ∧
    g = !assignmentPrepend.dfn (!internalSetTerms.dfn Y (!succ.dfn m))
      (!domain.dfn b) (!internalSetBvar.dfn z) (!internalSetShiftMap.dfn Y m b)”

def internalSetFreeIdentityMap.dfn : Semisentence ℒₛₑₜ 1 := f“S.
  ∃ z, !((SetCodeExpr.nat 0).name) z ∧
    ∀ p, p ∈ S ↔ p ∈ !prod.dfn (!isω) (!internalSetTerms.dfn (!isω) z) ∧
      !kpair.π₂.dfn p = !internalSetFvar.dfn (!kpair.π₁.dfn p)”

def internalSetFreeShiftMap.dfn : Semisentence ℒₛₑₜ 1 := f“S.
  ∃ z, !((SetCodeExpr.nat 0).name) z ∧
    ∀ p, p ∈ S ↔ p ∈ !prod.dfn (!isω) (!internalSetTerms.dfn (!isω) z) ∧
      !kpair.π₂.dfn p = !internalSetFvar.dfn (!succ.dfn (!kpair.π₁.dfn p))”

def internalSetBoundSingletonMap.dfn : Semisentence ℒₛₑₜ 2 := f“w t.
  ∃ z, !((SetCodeExpr.nat 0).name) z ∧ !singleton.dfn w (!kpair.dfn z t)”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

instance internalSetTermValue.defined :
    ℒₛₑₜ-function₃[V] internalSetTermValue via internalSetTermValue.dfn := by
  refine ⟨fun v ↦ ?_⟩
  classical
  simp [internalSetTermValue.dfn]
  unfold internalSetTermValue
  split_ifs <;> simp_all

instance internalSetTermSubst.defined :
    ℒₛₑₜ-function₃[V] internalSetTermSubst via internalSetTermSubst.dfn :=
  ⟨fun v ↦ by simp [internalSetTermSubst.dfn, internalSetTermSubst]⟩

instance internalSetTerms.defined :
    ℒₛₑₜ-function₂[V] internalSetTerms via internalSetTerms.dfn :=
  ⟨fun v ↦ by
    simp [internalSetTerms.dfn]
    simp [mem_ext_iff]⟩

instance internalSetTermShift.defined :
    ℒₛₑₜ-function₁[V] internalSetTermShift via internalSetTermShift.dfn := by
  refine ⟨fun v ↦ ?_⟩
  classical
  simp [internalSetTermShift.dfn]
  unfold internalSetTermShift
  split_ifs <;> simp_all

instance internalSetShiftMap.defined :
    ℒₛₑₜ-function₃[V] internalSetShiftMap via internalSetShiftMap.dfn :=
  ⟨fun v ↦ by
    simp [internalSetShiftMap.dfn]
    simp [internalSetShiftMap, mem_ext_iff]⟩

instance assignmentPrepend.defined :
    ℒₛₑₜ-function₄[V] assignmentPrepend via assignmentPrepend.dfn :=
  ⟨fun v ↦ by
    simp [assignmentPrepend.dfn]
    simp [assignmentPrepend, mem_ext_iff]⟩

instance internalSetBoundLift.defined :
    ℒₛₑₜ-function₃[V] internalSetBoundLift via internalSetBoundLift.dfn :=
  ⟨fun v ↦ by simp [internalSetBoundLift.dfn, internalSetBoundLift]⟩

instance internalSetFreeIdentityMap.defined :
    ℒₛₑₜ-function₀[V] (internalSetFreeIdentityMap : V) via internalSetFreeIdentityMap.dfn :=
  ⟨fun v ↦ by
    simp [internalSetFreeIdentityMap.dfn]
    simp [internalSetFreeIdentityMap, mem_ext_iff]⟩

instance internalSetFreeShiftMap.defined :
    ℒₛₑₜ-function₀[V] (internalSetFreeShiftMap : V) via internalSetFreeShiftMap.dfn :=
  ⟨fun v ↦ by
    simp [internalSetFreeShiftMap.dfn]
    simp [internalSetFreeShiftMap, mem_ext_iff]⟩

instance internalSetBoundSingletonMap.defined :
    ℒₛₑₜ-function₁[V] internalSetBoundSingletonMap via internalSetBoundSingletonMap.dfn :=
  ⟨fun v ↦ by simp [internalSetBoundSingletonMap.dfn, internalSetBoundSingletonMap]⟩

end LO.FirstOrder.SetTheory
