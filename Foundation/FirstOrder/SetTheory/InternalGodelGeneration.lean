module

public import Foundation.FirstOrder.SetTheory.GodelInternalTemplates
public import Foundation.FirstOrder.SetTheory.GodelExternalDefinability
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- The first native input is the carrier itself. The other inputs are
its element-parameters. The enlarged assignment carrier is only used
to store this input tuple; it is not the structure in which Def is evaluated. -/
noncomputable def internalGodelInputAssignment (A n v : V) : V :=
  assignmentPrepend (A ∪ ({A} : V)) n A v

instance internalGodelInputAssignment.definable :
    ℒₛₑₜ-function₃[V] (internalGodelInputAssignment (V := V)) := by
  change Language.DefinableFunction ℒₛₑₜ
    (fun w : Fin 3 → V ↦ assignmentPrepend (w 0 ∪ ({w 0} : V)) (w 1) (w 0) (w 2))
  exact Language.DefinableFunction₄.comp (L := ℒₛₑₜ) (M := V) (k := 3)
    (F := assignmentPrepend) (by definability)
    (Language.DefinableFunction.projection 1)
    (Language.DefinableFunction.projection 0)
    (Language.DefinableFunction.projection 2)

private theorem input_assignment_over_enlargement {A n v : V}
    (hv : IsInternalAssignment A n v) :
    IsInternalAssignment (A ∪ ({A} : V)) n v :=
  ⟨hv.1,mem_function_of_mem_function_of_subset hv.2 (subset_union_left A {A})⟩

theorem internalGodelInputAssignment_valid {A n v : V}
    (hv : IsInternalAssignment A n v) :
    IsInternalAssignment (A ∪ ({A} : V)) (succ n) (internalGodelInputAssignment A n v) :=
  (input_assignment_over_enlargement hv).prepend
    (mem_union_iff.mpr (Or.inr (mem_singleton_iff.mpr rfl)))

@[simp] theorem internalGodelInputAssignment_zero {A n v : V}
    (hv : IsInternalAssignment A n v) :
    (internalGodelInputAssignment A n v) ‘ (0 : V) = A :=
  assignmentPrepend_zero (input_assignment_over_enlargement hv)
    (mem_union_iff.mpr (Or.inr (mem_singleton_iff.mpr rfl)))

theorem internalGodelInputAssignment_succ {A n v i : V}
    (hv : IsInternalAssignment A n v) (hi : i ∈ n) :
    (internalGodelInputAssignment A n v) ‘ (succ i) = v ‘ i :=
  assignmentPrepend_succ (input_assignment_over_enlargement hv)
    (mem_union_iff.mpr (Or.inr (mem_singleton_iff.mpr rfl))) hi

variable [V ⊧ₘ* 𝗭𝗙]

/-- Genuine internally finite generation by the ten operations. Both
the input arity and the expression depth may be nonstandard in the
ambient model. There are no comprehension or truth-oracle constructors. -/
def IsInternalGodelGenerated (A B : V) : Prop :=
  ∃ n v c : V, IsInternalAssignment A n v ∧
    IsInternalGodelExpression (succ n) c ∧
      B = internalGodelEval (internalGodelInputAssignment A n v) c

instance IsInternalGodelGenerated.definable :
    ℒₛₑₜ-relation[V] (IsInternalGodelGenerated (V := V)) := by
  unfold IsInternalGodelGenerated
  definability

/-- Native evaluation stays in every definable operation-closed class.
Definability is needed for internal induction on nonstandard codes;
it is not imposed in the external finite-expression closure theorem. -/
theorem IsInternalGodelExpression.eval_mem_definableClass
    {U : V → Prop} (hDef : ℒₛₑₜ-predicate[V] U)
    (hU : IsClosedUnderGodelOperations U)
    {n c : V} (hc : IsInternalGodelExpression n c)
    (e : V) (he : ∀ i ∈ n, U (e ‘ i)) :
    U (internalGodelEval e c) := by
  letI := hDef
  have hAll : ∀ n c : V, IsInternalGodelExpression n c →
      ∀ e, (∀ i ∈ n, U (e ‘ i)) → U (internalGodelEval e c) := by
    intro n c hc
    apply IsInternalGodelExpression.induction
      (fun n c ↦ ∀ e, (∀ i ∈ n, U (e ‘ i)) → U (internalGodelEval e c))
      (by definability) ?_ ?_ ?_ hc
    · intro n i _hn hi e he
      simpa only [internalGodelEval_var] using he i hi
    · intro n o p q ho _hp _hq ihp ihq e he
      have hP := ihp e he
      have hQ := ihq e he
      rw [internalGodelEval_binary]
      obtain ⟨j,rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
      fin_cases j
      · change U (internalGodelBinaryValue (0 : V) (internalGodelEval e p) (internalGodelEval e q))
        rw [internalGodelBinaryValue_zero]
        exact hU.doubleton hP hQ
      · change U (internalGodelBinaryValue (1 : V) (internalGodelEval e p) (internalGodelEval e q))
        rw [internalGodelBinaryValue_one]
        exact hU.prod hP hQ
      · change U (internalGodelBinaryValue (2 : V) (internalGodelEval e p) (internalGodelEval e q))
        rw [internalGodelBinaryValue_two]
        exact hU.membershipRestriction hP hQ
      · change U (internalGodelBinaryValue (3 : V) (internalGodelEval e p) (internalGodelEval e q))
        rw [internalGodelBinaryValue_three]
        exact hU.diff hP hQ
      · change U (internalGodelBinaryValue (4 : V) (internalGodelEval e p) (internalGodelEval e q))
        rw [internalGodelBinaryValue_four]
        exact hU.inter hP hQ
    · intro n o p ho _hp ihp e he
      have hP := ihp e he
      rw [internalGodelEval_unary]
      obtain ⟨j,rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
      fin_cases j
      · change U (internalGodelUnaryValue (0 : V) (internalGodelEval e p))
        rw [internalGodelUnaryValue_zero]
        exact hU.sUnion hP
      · change U (internalGodelUnaryValue (1 : V) (internalGodelEval e p))
        rw [internalGodelUnaryValue_one]
        exact hU.domain hP
      · change U (internalGodelUnaryValue (2 : V) (internalGodelEval e p))
        rw [internalGodelUnaryValue_two]
        exact hU.inverse hP
      · change U (internalGodelUnaryValue (3 : V) (internalGodelEval e p))
        rw [internalGodelUnaryValue_three]
        exact hU.tripleCycle hP
      · change U (internalGodelUnaryValue (4 : V) (internalGodelEval e p))
        rw [internalGodelUnaryValue_four]
        exact hU.tripleSwap hP
  exact hAll n c hc e he

theorem IsInternalGodelGenerated.mem_definableClosedClass
    {A B : V} (h : IsInternalGodelGenerated A B)
    {U : V → Prop} (hDef : ℒₛₑₜ-predicate[V] U)
    (hU : IsClosedUnderGodelOperations U) (hA : U A)
    (hMembers : ∀ x ∈ A, U x) : U B := by
  obtain ⟨n,v,c,hv,hc,rfl⟩ := h
  apply hc.eval_mem_definableClass hDef hU
  intro i hi
  rcases internalAssignmentIndex_cases hv.1 hi with rfl | ⟨j,hj,rfl⟩
  · simpa only [internalGodelInputAssignment_zero hv] using hA
  · rw [internalGodelInputAssignment_succ hv hj]
    exact hMembers _ (range_subset_of_mem_function hv.2 _ (value_mem_range hv.2 hj))

theorem internallyGodelGenerated_self (A : V) :
    IsInternalGodelGenerated A A := by
  refine ⟨0,∅,internalGodelVar 0,IsInternalAssignment.empty A,?_,?_⟩
  · apply isInternalGodelExpression_var_iff.mpr
    exact ⟨ω_succ_closed zero_mem_ω,mem_succ_self 0⟩
  · rw [internalGodelEval_var,internalGodelInputAssignment_zero (IsInternalAssignment.empty A)]

/-- The old externally finite expression construction embeds into the
native one, but native generation is not defined by external quotations. -/
theorem IsExternallyGodelGenerated.internallyGenerated {A B : V}
    (h : IsExternallyGodelGenerated A B) : IsInternalGodelGenerated A B := by
  obtain ⟨n,E,e,he,rfl⟩ := h
  let v := quoteInternalAssignment A e
  have hv : IsInternalAssignment A (n : V) v := quoteInternalAssignment_valid e he
  let c : Fin (n + 1) → V := fun i ↦ internalGodelVar ((i : ℕ) : V)
  have hc : ∀ i, IsInternalGodelExpression (succ (n : V)) (c i) := by
    intro i
    apply isInternalGodelExpression_var_iff.mpr
    refine ⟨ω_succ_closed (ofNat_mem_ω n),?_⟩
    change ((i : ℕ) : V) ∈ ((n + 1 : ℕ) : V)
    exact (mem_natCast_iff_exists_fin (n + 1) _).mpr ⟨i,rfl⟩
  refine ⟨(n : V),v,E.internalCode c,hv,E.internalCode_valid c hc,?_⟩
  rw [E.eval_internalCode]
  have hValues : (fun i ↦ internalGodelEval (internalGodelInputAssignment A (n : V) v) (c i)) =
      (A :> e) := by
    funext i
    change internalGodelEval (internalGodelInputAssignment A (n : V) v)
      (internalGodelVar ((i : ℕ) : V)) = (A :> e) i
    rw [internalGodelEval_var]
    cases i using Fin.cases with
    | zero => exact internalGodelInputAssignment_zero hv
    | succ i =>
      change (internalGodelInputAssignment A (n : V) v) ‘ (((i : ℕ) + 1 : ℕ) : V) = e i
      rw [num_succ_def,internalGodelInputAssignment_succ hv
        ((mem_natCast_iff_exists_fin n _).mpr ⟨i,rfl⟩)]
      exact quoteInternalAssignment_value e he i
  rw [hValues]

end LO.FirstOrder.SetTheory
