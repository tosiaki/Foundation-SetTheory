module

public import Foundation.FirstOrder.SetTheory.InternalGodelExpressionSyntax
public import Foundation.FirstOrder.SetTheory.RankRecursion

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Local native expression parsing. Each test is an exact constructor
equality, so malformed pairs cannot acquire arbitrary extra branches. -/
def internalGodelVariableNode (c : V) : Prop := c = internalGodelVar (kpair.π₂ c)
def internalGodelBinaryNode (c : V) : Prop :=
  c = internalGodelBinary (kpair.π₁ (kpair.π₂ c))
    (kpair.π₁ (kpair.π₂ (kpair.π₂ c))) (kpair.π₂ (kpair.π₂ (kpair.π₂ c)))
def internalGodelUnaryNode (c : V) : Prop :=
  c = internalGodelUnary (kpair.π₁ (kpair.π₂ c)) (kpair.π₂ (kpair.π₂ c))

instance internalGodelVariableNode.definable : ℒₛₑₜ-predicate[V] internalGodelVariableNode := by
  unfold internalGodelVariableNode; definability
instance internalGodelBinaryNode.definable : ℒₛₑₜ-predicate[V] internalGodelBinaryNode := by
  unfold internalGodelBinaryNode; definability
instance internalGodelUnaryNode.definable : ℒₛₑₜ-predicate[V] internalGodelUnaryNode := by
  unfold internalGodelUnaryNode; definability

/-- One total evaluation step. The raw assignment is read only at
variable nodes. Invalid local constructor shapes have the empty default;
invalid operation labels have the explicit defaults of the dispatchers. -/
noncomputable def internalGodelEvalStep (e c h : V) : V := by
  classical
  exact if internalGodelVariableNode c then e ‘ (kpair.π₂ c)
    else if internalGodelBinaryNode c then
      internalGodelBinaryValue (kpair.π₁ (kpair.π₂ c))
        (h ‘ (kpair.π₁ (kpair.π₂ (kpair.π₂ c))))
        (h ‘ (kpair.π₂ (kpair.π₂ (kpair.π₂ c))))
    else if internalGodelUnaryNode c then
      internalGodelUnaryValue (kpair.π₁ (kpair.π₂ c)) (h ‘ (kpair.π₂ (kpair.π₂ c)))
    else ∅

instance internalGodelEvalStep.definable : ℒₛₑₜ-function₃[V] internalGodelEvalStep := by
  have hd : ℒₛₑₜ-relation₄[V] (fun z e c h ↦
      (internalGodelVariableNode c ∧ z = e ‘ (kpair.π₂ c)) ∨
      (¬internalGodelVariableNode c ∧ internalGodelBinaryNode c ∧
        z = internalGodelBinaryValue (kpair.π₁ (kpair.π₂ c))
          (h ‘ (kpair.π₁ (kpair.π₂ (kpair.π₂ c))))
          (h ‘ (kpair.π₂ (kpair.π₂ (kpair.π₂ c))))) ∨
      (¬internalGodelVariableNode c ∧ ¬internalGodelBinaryNode c ∧ internalGodelUnaryNode c ∧
        z = internalGodelUnaryValue (kpair.π₁ (kpair.π₂ c)) (h ‘ (kpair.π₂ (kpair.π₂ c)))) ∨
      (¬internalGodelVariableNode c ∧ ¬internalGodelBinaryNode c ∧
        ¬internalGodelUnaryNode c ∧ z = ∅)) := by definability
  apply hd.of_iff
  intro v
  change v 0 = internalGodelEvalStep (v 1) (v 2) (v 3) ↔ _
  unfold internalGodelEvalStep
  split_ifs <;> simp_all

/-- Genuine internal rank recursion on native set trees. This is total
on all raw codes and raw assignment graphs; no external syntax decoding,
standardness assumption, or semantic-comprehension constructor occurs. -/
noncomputable def internalGodelEval (e c : V) : V :=
  rankRecursion (internalGodelEvalStep e) (by definability) c

instance internalGodelEval.definable : ℒₛₑₜ-function₂[V] internalGodelEval :=
  rankRecursion_parameter_definable internalGodelEvalStep internalGodelEvalStep.definable

/-- The evaluator is certified by an actual internal functional history
on a lower-rank-closed set, including internally nonstandard trees. -/
theorem internalGodelEval_eq_iff (e c z : V) :
    z = internalGodelEval e c ↔ ∃ f : V,
      IsRankRecursionGraph (internalGodelEvalStep e) f ∧ ⟨c,z⟩ₖ ∈ f :=
  rankRecursion_eq_iff _ _ _ _

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem tag_one_ne_zero : (1 : V) ≠ 0 := one_ne_zero
omit [V ⊧ₘ* 𝗭𝗙] in
private theorem tag_two_ne_zero : (2 : V) ≠ 0 :=
  (SetSyntaxQuotation.natCode_eq_iff 2 0).not.mpr (by decide)
omit [V ⊧ₘ* 𝗭𝗙] in
private theorem tag_two_ne_one : (2 : V) ≠ 1 :=
  (SetSyntaxQuotation.natCode_eq_iff 2 1).not.mpr (by decide)

@[simp] theorem internalGodelEval_var (e i : V) :
    internalGodelEval e (internalGodelVar i) = e ‘ i := by
  rw [internalGodelEval,rankRecursion_eq]
  simp [internalGodelEvalStep,internalGodelVariableNode,internalGodelVar]

@[simp] theorem internalGodelEval_binary (e o p q : V) :
    internalGodelEval e (internalGodelBinary o p q) =
      internalGodelBinaryValue o (internalGodelEval e p) (internalGodelEval e q) := by
  rw [internalGodelEval,rankRecursion_eq]
  simp only [internalGodelEvalStep,internalGodelVariableNode,internalGodelBinaryNode,
    internalGodelBinary,internalGodelVar,kpair.π₂_kpair,kpair.π₁_kpair,kpair_iff,
    tag_one_ne_zero,false_and,if_false,if_true]
  exact congrArg₂ (internalGodelBinaryValue o)
    (rankRecursion_history_value (internalGodelEvalStep e) (by definability)
      (rank_lt_internalGodelBinary_left o p q))
    (rankRecursion_history_value (internalGodelEvalStep e) (by definability)
      (rank_lt_internalGodelBinary_right o p q))

@[simp] theorem internalGodelEval_unary (e o p : V) :
    internalGodelEval e (internalGodelUnary o p) =
      internalGodelUnaryValue o (internalGodelEval e p) := by
  rw [internalGodelEval,rankRecursion_eq]
  simp only [internalGodelEvalStep,internalGodelVariableNode,internalGodelBinaryNode,
    internalGodelUnaryNode,internalGodelUnary,internalGodelBinary,internalGodelVar,
    kpair.π₂_kpair,kpair.π₁_kpair,kpair_iff,tag_two_ne_zero,tag_two_ne_one,
    false_and,if_false,true_and,if_true]
  exact congrArg (internalGodelUnaryValue o)
    (rankRecursion_history_value (internalGodelEvalStep e) (by definability)
      (rank_lt_internalGodelUnary o p))

theorem internalGodelEval_of_not_node {c : V}
    (hv : ¬internalGodelVariableNode c) (hb : ¬internalGodelBinaryNode c)
    (hu : ¬internalGodelUnaryNode c) (e : V) : internalGodelEval e c = ∅ := by
  rw [internalGodelEval,rankRecursion_eq]
  simp only [internalGodelEvalStep,hv,hb,hu,if_false]

end LO.FirstOrder.SetTheory
