module

public import Foundation.FirstOrder.SetTheory.InternalGodelExpressionGrammar

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- One step of native variable reindexing. Constructor shapes are rebuilt,
not evaluated. The raw graph `σ` is consulted only at variable nodes;
malformed local shapes have the empty default. -/
noncomputable def internalGodelReindexStep (σ c h : V) : V := by
  classical
  exact if internalGodelVariableNode c then internalGodelVar (σ ‘ (kpair.π₂ c))
    else if internalGodelBinaryNode c then
      internalGodelBinary (kpair.π₁ (kpair.π₂ c))
        (h ‘ (kpair.π₁ (kpair.π₂ (kpair.π₂ c))))
        (h ‘ (kpair.π₂ (kpair.π₂ (kpair.π₂ c))))
    else if internalGodelUnaryNode c then
      internalGodelUnary (kpair.π₁ (kpair.π₂ c)) (h ‘ (kpair.π₂ (kpair.π₂ c)))
    else ∅

instance internalGodelReindexStep.definable :
    ℒₛₑₜ-function₃[V] internalGodelReindexStep := by
  have hd : ℒₛₑₜ-relation₄[V] (fun z σ c h ↦
      (internalGodelVariableNode c ∧ z = internalGodelVar (σ ‘ (kpair.π₂ c))) ∨
      (¬internalGodelVariableNode c ∧ internalGodelBinaryNode c ∧
        z = internalGodelBinary (kpair.π₁ (kpair.π₂ c))
          (h ‘ (kpair.π₁ (kpair.π₂ (kpair.π₂ c))))
          (h ‘ (kpair.π₂ (kpair.π₂ (kpair.π₂ c))))) ∨
      (¬internalGodelVariableNode c ∧ ¬internalGodelBinaryNode c ∧
        internalGodelUnaryNode c ∧ z = internalGodelUnary
          (kpair.π₁ (kpair.π₂ c)) (h ‘ (kpair.π₂ (kpair.π₂ c)))) ∨
      (¬internalGodelVariableNode c ∧ ¬internalGodelBinaryNode c ∧
        ¬internalGodelUnaryNode c ∧ z = ∅)) := by definability
  apply hd.of_iff
  intro v
  change v 0 = internalGodelReindexStep (v 1) (v 2) (v 3) ↔ _
  unfold internalGodelReindexStep
  split_ifs <;> simp_all

/-- Variable renaming by genuine internal rank recursion. The native
arity and depth need not be externally standard. This is total even for
raw graphs that are not functions and raw codes outside the grammar. -/
noncomputable def internalGodelReindex (σ c : V) : V :=
  rankRecursion (internalGodelReindexStep σ) (by definability) c

instance internalGodelReindex.definable :
    ℒₛₑₜ-function₂[V] internalGodelReindex :=
  rankRecursion_parameter_definable internalGodelReindexStep
    internalGodelReindexStep.definable

/-- A set-sized native history certifies the complete reindexing value. -/
theorem internalGodelReindex_eq_iff (σ c z : V) :
    z = internalGodelReindex σ c ↔ ∃ f : V,
      IsRankRecursionGraph (internalGodelReindexStep σ) f ∧ ⟨c,z⟩ₖ ∈ f :=
  rankRecursion_eq_iff _ _ _ _

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem tag_two_ne_zero : (2 : V) ≠ 0 :=
  (SetSyntaxQuotation.natCode_eq_iff 2 0).not.mpr (by decide)
omit [V ⊧ₘ* 𝗭𝗙] in
private theorem tag_two_ne_one : (2 : V) ≠ 1 :=
  (SetSyntaxQuotation.natCode_eq_iff 2 1).not.mpr (by decide)

@[simp] theorem internalGodelReindex_var (σ i : V) :
    internalGodelReindex σ (internalGodelVar i) = internalGodelVar (σ ‘ i) := by
  rw [internalGodelReindex,rankRecursion_eq]
  simp [internalGodelReindexStep,internalGodelVariableNode,internalGodelVar]

@[simp] theorem internalGodelReindex_binary (σ o p q : V) :
    internalGodelReindex σ (internalGodelBinary o p q) =
      internalGodelBinary o (internalGodelReindex σ p) (internalGodelReindex σ q) := by
  rw [internalGodelReindex,rankRecursion_eq]
  simp only [internalGodelReindexStep,internalGodelVariableNode,internalGodelBinaryNode,
    internalGodelBinary,internalGodelVar,kpair.π₂_kpair,kpair.π₁_kpair,kpair_iff,
    one_ne_zero,false_and,if_false,if_true]
  simpa only [true_and] using And.intro
    (rankRecursion_history_value (internalGodelReindexStep σ) (by definability)
      (rank_lt_internalGodelBinary_left o p q))
    (rankRecursion_history_value (internalGodelReindexStep σ) (by definability)
      (rank_lt_internalGodelBinary_right o p q))

@[simp] theorem internalGodelReindex_unary (σ o p : V) :
    internalGodelReindex σ (internalGodelUnary o p) =
      internalGodelUnary o (internalGodelReindex σ p) := by
  rw [internalGodelReindex,rankRecursion_eq]
  simp only [internalGodelReindexStep,internalGodelVariableNode,internalGodelBinaryNode,
    internalGodelUnaryNode,internalGodelUnary,internalGodelBinary,internalGodelVar,
    kpair.π₂_kpair,kpair.π₁_kpair,kpair_iff,tag_two_ne_zero,tag_two_ne_one,
    false_and,if_false,true_and,if_true]
  exact rankRecursion_history_value (internalGodelReindexStep σ) (by definability)
    (rank_lt_internalGodelUnary o p)

theorem internalGodelReindex_of_not_node {c : V}
    (hv : ¬internalGodelVariableNode c) (hb : ¬internalGodelBinaryNode c)
    (hu : ¬internalGodelUnaryNode c) (σ : V) : internalGodelReindex σ c = ∅ := by
  rw [internalGodelReindex,rankRecursion_eq]
  simp only [internalGodelReindexStep,hv,hb,hu,if_false]

/-- Pointwise context preservation suffices: unused parts of the raw
reindexing graph are irrelevant, and no functional-graph hypothesis is needed. -/
theorem IsInternalGodelExpression.reindex_of_values {n m c σ : V}
    (hc : IsInternalGodelExpression n c) (hm : m ∈ (ω : V))
    (hValues : ∀ i ∈ n, σ ‘ i ∈ m) :
    IsInternalGodelExpression m (internalGodelReindex σ c) := by
  have hAll : ∀ n c : V, IsInternalGodelExpression n c → ∀ m σ,
      m ∈ (ω : V) → (∀ i ∈ n, σ ‘ i ∈ m) →
      IsInternalGodelExpression m (internalGodelReindex σ c) := by
    intro n c hc
    apply IsInternalGodelExpression.induction
      (fun n c ↦ ∀ m σ, m ∈ (ω : V) → (∀ i ∈ n, σ ‘ i ∈ m) →
        IsInternalGodelExpression m (internalGodelReindex σ c))
      (by definability) ?_ ?_ ?_ hc
    · intro n i _hn hi m σ hm hValues
      simpa only [internalGodelReindex_var,isInternalGodelExpression_var_iff] using
        And.intro hm (hValues i hi)
    · intro n o p q ho _hp _hq ihp ihq m σ hm hValues
      simpa only [internalGodelReindex_binary,isInternalGodelExpression_binary_iff] using
        And.intro ho (And.intro (ihp m σ hm hValues) (ihq m σ hm hValues))
    · intro n o p ho _hp ihp m σ hm hValues
      simpa only [internalGodelReindex_unary,isInternalGodelExpression_unary_iff] using
        And.intro ho (ihp m σ hm hValues)
  exact hAll n c hc m σ hm hValues

/-- The usual native function formulation of context reindexing. -/
theorem IsInternalGodelExpression.reindex {n m c σ : V}
    (hc : IsInternalGodelExpression n c) (hm : m ∈ (ω : V)) (hσ : σ ∈ m ^ n) :
    IsInternalGodelExpression m (internalGodelReindex σ c) :=
  hc.reindex_of_values hm
    (fun _i hi ↦ range_subset_of_mem_function hσ _ (value_mem_range hσ hi))

/-- Evaluation commutes with native reindexing whenever the two raw
environments agree after reindexing on the source context. -/
theorem IsInternalGodelExpression.eval_reindex {n c σ e f : V}
    (hc : IsInternalGodelExpression n c)
    (hValues : ∀ i ∈ n, e ‘ i = f ‘ (σ ‘ i)) :
    internalGodelEval f (internalGodelReindex σ c) = internalGodelEval e c := by
  have hAll : ∀ n c : V, IsInternalGodelExpression n c → ∀ σ e f,
      (∀ i ∈ n, e ‘ i = f ‘ (σ ‘ i)) →
      internalGodelEval f (internalGodelReindex σ c) = internalGodelEval e c := by
    intro n c hc
    apply IsInternalGodelExpression.induction
      (fun n c ↦ ∀ σ e f, (∀ i ∈ n, e ‘ i = f ‘ (σ ‘ i)) →
        internalGodelEval f (internalGodelReindex σ c) = internalGodelEval e c)
      (by definability) ?_ ?_ ?_ hc
    · intro n i _hn hi σ e f hValues
      simpa only [internalGodelReindex_var,internalGodelEval_var] using (hValues i hi).symm
    · intro n o p q _ho _hp _hq ihp ihq σ e f hValues
      simpa only [internalGodelReindex_binary,internalGodelEval_binary] using
        congrArg₂ (internalGodelBinaryValue o) (ihp σ e f hValues) (ihq σ e f hValues)
    · intro n o p _ho _hp ihp σ e f hValues
      simpa only [internalGodelReindex_unary,internalGodelEval_unary] using
        congrArg (internalGodelUnaryValue o) (ihp σ e f hValues)
  exact hAll n c hc σ e f hValues

/-- Reindexing reads only variable indices in the native source context. -/
theorem IsInternalGodelExpression.reindex_congr {n c σ τ : V}
    (hc : IsInternalGodelExpression n c) (hValues : ∀ i ∈ n, σ ‘ i = τ ‘ i) :
    internalGodelReindex σ c = internalGodelReindex τ c := by
  have hAll : ∀ n c : V, IsInternalGodelExpression n c → ∀ σ τ,
      (∀ i ∈ n, σ ‘ i = τ ‘ i) → internalGodelReindex σ c = internalGodelReindex τ c := by
    intro n c hc
    apply IsInternalGodelExpression.induction
      (fun n c ↦ ∀ σ τ, (∀ i ∈ n, σ ‘ i = τ ‘ i) →
        internalGodelReindex σ c = internalGodelReindex τ c)
      (by definability) ?_ ?_ ?_ hc
    · intro n i _hn hi σ τ hValues
      simpa only [internalGodelReindex_var] using congrArg internalGodelVar (hValues i hi)
    · intro n o p q _ho _hp _hq ihp ihq σ τ hValues
      simpa only [internalGodelReindex_binary] using
        congrArg₂ (internalGodelBinary o) (ihp σ τ hValues) (ihq σ τ hValues)
    · intro n o p _ho _hp ihp σ τ hValues
      simpa only [internalGodelReindex_unary] using
        congrArg (internalGodelUnary o) (ihp σ τ hValues)
  exact hAll n c hc σ τ hValues

/-- A raw graph acting identically on the context leaves the syntax unchanged. -/
theorem IsInternalGodelExpression.reindex_eq_self {n c σ : V}
    (hc : IsInternalGodelExpression n c) (hValues : ∀ i ∈ n, σ ‘ i = i) :
    internalGodelReindex σ c = c := by
  have hAll : ∀ n c : V, IsInternalGodelExpression n c → ∀ σ,
      (∀ i ∈ n, σ ‘ i = i) → internalGodelReindex σ c = c := by
    intro n c hc
    apply IsInternalGodelExpression.induction
      (fun n c ↦ ∀ σ, (∀ i ∈ n, σ ‘ i = i) → internalGodelReindex σ c = c)
      (by definability) ?_ ?_ ?_ hc
    · intro n i _hn hi σ hValues
      simpa only [internalGodelReindex_var] using congrArg internalGodelVar (hValues i hi)
    · intro n o p q _ho _hp _hq ihp ihq σ hValues
      simpa only [internalGodelReindex_binary] using
        congrArg₂ (internalGodelBinary o) (ihp σ hValues) (ihq σ hValues)
    · intro n o p _ho _hp ihp σ hValues
      simpa only [internalGodelReindex_unary] using
        congrArg (internalGodelUnary o) (ihp σ hValues)
  exact hAll n c hc σ hValues

end LO.FirstOrder.SetTheory
