module

public import Foundation.FirstOrder.SetTheory.InternalGodelExpressionEvaluation

@[expose] public section
namespace LO.FirstOrder.SetTheory
open scoped Classical
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Local grammar obligations reference only the actual child histories.
Five binary and five unary labels are allowed; no other operation or
comprehension clause is present. -/
def internalGodelCheckClause (n c h : V) : Prop :=
  (internalGodelVariableNode c ∧ kpair.π₂ c ∈ n) ∨
  (internalGodelBinaryNode c ∧ kpair.π₁ (kpair.π₂ c) ∈ (5 : V) ∧
    h ‘ (kpair.π₁ (kpair.π₂ (kpair.π₂ c))) = 1 ∧
    h ‘ (kpair.π₂ (kpair.π₂ (kpair.π₂ c))) = 1) ∨
  (internalGodelUnaryNode c ∧ kpair.π₁ (kpair.π₂ c) ∈ (5 : V) ∧
    h ‘ (kpair.π₂ (kpair.π₂ c)) = 1)

instance internalGodelCheckClause.definable : ℒₛₑₜ-relation₃[V] internalGodelCheckClause := by
  unfold internalGodelCheckClause; definability

noncomputable def internalGodelCheckStep (n c h : V) : V := by
  classical
  exact if internalGodelCheckClause n c h then 1 else 0

instance internalGodelCheckStep.definable : ℒₛₑₜ-function₃[V] internalGodelCheckStep := by
  have hd : ℒₛₑₜ-relation₄[V] (fun z n c h ↦
    (internalGodelCheckClause n c h ∧ z = 1) ∨
      (¬internalGodelCheckClause n c h ∧ z = 0)) := by definability
  apply hd.of_iff
  intro v
  change v 0 = internalGodelCheckStep (v 1) (v 2) (v 3) ↔ _
  unfold internalGodelCheckStep
  split_ifs <;> simp_all

/-- Total native recognizer, defined by the same internal rank recursion
as evaluation. It includes internally nonstandard finite trees. -/
noncomputable def internalGodelCheck (n c : V) : V :=
  rankRecursion (internalGodelCheckStep n) (by definability) c

instance internalGodelCheck.definable : ℒₛₑₜ-function₂[V] internalGodelCheck :=
  rankRecursion_parameter_definable internalGodelCheckStep internalGodelCheckStep.definable

/-- All native finite input arities and all valid native expression trees,
not merely the range of any external quotation function. -/
def IsInternalGodelExpression (n c : V) : Prop :=
  n ∈ (ω : V) ∧ internalGodelCheck n c = 1

instance IsInternalGodelExpression.definable : ℒₛₑₜ-relation[V] IsInternalGodelExpression := by
  unfold IsInternalGodelExpression; definability

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem tag_two_ne_zero : (2 : V) ≠ 0 :=
  (SetSyntaxQuotation.natCode_eq_iff 2 0).not.mpr (by decide)
omit [V ⊧ₘ* 𝗭𝗙] in
private theorem tag_two_ne_one : (2 : V) ≠ 1 :=
  (SetSyntaxQuotation.natCode_eq_iff 2 1).not.mpr (by decide)

@[simp] theorem internalGodelCheck_var (n i : V) :
    internalGodelCheck n (internalGodelVar i) = if i ∈ n then 1 else 0 := by
  classical
  rw [internalGodelCheck,rankRecursion_eq]
  simp [internalGodelCheckStep,internalGodelCheckClause,internalGodelVariableNode,
    internalGodelBinaryNode,internalGodelUnaryNode,internalGodelVar,internalGodelBinary,
    internalGodelUnary,Ne.symm (tag_two_ne_zero (V := V))]

@[simp] theorem internalGodelCheck_binary (n o p q : V) :
    internalGodelCheck n (internalGodelBinary o p q) =
      if o ∈ (5 : V) ∧ internalGodelCheck n p = 1 ∧ internalGodelCheck n q = 1 then 1 else 0 := by
  classical
  rw [internalGodelCheck,rankRecursion_eq]
  simp only [internalGodelCheckStep,internalGodelCheckClause,internalGodelVariableNode,
    internalGodelBinaryNode,internalGodelUnaryNode,internalGodelBinary,internalGodelVar,
    internalGodelUnary,kpair.π₂_kpair,kpair.π₁_kpair,kpair_iff,one_ne_zero,
    Ne.symm (tag_two_ne_one (V := V)),false_and,false_or,or_false,true_and]
  exact congrArg₂ (fun a b : V ↦ if o ∈ (5 : V) ∧ a = 1 ∧ b = 1 then (1 : V) else 0)
    (rankRecursion_history_value (internalGodelCheckStep n) (by definability)
      (rank_lt_internalGodelBinary_left o p q))
    (rankRecursion_history_value (internalGodelCheckStep n) (by definability)
      (rank_lt_internalGodelBinary_right o p q))

@[simp] theorem internalGodelCheck_unary (n o p : V) :
    internalGodelCheck n (internalGodelUnary o p) =
      if o ∈ (5 : V) ∧ internalGodelCheck n p = 1 then 1 else 0 := by
  classical
  rw [internalGodelCheck,rankRecursion_eq]
  simp only [internalGodelCheckStep,internalGodelCheckClause,internalGodelVariableNode,
    internalGodelBinaryNode,internalGodelUnaryNode,internalGodelUnary,internalGodelVar,
    internalGodelBinary,kpair.π₂_kpair,kpair.π₁_kpair,kpair_iff,
    tag_two_ne_zero (V := V),tag_two_ne_one (V := V),false_and,false_or,
    true_and]
  exact congrArg (fun a : V ↦ if o ∈ (5 : V) ∧ a = 1 then (1 : V) else 0)
    (rankRecursion_history_value (internalGodelCheckStep n) (by definability)
      (rank_lt_internalGodelUnary o p))

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem if_one_zero_eq_one (P : Prop) [Decidable P] :
    (if P then (1 : V) else 0) = 1 ↔ P := by
  by_cases h : P <;> simp [h,zero_ne_one]

theorem IsInternalGodelExpression.arity_mem_omega {n c : V}
    (hc : IsInternalGodelExpression n c) : n ∈ (ω : V) := hc.1

@[simp] theorem isInternalGodelExpression_var_iff {n i : V} :
    IsInternalGodelExpression n (internalGodelVar i) ↔ n ∈ (ω : V) ∧ i ∈ n := by
  classical
  simp only [IsInternalGodelExpression,internalGodelCheck_var,if_one_zero_eq_one]

@[simp] theorem isInternalGodelExpression_binary_iff {n o p q : V} :
    IsInternalGodelExpression n (internalGodelBinary o p q) ↔
      o ∈ (5 : V) ∧ IsInternalGodelExpression n p ∧ IsInternalGodelExpression n q := by
  classical
  simp only [IsInternalGodelExpression,internalGodelCheck_binary,if_one_zero_eq_one]
  tauto

@[simp] theorem isInternalGodelExpression_unary_iff {n o p : V} :
    IsInternalGodelExpression n (internalGodelUnary o p) ↔
      o ∈ (5 : V) ∧ IsInternalGodelExpression n p := by
  classical
  simp only [IsInternalGodelExpression,internalGodelCheck_unary,if_one_zero_eq_one]
  tauto

theorem IsInternalGodelExpression.cases {n c : V} (hc : IsInternalGodelExpression n c) :
    (∃ i ∈ n, c = internalGodelVar i) ∨
      (∃ o ∈ (5 : V), ∃ p q, c = internalGodelBinary o p q ∧
        IsInternalGodelExpression n p ∧ IsInternalGodelExpression n q) ∨
      (∃ o ∈ (5 : V), ∃ p, c = internalGodelUnary o p ∧ IsInternalGodelExpression n p) := by
  have hCheck := hc.2
  rw [internalGodelCheck,rankRecursion_eq] at hCheck
  have hClause : internalGodelCheckClause n c
      (classFunctionRestriction (rankRecursion (internalGodelCheckStep n) (by definability))
        (rankRecursion.definable _ _) (cumulativeHierarchy (rank c))) :=
    (if_one_zero_eq_one _).mp hCheck
  rcases hClause with ⟨hv,hi⟩ | ⟨hb,ho,_⟩ | ⟨hu,ho,_⟩
  · exact Or.inl ⟨_,hi,hv⟩
  · have hChildren := isInternalGodelExpression_binary_iff.mp (hb ▸ hc)
    exact Or.inr (Or.inl ⟨_,ho,_,_,hb,hChildren.2⟩)
  · have hChild := isInternalGodelExpression_unary_iff.mp (hu ▸ hc)
    exact Or.inr (Or.inr ⟨_,ho,_,hu,hChild.2⟩)

/-- Native structural induction requires a definable induction property.
It therefore uses internal Foundation, not external well-foundedness of
the model's membership relation or standardness of expression depth. -/
theorem IsInternalGodelExpression.induction (P : V → V → Prop)
    (hP : ℒₛₑₜ-relation[V] P)
    (hVar : ∀ n i, n ∈ (ω : V) → i ∈ n → P n (internalGodelVar i))
    (hBinary : ∀ n o p q, o ∈ (5 : V) → IsInternalGodelExpression n p →
      IsInternalGodelExpression n q → P n p → P n q → P n (internalGodelBinary o p q))
    (hUnary : ∀ n o p, o ∈ (5 : V) → IsInternalGodelExpression n p →
      P n p → P n (internalGodelUnary o p))
    {n c : V} (hc : IsInternalGodelExpression n c) : P n c := by
  letI := hP
  have hAll : ∀ c : V, True → ∀ n, IsInternalGodelExpression n c → P n c := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun c ↦ ∀ n, IsInternalGodelExpression n c → P n c) (by definability)
    intro c _ ih n hc
    rcases hc.cases with ⟨i,hi,rfl⟩ | ⟨o,ho,p,q,rfl,hp,hq⟩ | ⟨o,ho,p,rfl,hp⟩
    · exact hVar n i hc.1 hi
    · exact hBinary n o p q ho hp hq
        (ih p trivial (rank_lt_internalGodelBinary_left o p q) n hp)
        (ih q trivial (rank_lt_internalGodelBinary_right o p q) n hq)
    · exact hUnary n o p ho hp (ih p trivial (rank_lt_internalGodelUnary o p) n hp)
  exact hAll c trivial n hc

/-- Enlarging a native finite input context preserves the same code. -/
theorem IsInternalGodelExpression.mono_arity {n m c : V}
    (hc : IsInternalGodelExpression n c) (hm : m ∈ (ω : V)) (hnm : n ⊆ m) :
    IsInternalGodelExpression m c := by
  have hAll : ∀ n c : V, IsInternalGodelExpression n c →
      ∀ m, m ∈ (ω : V) → n ⊆ m → IsInternalGodelExpression m c := by
    intro n c hc
    apply IsInternalGodelExpression.induction
      (fun n c ↦ ∀ m, m ∈ (ω : V) → n ⊆ m → IsInternalGodelExpression m c)
      (by definability) ?_ ?_ ?_ hc
    · intro n i _hn hi m hm hnm
      exact isInternalGodelExpression_var_iff.mpr ⟨hm,hnm i hi⟩
    · intro n o p q ho _hp _hq ihp ihq m hm hnm
      exact isInternalGodelExpression_binary_iff.mpr ⟨ho,ihp m hm hnm,ihq m hm hnm⟩
    · intro n o p ho _hp ihp m hm hnm
      exact isInternalGodelExpression_unary_iff.mpr ⟨ho,ihp m hm hnm⟩
  exact hAll n c hc m hm hnm

/-- Valid expressions read exactly their native input context. The raw
assignment graphs may differ everywhere else and need not be functions. -/
theorem IsInternalGodelExpression.eval_congr {n c e f : V}
    (hc : IsInternalGodelExpression n c) (hValues : ∀ i ∈ n, e ‘ i = f ‘ i) :
    internalGodelEval e c = internalGodelEval f c := by
  have hAll : ∀ n c : V, IsInternalGodelExpression n c → ∀ e f,
      (∀ i ∈ n, e ‘ i = f ‘ i) → internalGodelEval e c = internalGodelEval f c := by
    intro n c hc
    apply IsInternalGodelExpression.induction
      (fun n c ↦ ∀ e f, (∀ i ∈ n, e ‘ i = f ‘ i) → internalGodelEval e c = internalGodelEval f c)
      (by definability) ?_ ?_ ?_ hc
    · intro n i _hn hi e f hValues
      simpa only [internalGodelEval_var] using hValues i hi
    · intro n o p q _ho _hp _hq ihp ihq e f hValues
      simpa only [internalGodelEval_binary] using
        congrArg₂ (internalGodelBinaryValue o) (ihp e f hValues) (ihq e f hValues)
    · intro n o p _ho _hp ihp e f hValues
      simpa only [internalGodelEval_unary] using
        congrArg (internalGodelUnaryValue o) (ihp e f hValues)
  exact hAll n c hc e f hValues

end LO.FirstOrder.SetTheory
