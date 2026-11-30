module

public import Foundation.FirstOrder.SetTheory.InternalGodelParameterAmalgamation
public import Foundation.FirstOrder.SetTheory.InternalGodelReindexing
public import Foundation.FirstOrder.SetTheory.InternalGodelLocalEvaluation
public import Foundation.FirstOrder.SetTheory.LevyGodelClosure

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A single native depth step. A binary node takes the maximum of the
two depths (union of natural ordinals), not their sum. Variables have
depth zero. The value off the grammar is immaterial. -/
noncomputable def internalGodelExpressionDepthStep (c h : V) : V := by
  classical
  exact if internalGodelBinaryNode c then
    succ ((h ‘ (kpair.π₁ (kpair.π₂ (kpair.π₂ c)))) ∪
      (h ‘ (kpair.π₂ (kpair.π₂ (kpair.π₂ c)))))
    else if internalGodelUnaryNode c then succ (h ‘ (kpair.π₂ (kpair.π₂ c))) else 0

instance internalGodelExpressionDepthStep.definable :
    ℒₛₑₜ-function₂[V] internalGodelExpressionDepthStep := by
  have h : ℒₛₑₜ-relation₃[V] (fun z c h ↦
      (internalGodelBinaryNode c ∧
        z = succ ((h ‘ (kpair.π₁ (kpair.π₂ (kpair.π₂ c)))) ∪
          (h ‘ (kpair.π₂ (kpair.π₂ (kpair.π₂ c)))))) ∨
      (¬ internalGodelBinaryNode c ∧ internalGodelUnaryNode c ∧
        z = succ (h ‘ (kpair.π₂ (kpair.π₂ c)))) ∨
      (¬ internalGodelBinaryNode c ∧ ¬ internalGodelUnaryNode c ∧ z = 0)) := by
    definability
  apply h.of_iff
  intro v
  change v 0 = internalGodelExpressionDepthStep (v 1) (v 2) ↔ _
  unfold internalGodelExpressionDepthStep
  split_ifs <;> simp_all

/-- Native nesting depth, defined by rank recursion on the actual code.
This includes internally nonstandard finite syntax. -/
noncomputable def internalGodelExpressionDepth (c : V) : V :=
  rankRecursion internalGodelExpressionDepthStep internalGodelExpressionDepthStep.definable c

instance internalGodelExpressionDepth.definable :
    ℒₛₑₜ-function₁[V] internalGodelExpressionDepth := by
  unfold internalGodelExpressionDepth
  infer_instance

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem depth_tag_zero_ne_one : (0 : V) ≠ 1 := by
  exact (SetSyntaxQuotation.natCode_eq_iff 0 1).not.mpr (by decide)

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem depth_tag_zero_ne_two : (0 : V) ≠ 2 := by
  exact (SetSyntaxQuotation.natCode_eq_iff 0 2).not.mpr (by decide)

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem depth_tag_two_ne_one : (2 : V) ≠ 1 := by
  exact (SetSyntaxQuotation.natCode_eq_iff 2 1).not.mpr (by decide)

@[simp] theorem internalGodelExpressionDepth_var (i : V) :
    internalGodelExpressionDepth (internalGodelVar i) = 0 := by
  have hb : ¬ internalGodelBinaryNode (internalGodelVar i) := by
    intro h
    unfold internalGodelBinaryNode internalGodelVar internalGodelBinary at h
    exact depth_tag_zero_ne_one (kpair_inj h).1
  have hu : ¬ internalGodelUnaryNode (internalGodelVar i) := by
    intro h
    unfold internalGodelUnaryNode internalGodelVar internalGodelUnary at h
    exact depth_tag_zero_ne_two (kpair_inj h).1
  rw [internalGodelExpressionDepth,rankRecursion_eq,internalGodelExpressionDepthStep,
    if_neg hb,if_neg hu]

@[simp] theorem internalGodelExpressionDepth_binary (o c d : V) :
    internalGodelExpressionDepth (internalGodelBinary o c d) =
      succ (internalGodelExpressionDepth c ∪ internalGodelExpressionDepth d) := by
  have hb : internalGodelBinaryNode (internalGodelBinary o c d) := by
    simp only [internalGodelBinaryNode,internalGodelBinary,kpair.π₁_kpair,kpair.π₂_kpair]
  let I := classFunctionRestriction internalGodelExpressionDepth internalGodelExpressionDepth.definable
    (cumulativeHierarchy (rank (internalGodelBinary o c d)))
  have hl : I ‘ c = internalGodelExpressionDepth c :=
    rankRecursion_history_value _ _ (rank_lt_internalGodelBinary_left o c d)
  have hr : I ‘ d = internalGodelExpressionDepth d :=
    rankRecursion_history_value _ _ (rank_lt_internalGodelBinary_right o c d)
  rw [internalGodelExpressionDepth,rankRecursion_eq]
  change internalGodelExpressionDepthStep (internalGodelBinary o c d) I = _
  rw [internalGodelExpressionDepthStep,if_pos hb]
  simp only [internalGodelBinary,kpair.π₁_kpair,kpair.π₂_kpair,hl,hr]

@[simp] theorem internalGodelExpressionDepth_unary (o c : V) :
    internalGodelExpressionDepth (internalGodelUnary o c) = succ (internalGodelExpressionDepth c) := by
  have hb : ¬ internalGodelBinaryNode (internalGodelUnary o c) := by
    intro h
    unfold internalGodelBinaryNode internalGodelUnary internalGodelBinary at h
    exact depth_tag_two_ne_one (kpair_inj h).1
  have hu : internalGodelUnaryNode (internalGodelUnary o c) := by
    simp only [internalGodelUnaryNode,internalGodelUnary,kpair.π₁_kpair,kpair.π₂_kpair]
  let I := classFunctionRestriction internalGodelExpressionDepth internalGodelExpressionDepth.definable
    (cumulativeHierarchy (rank (internalGodelUnary o c)))
  have h : I ‘ c = internalGodelExpressionDepth c :=
    rankRecursion_history_value _ _ (rank_lt_internalGodelUnary o c)
  rw [internalGodelExpressionDepth,rankRecursion_eq]
  change internalGodelExpressionDepthStep (internalGodelUnary o c) I = _
  rw [internalGodelExpressionDepthStep,if_neg hb,if_pos hu]
  simp only [internalGodelUnary,kpair.π₂_kpair,h]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem depth_union_mem_omega {a b : V} (ha : a ∈ (ω : V)) (hb : b ∈ (ω : V)) :
    a ∪ b ∈ (ω : V) := by
  letI := IsOrdinal.nat ha
  letI := IsOrdinal.nat hb
  rcases IsOrdinal.mem_trichotomy (α := a) (β := b) with hab | rfl | hba
  · have hSub : a ⊆ b := IsOrdinal.subset_iff.mpr (Or.inr hab)
    have hEq : a ∪ b = b := subset_antisymm (fun x hx ↦
      (mem_union_iff.mp hx).elim (hSub x) id) (subset_union_right a b)
    exact hEq.symm ▸ hb
  · simpa using ha
  · have hSub : b ⊆ a := IsOrdinal.subset_iff.mpr (Or.inr hba)
    have hEq : a ∪ b = a := subset_antisymm (fun x hx ↦
      (mem_union_iff.mp hx).elim id (hSub x)) (subset_union_left a b)
    exact hEq.symm ▸ ha

theorem internalGodelExpressionDepth_mem_omega {n c : V}
    (hc : IsInternalGodelExpression n c) : internalGodelExpressionDepth c ∈ (ω : V) := by
  apply IsInternalGodelExpression.induction
    (fun _ c ↦ internalGodelExpressionDepth c ∈ (ω : V)) (by definability) ?_ ?_ ?_ hc
  · intro n i hn hi
    rw [internalGodelExpressionDepth_var]
    exact zero_mem_ω
  · intro n o p q ho hp hq ihp ihq
    rw [internalGodelExpressionDepth_binary]
    exact ω_succ_closed (depth_union_mem_omega ihp ihq)
  · intro n o p ho hp ihp
    rw [internalGodelExpressionDepth_unary]
    exact ω_succ_closed ihp

/-- Reindexing changes parameter names but never changes the closure
round measured by the expression's syntax. -/
theorem internalGodelExpressionDepth_reindex {n c σ : V}
    (hc : IsInternalGodelExpression n c) :
    internalGodelExpressionDepth (internalGodelReindex σ c) = internalGodelExpressionDepth c := by
  apply IsInternalGodelExpression.induction
    (fun _ c ↦ internalGodelExpressionDepth (internalGodelReindex σ c) = internalGodelExpressionDepth c)
    (by definability) ?_ ?_ ?_ hc
  · intro n i hn hi
    simp only [internalGodelReindex_var,internalGodelExpressionDepth_var]
  · intro n o p q ho hp hq ihp ihq
    simp only [internalGodelReindex_binary,internalGodelExpressionDepth_binary,ihp,ihq]
  · intro n o p ho hp ihp
    simp only [internalGodelReindex_unary,internalGodelExpressionDepth_unary,ihp]

private theorem depth_stage_mono {S a b : V} (ha : a ∈ (ω : V)) (hb : b ∈ (ω : V))
    (hle : a ⊆ b) : godelClosureStage S a ⊆ godelClosureStage S b := by
  letI := IsOrdinal.nat ha
  letI := IsOrdinal.nat hb
  rcases IsOrdinal.subset_iff.mp hle with rfl | hab
  · exact subset_refl _
  · exact godelClosureStage_mono hb hab

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem depth_succ_mono {a b : V} (ha : a ∈ (ω : V)) (hb : b ∈ (ω : V))
    (hle : a ⊆ b) : succ a ⊆ succ b := by
  letI := IsOrdinal.nat ha
  letI := IsOrdinal.nat hb
  rcases IsOrdinal.subset_iff.mp hle with rfl | hab
  · exact subset_refl _
  · exact subset_trans (IsOrdinal.succ_subset_of_mem hab)
      (fun _ hx ↦ mem_succ_iff.mpr (Or.inr hx))

/-- Every typed expression evaluates in the closure round given by its
native nesting depth, if all inputs are in the seed. -/
theorem internalGodelEval_mem_closureStage_expressionDepth {S n c e : V}
    (hc : IsInternalGodelExpression n c) (he : ∀ i ∈ n, e ‘ i ∈ S) :
    internalGodelEval e c ∈ godelClosureStage S (internalGodelExpressionDepth c) := by
  have hAll : ∀ e : V, (∀ i ∈ n, e ‘ i ∈ S) →
      internalGodelEval e c ∈ godelClosureStage S (internalGodelExpressionDepth c) := by
    apply IsInternalGodelExpression.induction (fun n c ↦ ∀ e, (∀ i ∈ n, e ‘ i ∈ S) →
      internalGodelEval e c ∈ godelClosureStage S (internalGodelExpressionDepth c))
      (by definability) ?_ ?_ ?_ hc
    · intro n i hn hi e he
      simpa only [internalGodelEval_var,internalGodelExpressionDepth_var,godelClosureStage_zero] using he i hi
    · intro n o p q ho hp hq ihp ihq e he
      have hP := internalGodelExpressionDepth_mem_omega hp
      have hQ := internalGodelExpressionDepth_mem_omega hq
      let j := internalGodelExpressionDepth p ∪ internalGodelExpressionDepth q
      have hj := depth_union_mem_omega hP hQ
      have hLp : internalGodelEval e p ∈ godelClosureStage S j :=
        depth_stage_mono hP hj (subset_union_left _ _) _ (ihp e he)
      have hRq : internalGodelEval e q ∈ godelClosureStage S j :=
        depth_stage_mono hQ hj (subset_union_right _ _) _ (ihq e he)
      obtain ⟨i,rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
      rw [internalGodelEval_binary,internalGodelExpressionDepth_binary,
        godelClosureStage_succ S hj,internalGodelBinaryValue_fin]
      exact godelBinaryOperation_mem_step i hLp hRq
    · intro n o p ho hp ihp e he
      obtain ⟨i,rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
      rw [internalGodelEval_unary,internalGodelExpressionDepth_unary,
        godelClosureStage_succ S (internalGodelExpressionDepth_mem_omega hp),
        internalGodelUnaryValue_fin]
      exact godelUnaryOperation_mem_step i (ihp e he)
  exact hAll e he

/-- A presentation bounded by one native depth, over the seed consisting
of the carrier and its members. -/
def IsInternalGodelDepthPresentation (A k B : V) : Prop :=
  ∃ n c v : V, IsInternalGodelExpression (succ n) c ∧
    IsInternalAssignment A n v ∧ internalGodelExpressionDepth c ⊆ k ∧
      B = internalGodelEval (internalGodelInputAssignment A n v) c

instance IsInternalGodelDepthPresentation.definable :
    ℒₛₑₜ-relation₃[V] (IsInternalGodelDepthPresentation (V := V)) := by
  unfold IsInternalGodelDepthPresentation
  definability

/-- Exactly the outputs of native expressions of depth at most k
occur in closure round k. In particular the first round containing a
value is its minimum possible presentation depth. -/
theorem mem_godelClosureStage_iff_internalGodelDepthPresentation {A k B : V}
    (hk : k ∈ (ω : V)) :
    B ∈ godelClosureStage (A ∪ ({A} : V)) k ↔ IsInternalGodelDepthPresentation A k B := by
  constructor
  · have hAll : ∀ k ∈ (ω : V), ∀ B ∈ godelClosureStage (A ∪ ({A} : V)) k,
        IsInternalGodelDepthPresentation A k B := by
      apply naturalNumber_induction (P := fun k ↦ ∀ B ∈ godelClosureStage (A ∪ ({A} : V)) k,
        IsInternalGodelDepthPresentation A k B) (by definability)
      · intro B hB
        rw [godelClosureStage_zero,mem_union_iff] at hB
        rcases hB with hB | hA
        · let v := assignmentPrepend A 0 B ∅
          have hv : IsInternalAssignment A (succ 0) v := (IsInternalAssignment.empty A).prepend hB
          have h0 : (0 : V) ∈ succ (0 : V) := mem_succ_self _
          refine ⟨succ 0,internalGodelVar (succ 0),v,isInternalGodelExpression_var_iff.mpr
            ⟨ω_succ_closed hv.1,mem_succ_self _⟩,hv,?_,?_⟩
          · rw [internalGodelExpressionDepth_var]
          · rw [internalGodelEval_var,internalGodelInputAssignment_succ hv h0,
              assignmentPrepend_zero (IsInternalAssignment.empty A) hB]
        · have hEq := mem_singleton_iff.mp hA
          subst B
          have hv := IsInternalAssignment.empty A
          refine ⟨0,internalGodelVar 0,∅,isInternalGodelExpression_var_iff.mpr
            ⟨ω_succ_closed zero_mem_ω,mem_succ_self _⟩,hv,?_,?_⟩
          · rw [internalGodelExpressionDepth_var]
          · rw [internalGodelEval_var,internalGodelInputAssignment_zero hv]
      · intro j hj ih B hB
        rw [godelClosureStage_succ _ hj,mem_godelClosureStep] at hB
        rcases hB with hOld | ⟨x,hx,y,hy,i,rfl⟩ | ⟨x,hx,i,rfl⟩
        · obtain ⟨n,c,v,hc,hv,hD,hEq⟩ := ih B hOld
          exact ⟨n,c,v,hc,hv,fun a ha ↦ mem_succ_iff.mpr (Or.inr (hD a ha)),hEq⟩
        · obtain ⟨n,c,v,hc,hv,hC,rfl⟩ := ih x hx
          obtain ⟨m,d,w,hd,hw,hD,rfl⟩ := ih y hy
          obtain ⟨l,u,ρ,χ,hu,hρ,hχ,hρEq,hχEq⟩ := hv.amalgamate_godelInputs hw
          let o : V := (i.val : V)
          have ho : o ∈ (5 : V) := (mem_natCast_iff_exists_fin 5 _).mpr ⟨i,rfl⟩
          refine ⟨l,internalGodelBinary o (internalGodelReindex ρ c) (internalGodelReindex χ d),
            u,isInternalGodelExpression_binary_iff.mpr
              ⟨ho,hc.reindex (ω_succ_closed hu.1) hρ,hd.reindex (ω_succ_closed hu.1) hχ⟩,hu,?_,?_⟩
          · rw [internalGodelExpressionDepth_binary,internalGodelExpressionDepth_reindex hc,
              internalGodelExpressionDepth_reindex hd]
            apply depth_succ_mono (depth_union_mem_omega
              (internalGodelExpressionDepth_mem_omega hc) (internalGodelExpressionDepth_mem_omega hd)) hj
            intro a ha
            exact (mem_union_iff.mp ha).elim (hC a) (hD a)
          · rw [internalGodelEval_binary,hc.eval_reindex (fun i hi ↦ (hρEq i hi).symm),
              hd.eval_reindex (fun i hi ↦ (hχEq i hi).symm),internalGodelBinaryValue_fin]
        · obtain ⟨n,c,v,hc,hv,hD,rfl⟩ := ih x hx
          let o : V := (i.val : V)
          have ho : o ∈ (5 : V) := (mem_natCast_iff_exists_fin 5 _).mpr ⟨i,rfl⟩
          refine ⟨n,internalGodelUnary o c,v,isInternalGodelExpression_unary_iff.mpr ⟨ho,hc⟩,hv,?_,?_⟩
          · rw [internalGodelExpressionDepth_unary]
            exact depth_succ_mono (internalGodelExpressionDepth_mem_omega hc) hj hD
          · rw [internalGodelEval_unary,internalGodelUnaryValue_fin]
    exact hAll k hk B
  · rintro ⟨n,c,v,hc,hv,hD,rfl⟩
    have hInput := internalGodelInputAssignment_valid hv
    apply depth_stage_mono (internalGodelExpressionDepth_mem_omega hc) hk hD
    apply internalGodelEval_mem_closureStage_expressionDepth hc
    intro i hi
    exact range_subset_of_mem_function hInput.2 _ (value_mem_range hInput.2 hi)

end LO.FirstOrder.SetTheory
