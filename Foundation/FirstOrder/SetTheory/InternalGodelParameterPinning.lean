module

public import Foundation.FirstOrder.SetTheory.InternalGodelTupleExpressions
public import Foundation.FirstOrder.SetTheory.InternalGodelGeneration

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Intersect a tuple set with the equality of its next parameter-coordinate
and the corresponding native input. This is a fixed ten-operation template,
not an additional expression constructor. -/
noncomputable def internalGodelPinAt (n i c : V) : V :=
  (godelAtomicSieveExpr (V := V) .eq).internalCode
    ![c,internalGodelCoordinateExpr (succ n) (succ i),
      internalGodelBinary 1 c
        (internalGodelBinary 0 (internalGodelVar (succ i)) (internalGodelVar (succ i)))]

instance internalGodelPinAt.definable : ℒₛₑₜ-function₃[V] internalGodelPinAt := by
  have hf₁ : Language.DefinableFunction ℒₛₑₜ
      (fun w : Fin 3 → V ↦ internalGodelCoordinateExpr (succ (w 0)) (succ (w 1))) := by
    definability
  have hf₂ : Language.DefinableFunction ℒₛₑₜ
      (fun w : Fin 3 → V ↦ internalGodelBinary 1 (w 2)
        (internalGodelBinary 0 (internalGodelVar (succ (w 1))) (internalGodelVar (succ (w 1))))) := by
    definability
  have h := (godelAtomicSieveExpr (V := V) .eq).internalCode_function_definable
    ![(fun w : Fin 3 → V ↦ w 2),
      (fun w : Fin 3 → V ↦ internalGodelCoordinateExpr (succ (w 0)) (succ (w 1))),
      (fun w : Fin 3 → V ↦ internalGodelBinary 1 (w 2)
        (internalGodelBinary 0 (internalGodelVar (succ (w 1))) (internalGodelVar (succ (w 1)))))]
    (Fin.cases (Language.DefinableFunction.projection 2)
      (Fin.cases hf₁ (Fin.cases hf₂ (fun j ↦ Fin.elim0 j))))
  change Language.DefinableFunction ℒₛₑₜ (fun w : Fin 3 → V ↦ internalGodelPinAt (w 0) (w 1) (w 2))
  convert h using 1
  funext w
  apply congrArg (GodelExpr.internalCode (godelAtomicSieveExpr (V := V) .eq))
  funext j
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k ↦ Fin.elim0 k))) j

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem pin_zero_mem_succ {n : V} (hn : n ∈ (ω : V)) : (0 : V) ∈ succ n := by
  letI := IsOrdinal.nat hn
  have h : (∅ : V) ∈ succ n := IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n,mem_succ_self n⟩
  simpa only [zero_def] using h

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem pin_one_subset_succ {n : V} (hn : n ∈ (ω : V)) : (1 : V) ⊆ succ n := by
  intro x hx
  have hx0 : x = (0 : V) := mem_singleton_iff.mp ((one_def (V := V)) ▸ hx)
  simpa only [hx0] using pin_zero_mem_succ hn

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem pin_succ_mem_succ {n i : V} (hn : n ∈ (ω : V)) (hi : i ∈ n) :
    succ i ∈ succ n := by
  letI := IsOrdinal.nat hn
  letI := IsOrdinal.nat (IsOrdinal.ω.transitive _ hn _ hi)
  exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (IsOrdinal.succ_subset_of_mem hi))

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem pin_opcode (i : Fin 5) : ((i : ℕ) : V) ∈ (5 : V) :=
  (SetSyntaxQuotation.natCode_mem_iff i 5).mpr i.isLt

theorem internalGodelPinAt_valid {n i c : V} (hn : n ∈ (ω : V)) (hi : i ∈ n)
    (hc : IsInternalGodelExpression (succ n) c) :
    IsInternalGodelExpression (succ n) (internalGodelPinAt n i c) := by
  have hv : IsInternalGodelExpression (succ n) (internalGodelVar (succ i)) :=
    isInternalGodelExpression_var_iff.mpr ⟨ω_succ_closed hn,pin_succ_mem_succ hn hi⟩
  have hcoord := (internalGodelCoordinateExpr_valid (ω_succ_closed hn)
    (ω_succ_closed (IsOrdinal.ω.transitive _ hn _ hi))).mono_arity
      (ω_succ_closed hn) (pin_one_subset_succ hn)
  have hsingleton : IsInternalGodelExpression (succ n)
      (internalGodelBinary 0 (internalGodelVar (succ i)) (internalGodelVar (succ i))) :=
    isInternalGodelExpression_binary_iff.mpr ⟨pin_opcode 0,hv,hv⟩
  have hconstant := isInternalGodelExpression_binary_iff.mpr ⟨pin_opcode 1,hc,hsingleton⟩
  exact (godelAtomicSieveExpr (V := V) .eq).internalCode_valid _
    (Fin.cases hc (Fin.cases hcoord (Fin.cases hconstant (fun j ↦ Fin.elim0 j))))

theorem mem_eval_internalGodelPinAt {n i c : V}
    (hn : n ∈ (ω : V)) (hi : i ∈ n) (env : V)
    (hSub : internalGodelEval env c ⊆ internalGodelTupleProduct (succ n) (env ‘ (0 : V))) (z : V) :
    z ∈ internalGodelEval env (internalGodelPinAt n i c) ↔
      z ∈ internalGodelEval env c ∧ internalGodelTupleRead (succ i) z = env ‘ (succ i) := by
  have hcoord (x : V) :
      ⟨z,x⟩ₖ ∈ internalGodelEval env (internalGodelCoordinateExpr (succ n) (succ i)) ↔
        z ∈ internalGodelTupleProduct (succ n) (env ‘ (0 : V)) ∧
          x = internalGodelTupleRead (succ i) z := by
    rw [mem_eval_internalGodelCoordinateExpr (ω_succ_closed hn) (pin_succ_mem_succ hn hi)]
    constructor
    · rintro ⟨t,ht,h⟩
      obtain ⟨rfl,rfl⟩ := kpair_inj h
      exact ⟨ht,rfl⟩
    · rintro ⟨hz,rfl⟩
      exact ⟨z,hz,rfl⟩
  rw [internalGodelPinAt,GodelExpr.eval_internalCode]
  have hValues : (fun k : Fin 3 ↦ internalGodelEval env
      (![c,internalGodelCoordinateExpr (succ n) (succ i),
        internalGodelBinary 1 c (internalGodelBinary 0
          (internalGodelVar (succ i)) (internalGodelVar (succ i)))] k)) =
      ![internalGodelEval env c,
        internalGodelEval env (internalGodelCoordinateExpr (succ n) (succ i)),
        internalGodelEval env c ×ˢ ({env ‘ (succ i)} : V)] := by
    funext k
    cases k using Fin.cases with
    | zero => rfl
    | succ k =>
      cases k using Fin.cases with
      | zero => rfl
      | succ k =>
        cases k using Fin.cases with
        | zero =>
          change internalGodelEval env (internalGodelBinary 1 c
            (internalGodelBinary 0 (internalGodelVar (succ i)) (internalGodelVar (succ i)))) = _
          rw [internalGodelEval_binary,internalGodelBinaryValue_one,
            internalGodelEval_binary,internalGodelBinaryValue_zero,internalGodelEval_var]
          congr 1
        | succ k => exact Fin.elim0 k
  rw [hValues,mem_eval_godelAtomicSieveExpr]
  change (z ∈ internalGodelEval env c ∧ ∃ x y,
    ⟨z,x⟩ₖ ∈ internalGodelEval env (internalGodelCoordinateExpr (succ n) (succ i)) ∧
    ⟨z,y⟩ₖ ∈ internalGodelEval env c ×ˢ ({env ‘ (succ i)} : V) ∧ x = y) ↔ _
  simp only [hcoord,kpair_mem_iff,mem_singleton_iff]
  constructor
  · rintro ⟨hz,x,y,⟨_,hx⟩,⟨_,hy⟩,hxy⟩
    exact ⟨hz,hx.symm.trans (hxy.trans hy)⟩
  · rintro ⟨hz,heq⟩
    exact ⟨hz,internalGodelTupleRead (succ i) z,env ‘ (succ i),
      ⟨hSub z hz,rfl⟩,⟨hz,rfl⟩,heq⟩

/-- The loop state stores both the native position and the fully expanded
expression code. No syntax-depth or standardness assumption is made. -/
noncomputable def internalGodelPinStep (n s : V) : V :=
  ⟨succ (kpair.π₁ s),internalGodelPinAt n (kpair.π₁ s) (kpair.π₂ s)⟩ₖ

instance internalGodelPinStep.definable : ℒₛₑₜ-function₂[V] internalGodelPinStep := by
  unfold internalGodelPinStep
  definability

noncomputable def internalGodelPinState (n i c : V) : V :=
  (omegaClassIteration (internalGodelPinStep n) (by definability) (⟨(0 : V),c⟩ₖ : V)) ‘ i

instance internalGodelPinState.definable : ℒₛₑₜ-function₃[V] internalGodelPinState := by
  let H : V → V → V := fun n s ↦ omegaClassIteration (internalGodelPinStep n) (by definability) s
  have hH : ℒₛₑₜ-function₂[V] H :=
    omegaClassIteration_parameter_definable internalGodelPinStep internalGodelPinStep.definable
  letI := hH
  change Language.DefinableFunction ℒₛₑₜ
    (fun w : Fin 3 → V ↦ value (H (w 0) (⟨(0 : V),w 2⟩ₖ : V)) (w 1))
  exact Language.DefinableFunction₂.comp (F := value)
    (Language.DefinableFunction₂.comp (F := H)
      (Language.DefinableFunction.projection 0) (by definability))
    (Language.DefinableFunction.projection 1)

@[simp] theorem internalGodelPinState_zero (n c : V) :
    internalGodelPinState n (0 : V) c = ⟨(0 : V),c⟩ₖ :=
  (omegaClassIteration_spec (internalGodelPinStep n) (by definability) _).2.2.1

theorem internalGodelPinState_succ (n c : V) {i : V} (hi : i ∈ (ω : V)) :
    internalGodelPinState n (succ i) c = internalGodelPinStep n (internalGodelPinState n i c) :=
  (omegaClassIteration_spec (internalGodelPinStep n) (by definability) _).2.2.2 i hi

theorem internalGodelPinState_index (n c : V) {i : V} (hi : i ∈ (ω : V)) :
    kpair.π₁ (internalGodelPinState n i c) = i := by
  have hAll : ∀ i ∈ (ω : V), kpair.π₁ (internalGodelPinState n i c) = i := by
    apply naturalNumber_induction (P := fun i ↦ kpair.π₁ (internalGodelPinState n i c) = i)
      (by definability)
    · simp only [internalGodelPinState_zero,kpair.π₁_kpair]
    · intro j hj ih
      rw [internalGodelPinState_succ n c hj]
      simp only [internalGodelPinStep,kpair.π₁_kpair,ih]
  exact hAll i hi

noncomputable def internalGodelPinPrefix (n i c : V) : V := kpair.π₂ (internalGodelPinState n i c)

instance internalGodelPinPrefix.definable : ℒₛₑₜ-function₃[V] internalGodelPinPrefix := by
  change Language.DefinableFunction ℒₛₑₜ
    (fun w : Fin 3 → V ↦ kpair.π₂ (internalGodelPinState (w 0) (w 1) (w 2)))
  exact Language.DefinableFunction₁.comp (F := kpair.π₂) internalGodelPinState.definable

@[simp] theorem internalGodelPinPrefix_zero (n c : V) :
    internalGodelPinPrefix n (0 : V) c = c := by
  simp only [internalGodelPinPrefix,internalGodelPinState_zero,kpair.π₂_kpair]

theorem internalGodelPinPrefix_succ (n c : V) {i : V} (hi : i ∈ (ω : V)) :
    internalGodelPinPrefix n (succ i) c = internalGodelPinAt n i (internalGodelPinPrefix n i c) := by
  rw [internalGodelPinPrefix,internalGodelPinState_succ n c hi]
  simp only [internalGodelPinStep,kpair.π₂_kpair,internalGodelPinState_index n c hi]
  rfl

theorem internalGodelPinPrefix_valid {n i c : V} (hn : n ∈ (ω : V))
    (hc : IsInternalGodelExpression (succ n) c) (hi : i ∈ (ω : V)) (hin : i ⊆ n) :
    IsInternalGodelExpression (succ n) (internalGodelPinPrefix n i c) := by
  have hAll : ∀ i ∈ (ω : V), i ⊆ n →
      IsInternalGodelExpression (succ n) (internalGodelPinPrefix n i c) := by
    apply naturalNumber_induction (P := fun i ↦ i ⊆ n →
      IsInternalGodelExpression (succ n) (internalGodelPinPrefix n i c)) (by definability)
    · intro _
      simpa only [internalGodelPinPrefix_zero] using hc
    · intro j hj ih hsub
      have hjn : j ∈ n := hsub j (mem_succ_self j)
      rw [internalGodelPinPrefix_succ n c hj]
      apply internalGodelPinAt_valid hn hjn (ih ?_)
      intro x hx
      exact hsub x (mem_succ_iff.mpr (Or.inr hx))
  exact hAll i hi hin

/-- Exact parameter-pinning semantics for any native finite prefix. -/
theorem mem_eval_internalGodelPinPrefix {n i c : V} (hn : n ∈ (ω : V))
    (hi : i ∈ (ω : V)) (hin : i ⊆ n) (env : V)
    (hSub : internalGodelEval env c ⊆ internalGodelTupleProduct (succ n) (env ‘ (0 : V))) (z : V) :
    z ∈ internalGodelEval env (internalGodelPinPrefix n i c) ↔
      z ∈ internalGodelEval env c ∧
        ∀ j ∈ i, internalGodelTupleRead (succ j) z = env ‘ (succ j) := by
  have hAll : ∀ i ∈ (ω : V), i ⊆ n → ∀ z,
      z ∈ internalGodelEval env (internalGodelPinPrefix n i c) ↔
        z ∈ internalGodelEval env c ∧
          ∀ j ∈ i, internalGodelTupleRead (succ j) z = env ‘ (succ j) := by
    apply naturalNumber_induction (P := fun i ↦ i ⊆ n → ∀ z,
      z ∈ internalGodelEval env (internalGodelPinPrefix n i c) ↔
        z ∈ internalGodelEval env c ∧
          ∀ j ∈ i, internalGodelTupleRead (succ j) z = env ‘ (succ j)) (by definability)
    · intro _ z
      rw [internalGodelPinPrefix_zero]
      change _ ↔ _ ∧ ∀ j ∈ (∅ : V), _
      exact ⟨fun hz ↦ ⟨hz,fun j hj ↦ False.elim (not_mem_empty hj)⟩,fun hz ↦ hz.1⟩
    · intro j hj ih hsub z
      have hjsub : j ⊆ n := fun x hx ↦ hsub x (mem_succ_iff.mpr (Or.inr hx))
      have hPrev : internalGodelEval env (internalGodelPinPrefix n j c) ⊆
          internalGodelTupleProduct (succ n) (env ‘ (0 : V)) :=
        fun t ht ↦ hSub t ((ih hjsub t).mp ht).1
      rw [internalGodelPinPrefix_succ n c hj,
        mem_eval_internalGodelPinAt hn (hsub j (mem_succ_self j)) env hPrev z,ih hjsub z]
      constructor
      · rintro ⟨⟨hz,hOld⟩,hNew⟩
        refine ⟨hz,fun k hk ↦ ?_⟩
        rcases mem_succ_iff.mp hk with rfl | hk
        · exact hNew
        · exact hOld k hk
      · rintro ⟨hz,hAll⟩
        exact ⟨⟨hz,fun k hk ↦ hAll k (mem_succ_iff.mpr (Or.inr hk))⟩,
          hAll j (mem_succ_self j)⟩
  exact hAll i hi hin z

end LO.FirstOrder.SetTheory
