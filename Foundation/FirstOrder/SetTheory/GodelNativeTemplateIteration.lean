module

public import Foundation.FirstOrder.SetTheory.GodelInternalTemplates
public import Foundation.FirstOrder.SetTheory.OmegaClassIterationParameters

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- One two-input template step, with its second input fixed. -/
noncomputable def godelTemplateValue (E : GodelExpr (Fin 2)) (p x : V) : V :=
  E.eval ![x,p]

instance godelTemplateValue.definable (E : GodelExpr (Fin 2)) :
    ℒₛₑₜ-function₂[V] (godelTemplateValue (V := V) E) := by
  change Language.DefinableFunction ℒₛₑₜ (fun v : Fin 2 → V ↦ E.eval ![v 1,v 0])
  have h := E.eval_function_definable ![(fun v : Fin 2 → V ↦ v 1),(fun v : Fin 2 → V ↦ v 0)]
    (Fin.cases (Language.DefinableFunction.projection 1)
      (Fin.cases (Language.DefinableFunction.projection 0) (fun i ↦ Fin.elim0 i)))
  convert h using 1
  funext v
  apply congrArg E.eval
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j ↦ Fin.elim0 j)) i

/-- The identical step on native expression codes uses only actual
constructors from the ten-operation grammar. -/
noncomputable def internalGodelTemplateStep (E : GodelExpr (Fin 2)) (p c : V) : V :=
  E.internalCode ![c,p]

instance internalGodelTemplateStep.definable (E : GodelExpr (Fin 2)) :
    ℒₛₑₜ-function₂[V] (internalGodelTemplateStep (V := V) E) := by
  change Language.DefinableFunction ℒₛₑₜ (fun v : Fin 2 → V ↦ E.internalCode ![v 1,v 0])
  have h := E.internalCode_function_definable ![(fun v : Fin 2 → V ↦ v 1),(fun v : Fin 2 → V ↦ v 0)]
    (Fin.cases (Language.DefinableFunction.projection 1)
      (Fin.cases (Language.DefinableFunction.projection 0) (fun i ↦ Fin.elim0 i)))
  convert h using 1
  funext v
  apply congrArg E.internalCode
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j ↦ Fin.elim0 j)) i

variable [V ⊧ₘ* 𝗭𝗙]

/-- Iteration of the actual set operation over the whole native omega. -/
noncomputable def godelTemplateIterate (E : GodelExpr (Fin 2)) (p i x : V) : V :=
  (omegaClassIteration (godelTemplateValue E p) (by definability) x) ‘ i

instance godelTemplateIterate.definable (E : GodelExpr (Fin 2)) :
    ℒₛₑₜ-function₃[V] (godelTemplateIterate (V := V) E) := by
  let H : V → V → V := fun p x ↦
    omegaClassIteration (godelTemplateValue E p) (by definability) x
  have hHistory : ℒₛₑₜ-function₂[V] H :=
    omegaClassIteration_parameter_definable (godelTemplateValue (V := V) E) (godelTemplateValue.definable E)
  letI := hHistory
  change Language.DefinableFunction ℒₛₑₜ (fun v : Fin 3 → V ↦ value (H (v 0) (v 2)) (v 1))
  exact Language.DefinableFunction₂.comp (L := ℒₛₑₜ) (M := V) (k := 3) (F := value)
    (Language.DefinableFunction₂.comp (L := ℒₛₑₜ) (M := V) (k := 3) (F := H)
      (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 2))
    (Language.DefinableFunction.projection 1)

@[simp] theorem godelTemplateIterate_zero (E : GodelExpr (Fin 2)) (p x : V) :
    godelTemplateIterate E p (0 : V) x = x :=
  (omegaClassIteration_spec (godelTemplateValue E p) (by definability) x).2.2.1

theorem godelTemplateIterate_succ (E : GodelExpr (Fin 2))
    (p x : V) {i : V} (hi : i ∈ (ω : V)) :
    godelTemplateIterate E p (succ i) x =
      godelTemplateValue E p (godelTemplateIterate E p i x) :=
  (omegaClassIteration_spec (godelTemplateValue E p) (by definability) x).2.2.2 i hi

/-- An internally finite iteration of template instantiation. There is
no new iteration constructor in the expression language: this function
returns the fully expanded native code after i constructor steps. -/
noncomputable def internalGodelTemplateIterate (E : GodelExpr (Fin 2)) (p i c : V) : V :=
  (omegaClassIteration (internalGodelTemplateStep E p) (by definability) c) ‘ i

instance internalGodelTemplateIterate.definable (E : GodelExpr (Fin 2)) :
    ℒₛₑₜ-function₃[V] (internalGodelTemplateIterate (V := V) E) := by
  let H : V → V → V := fun p x ↦
    omegaClassIteration (internalGodelTemplateStep E p) (by definability) x
  have hHistory : ℒₛₑₜ-function₂[V] H :=
    omegaClassIteration_parameter_definable (internalGodelTemplateStep (V := V) E) (internalGodelTemplateStep.definable E)
  letI := hHistory
  change Language.DefinableFunction ℒₛₑₜ (fun v : Fin 3 → V ↦ value (H (v 0) (v 2)) (v 1))
  exact Language.DefinableFunction₂.comp (L := ℒₛₑₜ) (M := V) (k := 3) (F := value)
    (Language.DefinableFunction₂.comp (L := ℒₛₑₜ) (M := V) (k := 3) (F := H)
      (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 2))
    (Language.DefinableFunction.projection 1)

@[simp] theorem internalGodelTemplateIterate_zero (E : GodelExpr (Fin 2)) (p c : V) :
    internalGodelTemplateIterate E p (0 : V) c = c :=
  (omegaClassIteration_spec (internalGodelTemplateStep E p) (by definability) c).2.2.1

theorem internalGodelTemplateIterate_succ (E : GodelExpr (Fin 2))
    (p c : V) {i : V} (hi : i ∈ (ω : V)) :
    internalGodelTemplateIterate E p (succ i) c =
      E.internalCode ![internalGodelTemplateIterate E p i c,p] :=
  (omegaClassIteration_spec (internalGodelTemplateStep E p) (by definability) c).2.2.2 i hi

/-- Genuine native typing is preserved for every internal natural
iteration index, not only casts of external naturals. -/
theorem internalGodelTemplateIterate_valid (E : GodelExpr (Fin 2))
    {n p i c : V} (hp : IsInternalGodelExpression n p)
    (hc : IsInternalGodelExpression n c) (hi : i ∈ (ω : V)) :
    IsInternalGodelExpression n (internalGodelTemplateIterate E p i c) := by
  have hAll : ∀ i ∈ (ω : V),
      IsInternalGodelExpression n (internalGodelTemplateIterate E p i c) := by
    apply naturalNumber_induction
      (P := fun i ↦ IsInternalGodelExpression n (internalGodelTemplateIterate E p i c))
      (by definability)
    · simpa only [internalGodelTemplateIterate_zero] using hc
    · intro j hj ih
      rw [internalGodelTemplateIterate_succ E p c hj]
      exact E.internalCode_valid _ (Fin.cases ih (Fin.cases hp (fun k ↦ Fin.elim0 k)))
  exact hAll i hi

/-- Evaluation commutes with internally finite expansion of a template.
Both iteration indices and native argument codes may be nonstandard. -/
theorem eval_internalGodelTemplateIterate (E : GodelExpr (Fin 2))
    (p c e : V) {i : V} (hi : i ∈ (ω : V)) :
    internalGodelEval e (internalGodelTemplateIterate E p i c) =
      godelTemplateIterate E (internalGodelEval e p) i (internalGodelEval e c) := by
  have hAll : ∀ i ∈ (ω : V),
      internalGodelEval e (internalGodelTemplateIterate E p i c) =
        godelTemplateIterate E (internalGodelEval e p) i (internalGodelEval e c) := by
    apply naturalNumber_induction
      (P := fun i ↦ internalGodelEval e (internalGodelTemplateIterate E p i c) =
        godelTemplateIterate E (internalGodelEval e p) i (internalGodelEval e c))
      (by definability)
    · simp only [internalGodelTemplateIterate_zero,godelTemplateIterate_zero]
    · intro j hj ih
      rw [internalGodelTemplateIterate_succ E p c hj,E.eval_internalCode,
        godelTemplateIterate_succ E (internalGodelEval e p) (internalGodelEval e c) hj]
      change E.eval (fun k : Fin 2 ↦ internalGodelEval e (![internalGodelTemplateIterate E p j c,p] k)) =
        E.eval ![godelTemplateIterate E (internalGodelEval e p) j (internalGodelEval e c),internalGodelEval e p]
      apply congrArg E.eval
      funext k
      exact Fin.cases ih (Fin.cases rfl (fun l ↦ Fin.elim0 l)) k
  exact hAll i hi

end LO.FirstOrder.SetTheory
