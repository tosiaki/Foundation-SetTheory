module

public import Foundation.FirstOrder.SetTheory.InternalSetBoundedPrefixSubstitution
public import Foundation.FirstOrder.SetTheory.InternalSetBoundedFormulaInstantiation

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
/-- A fixed external prefix length gives a definable operation on every
native context; no conversion of native naturals to external ones occurs. -/
theorem internalSetNativeContext_function_definable (k : ℕ) :
    ℒₛₑₜ-function₁[V] (internalSetNativeContext k) := by
  induction k with
  | zero => exact Language.DefinableFunction.projection 0
  | succ k ih =>
    exact Language.DefinableFunction₁.comp (F := succ) ih

omit [V ⊧ₘ* 𝗭𝗙] in
theorem internalSetNativeTermLift_function_definable (k : ℕ) :
    ℒₛₑₜ-function₁[V] (internalSetNativeTermLift k) := by
  induction k with
  | zero => exact Language.DefinableFunction.projection 0
  | succ k ih =>
    exact Language.DefinableFunction₁.comp (F := internalSetTermShift) ih

omit [V ⊧ₘ* 𝗭𝗙] in
theorem internalSetNativeMapLift_function_definable (k : ℕ) :
    ℒₛₑₜ-function₃[V] (fun X n b ↦ internalSetNativeMapLift X n k b) := by
  induction k with
  | zero => exact Language.DefinableFunction.projection 2
  | succ k ih =>
    letI : ℒₛₑₜ-function₁[V] (internalSetNativeContext k) :=
      internalSetNativeContext_function_definable k
    exact Language.DefinableFunction₃.comp (F := internalSetShiftMap)
      (.projection 0)
      (Language.DefinableFunction₁.comp (F := internalSetNativeContext k) (.projection 1)) ih

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Definability of a fixed finite prefix with a completely native tail.
All parameter functions are supplied explicitly, including the finite
family of head terms. This is total raw syntax, not a grammar premise. -/
theorem internalSetTermMapPrefix_function_definable {k m : ℕ}
    (X a n b : (Fin m → V) → V) (t : Fin k → (Fin m → V) → V)
    (hX : Language.DefinableFunction ℒₛₑₜ X)
    (ha : Language.DefinableFunction ℒₛₑₜ a)
    (hn : Language.DefinableFunction ℒₛₑₜ n)
    (hb : Language.DefinableFunction ℒₛₑₜ b)
    (ht : ∀ i, Language.DefinableFunction ℒₛₑₜ (t i)) :
    Language.DefinableFunction ℒₛₑₜ
      (fun w ↦ internalSetTermMapPrefix (X w) (a w) (n w) (fun i ↦ t i w) (b w)) := by
  induction k with
  | zero => exact hb
  | succ k ih =>
    letI : ℒₛₑₜ-function₁[V] (internalSetNativeContext k) :=
      internalSetNativeContext_function_definable k
    exact Language.DefinableFunction₅.comp (F := internalSetTermCons) hX ha
      (Language.DefinableFunction₁.comp (F := internalSetNativeContext k) hn)
      (ht 0) (ih (fun i ↦ t i.succ) (fun i ↦ ht i.succ))

/-- Fixed finite prefix reindexing is a definable raw native operation.
The reindexing map is fixed externally; the remaining arity stays native. -/
theorem internalSetBoundedPrefixSubst_function_definable {k l : ℕ} (σ : Fin k → Fin l) :
    ℒₛₑₜ-function₃[V] (fun X n p ↦ internalSetBoundedPrefixSubst X n σ p) := by
  letI : ℒₛₑₜ-function₁[V] (internalSetNativeContext l) :=
    internalSetNativeContext_function_definable l
  letI : ℒₛₑₜ-function₃[V] (fun X n b ↦ internalSetNativeMapLift X n l b) :=
    internalSetNativeMapLift_function_definable l
  have hContext : Language.DefinableFunction ℒₛₑₜ
      (fun w : Fin 3 → V ↦ internalSetNativeContext l (w 1)) :=
    Language.DefinableFunction₁.comp (F := internalSetNativeContext l) (.projection 1)
  have hTail : Language.DefinableFunction ℒₛₑₜ
      (fun w : Fin 3 → V ↦
        internalSetNativeMapLift (w 0) (w 1) l (internalSetBoundIdentity (w 1))) :=
    Language.DefinableFunction₃.comp (F := fun X n b ↦ internalSetNativeMapLift X n l b)
      (.projection 0) (.projection 1)
      (Language.DefinableFunction₁.comp (F := internalSetBoundIdentity) (.projection 1))
  have hMap : Language.DefinableFunction ℒₛₑₜ (fun w : Fin 3 → V ↦
      internalSetTermMapPrefix (w 0) (internalSetNativeContext l (w 1)) (w 1)
        (fun i ↦ internalSetBvar ((σ i).val : V))
        (internalSetNativeMapLift (w 0) (w 1) l (internalSetBoundIdentity (w 1)))) :=
    internalSetTermMapPrefix_function_definable _ _ _ _ _
      (.projection 0) hContext (.projection 1) hTail (fun i ↦ .const _)
  exact Language.DefinableFunction₅.comp (F := internalSetSubst)
    (.projection 0) hContext hMap
    (Language.DefinableFunction₁.comp (F := internalSetFreeIdentity) (.projection 0))
    (.projection 2)

theorem internalSetBoundedBodyLift_function_definable (k : ℕ) :
    ℒₛₑₜ-function₃[V] (internalSetBoundedBodyLift k) :=
  internalSetBoundedPrefixSubst_function_definable (fun _ : Fin 1 ↦ (0 : Fin (k + 1)))

theorem internalSetBoundedInstantiateBody_function_definable :
    ℒₛₑₜ-function₄[V] internalSetBoundedInstantiateBody := by
  have hMap : Language.DefinableFunction ℒₛₑₜ (fun w : Fin 4 → V ↦
      internalSetTermCons (w 0) (w 1) (w 1) (w 2) (internalSetBoundIdentity (w 1))) :=
    Language.DefinableFunction₅.comp (F := internalSetTermCons)
      (.projection 0) (.projection 1) (.projection 1) (.projection 2)
      (Language.DefinableFunction₁.comp (F := internalSetBoundIdentity) (.projection 1))
  exact Language.DefinableFunction₅.comp (F := internalSetSubst)
    (.projection 0) (.projection 1) hMap
    (Language.DefinableFunction₁.comp (F := internalSetFreeIdentity) (.projection 0))
    (.projection 3)

omit [V ⊧ₘ* 𝗭𝗙] in
/-- A fixed finite tuple quotation is definable even on raw values that
do not satisfy its carrier condition. No tuple enumeration is selected. -/
theorem quoteInternalAssignment_function_definable {k m : ℕ}
    (A : (Fin m → V) → V) (t : Fin k → (Fin m → V) → V)
    (hA : Language.DefinableFunction ℒₛₑₜ A)
    (ht : ∀ i, Language.DefinableFunction ℒₛₑₜ (t i)) :
    Language.DefinableFunction ℒₛₑₜ
      (fun w ↦ quoteInternalAssignment (A w) (fun i ↦ t i w)) := by
  induction k with
  | zero => exact .const ∅
  | succ k ih =>
    exact Language.DefinableFunction₄.comp (F := assignmentPrepend)
      hA (.const (k : V)) (ht 0) (ih (fun i ↦ t i.succ) (fun i ↦ ht i.succ))

/-- A fixed external template can be instantiated at arbitrary native
terms by a definable raw function. Grammar, semantic evaluation, and
bounded checking are separate claims, not part of this construction. -/
theorem internalSetBoundedInstantiateFormula_function_definable {k m : ℕ}
    (φ : Semisentence ℒₛₑₜ k) (X n : (Fin m → V) → V)
    (t : Fin k → (Fin m → V) → V)
    (hX : Language.DefinableFunction ℒₛₑₜ X)
    (hn : Language.DefinableFunction ℒₛₑₜ n)
    (ht : ∀ i, Language.DefinableFunction ℒₛₑₜ (t i)) :
    Language.DefinableFunction ℒₛₑₜ
      (fun w ↦ internalSetBoundedInstantiateFormula (X w) (n w) φ (fun i ↦ t i w)) := by
  have hTerms : Language.DefinableFunction ℒₛₑₜ
      (fun w ↦ internalSetTerms (X w) (n w)) :=
    Language.DefinableFunction₂.comp (F := internalSetTerms) hX hn
  exact Language.DefinableFunction₅.comp (F := internalSetSubst) hX hn
    (quoteInternalAssignment_function_definable _ _ hTerms ht) (.const ∅)
    (.const (SetSyntaxQuotation.quoteSetSemisentence φ))

end LO.FirstOrder.SetTheory

