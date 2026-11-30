module

public import Foundation.FirstOrder.SetTheory.InternalGodelSuppliedBodies
public import Foundation.FirstOrder.SetTheory.InternalGodelExpressionEvaluation
public import Foundation.FirstOrder.SetTheory.InternalSetFixedSyntaxDefinability

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

open scoped Classical

/-- A query row records only native context, argument terms and continuation.
The ordinary free-name set remains a parameter of the table. -/
noncomputable def internalGodelBodyCompileState (n t p : V) : V := ⟨n,⟨t,p⟩ₖ⟩ₖ

instance internalGodelBodyCompileState.definable :
    ℒₛₑₜ-function₃[V] internalGodelBodyCompileState := by
  unfold internalGodelBodyCompileState
  exact Language.DefinableFunction₂.comp (F := kpair) (.projection 0)
    (Language.DefinableFunction₂.comp (F := kpair) (.projection 1) (.projection 2))

theorem internalGodelBodyCompileState_mem_cumulativeHierarchy_omega {n t p : V}
    (hn : n ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ cumulativeHierarchy (ω : V))
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    internalGodelBodyCompileState n t p ∈ cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hn
    (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy ht hp)

/-- One raw row of the set-valued expression fold. Child histories contain
entire tables, not Lean functions. A recursive query outside their HF domain
retains the native lookup default. Exact constructor tests reject malformed
local shapes; no semantic syntax witness is selected. -/
noncomputable def internalGodelBodyCompileAt (X c H state : V) : V :=
  let n := kpair.π₁ state
  let t := kpair.π₁ (kpair.π₂ state)
  let p := kpair.π₂ (kpair.π₂ state)
  if internalGodelVariableNode c then
    internalSetBoundedInstantiateBody X n (t ‘ (kpair.π₂ c)) p
  else if internalGodelBinaryNode c then
    let o := kpair.π₁ (kpair.π₂ c)
    let a := kpair.π₁ (kpair.π₂ (kpair.π₂ c))
    let b := kpair.π₂ (kpair.π₂ (kpair.π₂ c))
    let P := internalGodelSuppliedBinaryBody o X (internalSetNativeContext 2 n)
      internalSetBinaryBoundArgumentMap (internalSetBoundedBodyLift 2 X n p)
    let Q := (H ‘ b) ‘ (internalGodelBodyCompileState (succ n)
      (internalSetNativeMapLift X n 1 t) P)
    (H ‘ a) ‘ (internalGodelBodyCompileState n t Q)
  else if internalGodelUnaryNode c then
    let o := kpair.π₁ (kpair.π₂ c)
    let a := kpair.π₂ (kpair.π₂ c)
    let P := internalGodelSuppliedUnaryBody o X (succ n)
      (internalSetComponentArgumentMap 1) (internalSetBoundedBodyLift 1 X n p)
    (H ‘ a) ‘ (internalGodelBodyCompileState n t P)
  else internalSetFalsum

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem bodyCompile_definable_if {m : ℕ}
    {P : (Fin m → V) → Prop} {f g : (Fin m → V) → V}
    (hP : Language.Definable ℒₛₑₜ P)
    (hf : Language.DefinableFunction ℒₛₑₜ f)
    (hg : Language.DefinableFunction ℒₛₑₜ g) :
    Language.DefinableFunction ℒₛₑₜ
      (fun w ↦ @ite V (P w) (Classical.propDecidable _) (f w) (g w)) := by
  have hR : Language.Definable ℒₛₑₜ (fun w : Fin (m + 1) → V ↦
      (P (w ·.succ) ∧ w 0 = f (w ·.succ)) ∨
        (¬ P (w ·.succ) ∧ w 0 = g (w ·.succ))) :=
    ((Language.Definable.retraction hP Fin.succ).and hf).or
      ((Language.Definable.retraction hP Fin.succ).not.and hg)
  apply Language.Definable.of_iff hR
  intro w
  change w 0 = (if P (w ·.succ) then f (w ·.succ) else g (w ·.succ)) ↔ _
  by_cases h : P (w ·.succ) <;> simp [h]

instance internalGodelBodyCompileAt.definable :
    ℒₛₑₜ-function₄[V] internalGodelBodyCompileAt := by
  letI := internalSetNativeContext_function_definable (V := V) 2
  letI := internalSetBoundedBodyLift_function_definable (V := V) 1
  letI := internalSetBoundedBodyLift_function_definable (V := V) 2
  letI := internalSetNativeMapLift_function_definable (V := V) 1
  letI := internalSetBoundedInstantiateBody_function_definable (V := V)
  have hX : Language.DefinableFunction ℒₛₑₜ (fun w : Fin 4 → V ↦ w 0) := .projection 0
  have hH : Language.DefinableFunction ℒₛₑₜ (fun w : Fin 4 → V ↦ w 2) := .projection 2
  have hN : Language.DefinableFunction ℒₛₑₜ (fun w : Fin 4 → V ↦ kpair.π₁ (w 3)) :=
    Language.DefinableFunction₁.comp (F := kpair.π₁) (.projection 3)
  have hTail : Language.DefinableFunction ℒₛₑₜ (fun w : Fin 4 → V ↦ kpair.π₂ (w 3)) :=
    Language.DefinableFunction₁.comp (F := kpair.π₂) (.projection 3)
  have hT := Language.DefinableFunction₁.comp (F := kpair.π₁) hTail
  have hP := Language.DefinableFunction₁.comp (F := kpair.π₂) hTail
  have hRest : Language.DefinableFunction ℒₛₑₜ (fun w : Fin 4 → V ↦ kpair.π₂ (w 1)) :=
    Language.DefinableFunction₁.comp (F := kpair.π₂) (.projection 1)
  have hOp := Language.DefinableFunction₁.comp (F := kpair.π₁) hRest
  have hKids := Language.DefinableFunction₁.comp (F := kpair.π₂) hRest
  have hLeft := Language.DefinableFunction₁.comp (F := kpair.π₁) hKids
  have hRight := Language.DefinableFunction₁.comp (F := kpair.π₂) hKids
  have hN1 := Language.DefinableFunction₁.comp (F := succ) hN
  have hN2 := Language.DefinableFunction₁.comp (F := internalSetNativeContext 2) hN
  have hLift1 := Language.DefinableFunction₃.comp (F := internalSetBoundedBodyLift 1) hX hN hP
  have hLift2 := Language.DefinableFunction₃.comp (F := internalSetBoundedBodyLift 2) hX hN hP
  have hMap := Language.DefinableFunction₃.comp
    (F := fun X n t ↦ internalSetNativeMapLift X n 1 t) hX hN hT
  have hVar := Language.DefinableFunction₄.comp (F := internalSetBoundedInstantiateBody) hX hN
    (Language.DefinableFunction₂.comp (F := value) hT hRest) hP
  have hPrimBinary := Language.DefinableFunction₅.comp
    (F := internalGodelSuppliedBinaryBody) hOp hX hN2
    (.const (internalSetBinaryBoundArgumentMap (V := V))) hLift2
  have hBinaryRight := Language.DefinableFunction₂.comp (F := value)
    (Language.DefinableFunction₂.comp (F := value) hH hRight)
    (Language.DefinableFunction₃.comp (F := internalGodelBodyCompileState) hN1 hMap hPrimBinary)
  have hBinary := Language.DefinableFunction₂.comp (F := value)
    (Language.DefinableFunction₂.comp (F := value) hH hLeft)
    (Language.DefinableFunction₃.comp (F := internalGodelBodyCompileState) hN hT hBinaryRight)
  have hPrimUnary := Language.DefinableFunction₅.comp
    (F := internalGodelSuppliedUnaryBody) hOp hX hN1
    (.const (internalSetComponentArgumentMap (V := V) 1)) hLift1
  have hUnary := Language.DefinableFunction₂.comp (F := value)
    (Language.DefinableFunction₂.comp (F := value) hH hKids)
    (Language.DefinableFunction₃.comp (F := internalGodelBodyCompileState) hN hT hPrimUnary)
  have hVarNode : Language.Definable ℒₛₑₜ
      (fun w : Fin 4 → V ↦ internalGodelVariableNode (w 1)) :=
    Language.DefinablePred.comp (.projection 1)
  have hBinaryNode : Language.Definable ℒₛₑₜ
      (fun w : Fin 4 → V ↦ internalGodelBinaryNode (w 1)) :=
    Language.DefinablePred.comp (.projection 1)
  have hUnaryNode : Language.Definable ℒₛₑₜ
      (fun w : Fin 4 → V ↦ internalGodelUnaryNode (w 1)) :=
    Language.DefinablePred.comp (.projection 1)
  unfold internalGodelBodyCompileAt
  exact bodyCompile_definable_if hVarNode hVar
    (bodyCompile_definable_if hBinaryNode hBinary
      (bodyCompile_definable_if hUnaryNode hUnary (.const internalSetFalsum)))

/-- Each rank-recursive value is a set graph with domain HF. This is not
a claim that the graph itself, or every raw output row, belongs to HF. -/
noncomputable def internalGodelBodyCompileStep (X c H : V) : V :=
  classFunctionRestriction (internalGodelBodyCompileAt X c H)
    (Language.DefinableFunction₄.comp (F := internalGodelBodyCompileAt)
      (.const X) (.const c) (.const H) (.projection 0))
    (cumulativeHierarchy (ω : V))

instance internalGodelBodyCompileStep.definable :
    ℒₛₑₜ-function₃[V] internalGodelBodyCompileStep := by
  have hAt : Language.DefinableFunction ℒₛₑₜ (fun w : Fin 6 → V ↦
      internalGodelBodyCompileAt (w 3) (w 4) (w 5) (w 0)) :=
    Language.DefinableFunction₄.comp (F := internalGodelBodyCompileAt)
      (.projection 3) (.projection 4) (.projection 5) (.projection 0)
  have hPair : Language.DefinableFunction ℒₛₑₜ (fun w : Fin 6 → V ↦
      ⟨w 0,internalGodelBodyCompileAt (w 3) (w 4) (w 5) (w 0)⟩ₖ) :=
    Language.DefinableFunction₂.comp (F := kpair) (.projection 0) hAt
  have hEq := Language.DefinableRel.comp (P := Eq) (.projection 1) hPair
  have hMem : Language.Definable ℒₛₑₜ (fun w : Fin 6 → V ↦
      w 0 ∈ cumulativeHierarchy (ω : V)) := by definability
  have hLeft : Language.Definable ℒₛₑₜ (fun w : Fin 5 → V ↦ w 0 ∈ w 1) := by definability
  have hd : ℒₛₑₜ-relation₄[V] (fun f X c H ↦ ∀ a : V, a ∈ f ↔
      ∃ state ∈ cumulativeHierarchy (ω : V), a = ⟨state,internalGodelBodyCompileAt X c H state⟩ₖ) := by
    exact (hLeft.biconditional ((hMem.and hEq).exs)).all
  apply hd.of_iff
  intro w
  change w 0 = internalGodelBodyCompileStep (w 1) (w 2) (w 3) ↔ _
  simp only [internalGodelBodyCompileStep,mem_ext_iff,mem_classFunctionRestriction]

theorem internalGodelBodyCompileStep_isFunction (X c H : V) :
    IsFunction (internalGodelBodyCompileStep X c H) := classFunctionRestriction.isFunction _ _ _

theorem internalGodelBodyCompileStep_domain (X c H : V) :
    domain (internalGodelBodyCompileStep X c H) = cumulativeHierarchy (ω : V) :=
  domain_classFunctionRestriction _ _ _

theorem internalGodelBodyCompileStep_value (X c H : V) {state : V}
    (hState : state ∈ cumulativeHierarchy (ω : V)) :
    (internalGodelBodyCompileStep X c H) ‘ state = internalGodelBodyCompileAt X c H state :=
  value_eq_of_kpair_mem (classFunctionRestriction.isFunction _ _ _).mem_function
    (kpair_mem_classFunctionRestriction.mpr ⟨hState,rfl⟩)

/-- Internal rank recursion produces a table of query rows for each native
expression. No conversion to an externally finite syntax tree occurs. -/
noncomputable def internalGodelBodyCompileTable (X c : V) : V :=
  rankRecursion (internalGodelBodyCompileStep X)
    (Language.DefinableFunction₃.comp (F := internalGodelBodyCompileStep)
      (.const X) (.projection 0) (.projection 1)) c

instance internalGodelBodyCompileTable.definable :
    ℒₛₑₜ-function₂[V] internalGodelBodyCompileTable :=
  rankRecursion_parameter_definable internalGodelBodyCompileStep internalGodelBodyCompileStep.definable

theorem internalGodelBodyCompileTable_eq (X c : V) :
    internalGodelBodyCompileTable X c = internalGodelBodyCompileStep X c
      (classFunctionRestriction (internalGodelBodyCompileTable X)
        (Language.DefinableFunction₂.comp (F := internalGodelBodyCompileTable)
          (.const X) (.projection 0)) (cumulativeHierarchy (rank c))) :=
  rankRecursion_eq _ _ _

theorem internalGodelBodyCompileTable_isFunction (X c : V) :
    IsFunction (internalGodelBodyCompileTable X c) := by
  rw [internalGodelBodyCompileTable_eq]
  exact internalGodelBodyCompileStep_isFunction _ _ _

theorem internalGodelBodyCompileTable_domain (X c : V) :
    domain (internalGodelBodyCompileTable X c) = cumulativeHierarchy (ω : V) := by
  rw [internalGodelBodyCompileTable_eq,internalGodelBodyCompileStep_domain]

/-- The actual reference program is native table lookup. A malformed or
non-HF query retains the ordinary total lookup behavior. -/
noncomputable def internalGodelBodyCompile (X c n t p : V) : V :=
  (internalGodelBodyCompileTable X c) ‘ (internalGodelBodyCompileState n t p)

instance internalGodelBodyCompile.definable :
    Language.DefinableFunction₅ ℒₛₑₜ (internalGodelBodyCompile (V := V)) := by
  unfold internalGodelBodyCompile
  exact Language.DefinableFunction₂.comp (F := value)
    (Language.DefinableFunction₂.comp (F := internalGodelBodyCompileTable)
      (.projection 0) (.projection 1))
    (Language.DefinableFunction₃.comp (F := internalGodelBodyCompileState)
      (.projection 2) (.projection 3) (.projection 4))

/-- The lower-rank history contains each complete predecessor table, so
constructor equations do not require separate HF hypotheses on child queries. -/
theorem internalGodelBodyCompileTable_history_value (X : V) {a c : V}
    (h : rank a ∈ rank c) :
    (classFunctionRestriction (internalGodelBodyCompileTable X)
      (Language.DefinableFunction₂.comp (F := internalGodelBodyCompileTable)
        (.const X) (.projection 0)) (cumulativeHierarchy (rank c))) ‘ a =
      internalGodelBodyCompileTable X a :=
  rankRecursion_history_value (internalGodelBodyCompileStep X) _ h

theorem internalGodelBodyCompile_of_state_not_mem_cumulativeHierarchy_omega
    (X c n t p : V)
    (hState : internalGodelBodyCompileState n t p ∉ cumulativeHierarchy (ω : V)) :
    internalGodelBodyCompile X c n t p = ∅ := by
  apply subset_antisymm ?_ (empty_subset _)
  intro z hz
  change z ∈ (internalGodelBodyCompileTable X c) ‘ (internalGodelBodyCompileState n t p) at hz
  unfold value at hz
  obtain ⟨_,y,_,hy⟩ := mem_sep_iff.mp hz
  exact (hState (by
    rw [← internalGodelBodyCompileTable_domain X c]
    exact mem_domain_of_kpair_mem hy)).elim

theorem internalGodelBodyCompile_var (X i n t p : V)
    (hState : internalGodelBodyCompileState n t p ∈ cumulativeHierarchy (ω : V)) :
    internalGodelBodyCompile X (internalGodelVar i) n t p =
      internalSetBoundedInstantiateBody X n (t ‘ i) p := by
  unfold internalGodelBodyCompile
  rw [internalGodelBodyCompileTable_eq,internalGodelBodyCompileStep_value _ _ _ hState]
  simp only [internalGodelBodyCompileAt,internalGodelBodyCompileState,
    internalGodelVariableNode,internalGodelVar,kpair.π₁_kpair,kpair.π₂_kpair,if_true]

theorem internalGodelBodyCompile_binary (X o a b n t p : V)
    (hState : internalGodelBodyCompileState n t p ∈ cumulativeHierarchy (ω : V)) :
    internalGodelBodyCompile X (internalGodelBinary o a b) n t p =
      internalGodelBodyCompile X a n t
        (internalGodelBodyCompile X b (succ n) (internalSetNativeMapLift X n 1 t)
          (internalGodelSuppliedBinaryBody o X (internalSetNativeContext 2 n)
            internalSetBinaryBoundArgumentMap (internalSetBoundedBodyLift 2 X n p))) := by
  unfold internalGodelBodyCompile
  rw [internalGodelBodyCompileTable_eq,internalGodelBodyCompileStep_value _ _ _ hState]
  have h10 : (1 : V) ≠ 0 := one_ne_zero
  simp only [internalGodelBodyCompileAt,internalGodelBodyCompileState,
    internalGodelVariableNode,internalGodelBinaryNode,internalGodelBinary,internalGodelVar,
    kpair.π₁_kpair,kpair.π₂_kpair,kpair_iff,h10,false_and,if_false,if_true]
  have hLeft := internalGodelBodyCompileTable_history_value X (rank_lt_internalGodelBinary_left o a b)
  have hRight := internalGodelBodyCompileTable_history_value X (rank_lt_internalGodelBinary_right o a b)
  simp only [internalGodelBinary] at hLeft hRight
  rw [hLeft,hRight]

theorem internalGodelBodyCompile_unary (X o a n t p : V)
    (hState : internalGodelBodyCompileState n t p ∈ cumulativeHierarchy (ω : V)) :
    internalGodelBodyCompile X (internalGodelUnary o a) n t p =
      internalGodelBodyCompile X a n t
        (internalGodelSuppliedUnaryBody o X (succ n) (internalSetComponentArgumentMap 1)
          (internalSetBoundedBodyLift 1 X n p)) := by
  unfold internalGodelBodyCompile
  rw [internalGodelBodyCompileTable_eq,internalGodelBodyCompileStep_value _ _ _ hState]
  have h20 : (2 : V) ≠ 0 :=
    (SetSyntaxQuotation.natCode_eq_iff 2 0).not.mpr (by decide)
  have h21 : (2 : V) ≠ 1 :=
    (SetSyntaxQuotation.natCode_eq_iff 2 1).not.mpr (by decide)
  simp only [internalGodelBodyCompileAt,internalGodelBodyCompileState,
    internalGodelVariableNode,internalGodelBinaryNode,internalGodelUnaryNode,
    internalGodelUnary,internalGodelBinary,internalGodelVar,
    kpair.π₁_kpair,kpair.π₂_kpair,kpair_iff,h20,h21,false_and,true_and,if_false,if_true]
  have hChild := internalGodelBodyCompileTable_history_value X (rank_lt_internalGodelUnary o a)
  simp only [internalGodelUnary] at hChild
  rw [hChild]

theorem internalGodelBodyCompile_of_not_node (X c n t p : V)
    (hState : internalGodelBodyCompileState n t p ∈ cumulativeHierarchy (ω : V))
    (hv : ¬internalGodelVariableNode c) (hb : ¬internalGodelBinaryNode c)
    (hu : ¬internalGodelUnaryNode c) :
    internalGodelBodyCompile X c n t p = internalSetFalsum := by
  unfold internalGodelBodyCompile
  rw [internalGodelBodyCompileTable_eq,internalGodelBodyCompileStep_value _ _ _ hState]
  simp only [internalGodelBodyCompileAt,hv,hb,hu,if_false]

end LO.FirstOrder.SetTheory
