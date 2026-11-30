module

public import Foundation.FirstOrder.SetTheory.InternalGodelExpressionBodyCorrectness
public import Foundation.FirstOrder.SetTheory.InternalSetFiniteWitnessBounds

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Flat call records store native expression, query state and actual output.
They are set elements; neither histories nor their rows are Lean functions. -/
noncomputable def internalGodelExpressionCall (c n t p y : V) : V :=
  ⟨c,⟨internalGodelBodyCompileState n t p,y⟩ₖ⟩ₖ

instance internalGodelExpressionCall.definable :
    Language.DefinableFunction₅ ℒₛₑₜ (internalGodelExpressionCall (V := V)) := by
  unfold internalGodelExpressionCall
  exact Language.DefinableFunction₂.comp (F := kpair) (.projection 0)
    (Language.DefinableFunction₂.comp (F := kpair)
      (Language.DefinableFunction₃.comp (F := internalGodelBodyCompileState)
        (.projection 1) (.projection 2) (.projection 3)) (.projection 4))

omit [V ⊧ₘ* 𝗭𝗙] in
theorem internalGodelExpressionCall_inj {c n t p y c' n' t' p' y' : V} :
    internalGodelExpressionCall c n t p y = internalGodelExpressionCall c' n' t' p' y' ↔
      c = c' ∧ n = n' ∧ t = t' ∧ p = p' ∧ y = y' := by
  simp only [internalGodelExpressionCall,internalGodelBodyCompileState,kpair_iff]
  tauto

theorem internalGodelExpressionCall_mem_cumulativeHierarchy_omega {c n t p y : V}
    (hc : c ∈ cumulativeHierarchy (ω : V)) (hn : n ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ cumulativeHierarchy (ω : V)) (hp : p ∈ cumulativeHierarchy (ω : V))
    (hy : y ∈ cumulativeHierarchy (ω : V)) :
    internalGodelExpressionCall c n t p y ∈ cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hc
    (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (internalGodelBodyCompileState_mem_cumulativeHierarchy_omega hn ht hp) hy)

/-- The exact primitive continuation passed to the binary right child.
The actual component prefix is [right,left], hence the reversed bound map. -/
noncomputable def internalGodelCallBinaryBody (X o n p : V) : V :=
  internalGodelSuppliedBinaryBody o X (internalSetNativeContext 2 n)
    internalSetBinaryBoundArgumentMap (internalSetBoundedBodyLift 2 X n p)

instance internalGodelCallBinaryBody.definable :
    ℒₛₑₜ-function₄[V] internalGodelCallBinaryBody := by
  letI := internalSetNativeContext_function_definable (V := V) 2
  letI := internalSetBoundedBodyLift_function_definable (V := V) 2
  unfold internalGodelCallBinaryBody
  exact Language.DefinableFunction₅.comp (F := internalGodelSuppliedBinaryBody)
    (.projection 1) (.projection 0)
    (Language.DefinableFunction₁.comp (F := internalSetNativeContext 2) (.projection 2))
    (.const (internalSetBinaryBoundArgumentMap (V := V)))
    (Language.DefinableFunction₃.comp (F := internalSetBoundedBodyLift 2)
      (.projection 0) (.projection 2) (.projection 3))

noncomputable def internalGodelCallUnaryBody (X o n p : V) : V :=
  internalGodelSuppliedUnaryBody o X (succ n) (internalSetComponentArgumentMap 1)
    (internalSetBoundedBodyLift 1 X n p)

instance internalGodelCallUnaryBody.definable :
    ℒₛₑₜ-function₄[V] internalGodelCallUnaryBody := by
  letI := internalSetBoundedBodyLift_function_definable (V := V) 1
  unfold internalGodelCallUnaryBody
  exact Language.DefinableFunction₅.comp (F := internalGodelSuppliedUnaryBody)
    (.projection 1) (.projection 0)
    (Language.DefinableFunction₁.comp (F := succ) (.projection 2))
    (.const (internalSetComponentArgumentMap (V := V) 1))
    (Language.DefinableFunction₃.comp (F := internalSetBoundedBodyLift 1)
      (.projection 0) (.projection 2) (.projection 3))

/-- Adaptive call production: the actual right output Q is the left
continuation. This is not a static predecessor relation, and no
functionhood or uniqueness of the supplied history is assumed. -/
def IsInternalGodelExpressionCallRow (X H c n t p y : V) : Prop :=
  internalGodelBodyCompileState n t p ∈ cumulativeHierarchy (ω : V) ∧
    ((∃ i, c = internalGodelVar i ∧ y = internalSetBoundedInstantiateBody X n (t ‘ i) p) ∨
     (∃ o a b Q, o ∈ (5 : V) ∧ c = internalGodelBinary o a b ∧
       internalGodelExpressionCall b (succ n) (internalSetNativeMapLift X n 1 t)
         (internalGodelCallBinaryBody X o n p) Q ∈ H ∧
       internalGodelExpressionCall a n t Q y ∈ H) ∨
     (∃ o a, o ∈ (5 : V) ∧ c = internalGodelUnary o a ∧
       internalGodelExpressionCall a n t (internalGodelCallUnaryBody X o n p) y ∈ H))
theorem IsInternalGodelExpressionCallRow.definable :
    Language.Definable ℒₛₑₜ (fun w : Fin 7 → V ↦
      IsInternalGodelExpressionCallRow (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6)) := by
  letI : ℒₛₑₜ-relation[V] (fun a b : V ↦ a ∈ b) := by definability
  letI := internalSetBoundedInstantiateBody_function_definable (V := V)
  letI := internalSetNativeMapLift_function_definable (V := V) 1
  have hState : Language.Definable ℒₛₑₜ (fun w : Fin 7 → V ↦
      internalGodelBodyCompileState (w 3) (w 4) (w 5) ∈ cumulativeHierarchy (ω : V)) := by
    exact Language.DefinableRel.comp (P := fun a b : V ↦ a ∈ b)
      (Language.DefinableFunction₃.comp (F := internalGodelBodyCompileState)
        (.projection 3) (.projection 4) (.projection 5)) (.const _)
  have hVar : Language.Definable ℒₛₑₜ (fun w : Fin 7 → V ↦
      ∃ i, w 2 = internalGodelVar i ∧
        w 6 = internalSetBoundedInstantiateBody (w 0) (w 3) ((w 4) ‘ i) (w 5)) := by
    apply Language.Definable.exs
    exact (Language.DefinableRel.comp (P := Eq) (.projection 3)
      (Language.DefinableFunction₁.comp (F := internalGodelVar) (.projection 0))).and
      (Language.DefinableRel.comp (P := Eq) (.projection 7)
        (Language.DefinableFunction₄.comp (F := internalSetBoundedInstantiateBody)
          (.projection 1) (.projection 4)
          (Language.DefinableFunction₂.comp (F := value) (.projection 5) (.projection 0))
          (.projection 6)))
  have hBinary : Language.Definable ℒₛₑₜ (fun w : Fin 7 → V ↦
      ∃ o a b Q, o ∈ (5 : V) ∧ w 2 = internalGodelBinary o a b ∧
        internalGodelExpressionCall b (succ (w 3)) (internalSetNativeMapLift (w 0) (w 3) 1 (w 4))
          (internalGodelCallBinaryBody (w 0) o (w 3) (w 5)) Q ∈ w 1 ∧
        internalGodelExpressionCall a (w 3) (w 4) Q (w 6) ∈ w 1) := by
    apply Language.Definable.exs
    apply Language.Definable.exs
    apply Language.Definable.exs
    apply Language.Definable.exs
    have hOp : Language.Definable ℒₛₑₜ (fun w : Fin 11 → V ↦ w 3 ∈ (5 : V)) := by definability
    have hCode := Language.DefinableRel.comp (L := ℒₛₑₜ) (P := Eq) (.projection (6 : Fin 11))
      (Language.DefinableFunction₃.comp (F := internalGodelBinary (V := V))
        (.projection 3) (.projection 2) (.projection 1))
    have hRight := Language.DefinableRel.comp (L := ℒₛₑₜ) (P := fun a b : V ↦ a ∈ b)
      (Language.DefinableFunction₅.comp (F := internalGodelExpressionCall)
        (.projection (1 : Fin 11)) (Language.DefinableFunction₁.comp (F := succ) (.projection 7))
        (Language.DefinableFunction₃.comp (F := fun X n t ↦ internalSetNativeMapLift X n 1 t)
          (.projection 4) (.projection 7) (.projection 8))
        (Language.DefinableFunction₄.comp (F := internalGodelCallBinaryBody)
          (.projection 4) (.projection 3) (.projection 7) (.projection 9)) (.projection 0))
      (.projection 5)
    have hLeft := Language.DefinableRel.comp (L := ℒₛₑₜ) (P := fun a b : V ↦ a ∈ b)
      (Language.DefinableFunction₅.comp (F := internalGodelExpressionCall)
        (.projection (2 : Fin 11)) (.projection 7) (.projection 8) (.projection 0) (.projection 10))
      (.projection 5)
    exact hOp.and (hCode.and (hRight.and hLeft))
  have hUnary : Language.Definable ℒₛₑₜ (fun w : Fin 7 → V ↦
      ∃ o a, o ∈ (5 : V) ∧ w 2 = internalGodelUnary o a ∧
        internalGodelExpressionCall a (w 3) (w 4)
          (internalGodelCallUnaryBody (w 0) o (w 3) (w 5)) (w 6) ∈ w 1) := by
    apply Language.Definable.exs
    apply Language.Definable.exs
    have hOp : Language.Definable ℒₛₑₜ (fun w : Fin 9 → V ↦ w 1 ∈ (5 : V)) := by definability
    have hCode := Language.DefinableRel.comp (L := ℒₛₑₜ) (P := Eq) (.projection (4 : Fin 9))
      (Language.DefinableFunction₂.comp (F := internalGodelUnary (V := V)) (.projection 1) (.projection 0))
    have hChild := Language.DefinableRel.comp (L := ℒₛₑₜ) (P := fun a b : V ↦ a ∈ b)
      (Language.DefinableFunction₅.comp (F := internalGodelExpressionCall)
        (.projection (0 : Fin 9)) (.projection 5) (.projection 6)
        (Language.DefinableFunction₄.comp (F := internalGodelCallUnaryBody)
          (.projection 2) (.projection 1) (.projection 5) (.projection 7)) (.projection 8))
      (.projection 3)
    exact hOp.and (hCode.and hChild)
  exact hState.and (hVar.or (hBinary.or hUnary))

theorem internalGodelExpressionCallRow_mono {X H K c n t p y : V}
    (hHK : H ⊆ K) (h : IsInternalGodelExpressionCallRow X H c n t p y) :
    IsInternalGodelExpressionCallRow X K c n t p y := by
  refine ⟨h.1,?_⟩
  rcases h.2 with h | h | h
  · exact Or.inl h
  · obtain ⟨o,a,b,Q,ho,hc,hR,hL⟩ := h
    exact Or.inr (Or.inl ⟨o,a,b,Q,ho,hc,hHK _ hR,hHK _ hL⟩)
  · obtain ⟨o,a,ho,hc,hA⟩ := h
    exact Or.inr (Or.inr ⟨o,a,ho,hc,hHK _ hA⟩)

def IsInternalGodelExpressionCallHistory (X H : V) : Prop :=
  ∀ r ∈ H, ∃ c n t p y, r = internalGodelExpressionCall c n t p y ∧
    IsInternalGodelExpressionCallRow X H c n t p y

instance IsInternalGodelExpressionCallHistory.definable :
    ℒₛₑₜ-relation[V] IsInternalGodelExpressionCallHistory := by
  unfold IsInternalGodelExpressionCallHistory
  apply Language.Definable.all
  apply Language.Definable.imp
  · definability
  · have hEq : Language.Definable ℒₛₑₜ (fun w : Fin 8 → V ↦
        w 5 = internalGodelExpressionCall (w 4) (w 3) (w 2) (w 1) (w 0)) :=
      Language.DefinableRel.comp (P := Eq) (.projection 5)
        (Language.DefinableFunction₅.comp (F := internalGodelExpressionCall)
          (.projection 4) (.projection 3) (.projection 2) (.projection 1) (.projection 0))
    have hRow := Language.Definable.retraction (IsInternalGodelExpressionCallRow.definable (V := V))
      (![6,7,4,3,2,1,0] : Fin 7 → Fin 8)
    exact (hEq.and hRow).exs.exs.exs.exs.exs

theorem internalGodelExpressionCallHistory_row {X H c n t p y : V}
    (hH : IsInternalGodelExpressionCallHistory X H)
    (hCall : internalGodelExpressionCall c n t p y ∈ H) :
    IsInternalGodelExpressionCallRow X H c n t p y := by
  obtain ⟨c',n',t',p',y',he,hRow⟩ := hH _ hCall
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := internalGodelExpressionCall_inj.mp he
  exact hRow

/-- Native rank induction proves every stored output exact, including when
multiple records name the same call. No functionhood assumption is needed. -/
theorem internalGodelExpressionCallHistory_value_eq {X H c n t p y : V}
    (hH : IsInternalGodelExpressionCallHistory X H)
    (hCall : internalGodelExpressionCall c n t p y ∈ H) :
    y = internalGodelBodyCompile X c n t p := by
  letI : ℒₛₑₜ-relation[V] (fun a b : V ↦ a ∈ b) := by definability
  have hMotive : ℒₛₑₜ-predicate[V] (fun c ↦ ∀ n t p y,
      internalGodelExpressionCall c n t p y ∈ H →
        y = internalGodelBodyCompile X c n t p) := by
    apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.all
    exact (Language.DefinableRel.comp (P := fun a b : V ↦ a ∈ b)
      (Language.DefinableFunction₅.comp (F := internalGodelExpressionCall)
        (.projection 4) (.projection 3) (.projection 2) (.projection 1) (.projection 0))
      (.const H)).imp
      (Language.DefinableRel.comp (P := Eq) (.projection 0)
        (Language.DefinableFunction₅.comp (F := internalGodelBodyCompile)
          (.const X) (.projection 4) (.projection 3) (.projection 2) (.projection 1)))
  have hAll : ∀ c : V, True → ∀ n t p y,
      internalGodelExpressionCall c n t p y ∈ H → y = internalGodelBodyCompile X c n t p := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun c ↦ ∀ n t p y, internalGodelExpressionCall c n t p y ∈ H →
        y = internalGodelBodyCompile X c n t p) hMotive
    intro c _ ih n t p y hCall
    obtain ⟨hState,hVar | hBinary | hUnary⟩ := internalGodelExpressionCallHistory_row hH hCall
    · obtain ⟨i,rfl,hy⟩ := hVar
      rw [internalGodelBodyCompile_var X i n t p hState]
      exact hy
    · obtain ⟨o,a,b,Q,_ho,rfl,hRight,hLeft⟩ := hBinary
      have hQ := ih b trivial (rank_lt_internalGodelBinary_right o a b) _ _ _ _ hRight
      have hy := ih a trivial (rank_lt_internalGodelBinary_left o a b) _ _ _ _ hLeft
      rw [internalGodelBodyCompile_binary X o a b n t p hState]
      exact hy.trans (congrArg (internalGodelBodyCompile X a n t) hQ)
    · obtain ⟨o,a,_ho,rfl,hChild⟩ := hUnary
      rw [internalGodelBodyCompile_unary X o a n t p hState]
      exact ih a trivial (rank_lt_internalGodelUnary o a) _ _ _ _ hChild
  exact hAll c trivial n t p y hCall

/-- Every row retains the original input arity k, its own lifted native
context, a typed argument map and a bounded continuation. -/
def IsInternalGodelExpressionTypedCallHistory (k X H : V) : Prop :=
  ∀ r ∈ H, ∃ c n t p y, r = internalGodelExpressionCall c n t p y ∧
    IsInternalGodelExpressionCallRow X H c n t p y ∧
    IsInternalGodelExpression k c ∧ t ∈ internalSetTerms X n ^ k ∧
    IsInternalBoundedFormula X (succ n) p

instance IsInternalGodelExpressionTypedCallHistory.definable :
    ℒₛₑₜ-relation₃[V] IsInternalGodelExpressionTypedCallHistory := by
  unfold IsInternalGodelExpressionTypedCallHistory
  apply Language.Definable.all
  apply Language.Definable.imp
  · definability
  · have hEq : Language.Definable ℒₛₑₜ (fun w : Fin 9 → V ↦
        w 5 = internalGodelExpressionCall (w 4) (w 3) (w 2) (w 1) (w 0)) :=
      Language.DefinableRel.comp (P := Eq) (.projection 5)
        (Language.DefinableFunction₅.comp (F := internalGodelExpressionCall)
          (.projection 4) (.projection 3) (.projection 2) (.projection 1) (.projection 0))
    have hRow := Language.Definable.retraction (IsInternalGodelExpressionCallRow.definable (V := V))
      (![7,8,4,3,2,1,0] : Fin 7 → Fin 9)
    have hc : Language.Definable ℒₛₑₜ (fun w : Fin 9 → V ↦
        IsInternalGodelExpression (w 6) (w 4)) :=
      Language.DefinableRel.comp (P := IsInternalGodelExpression) (.projection 6) (.projection 4)
    have ht : Language.Definable ℒₛₑₜ (fun w : Fin 9 → V ↦
        w 2 ∈ internalSetTerms (w 7) (w 3) ^ (w 6)) := by definability
    have hp : Language.Definable ℒₛₑₜ (fun w : Fin 9 → V ↦
        IsInternalBoundedFormula (w 7) (succ (w 3)) (w 1)) :=
      Language.DefinableRel₃.comp (P := IsInternalBoundedFormula) (.projection 7)
        (Language.DefinableFunction₁.comp (F := succ) (.projection 3)) (.projection 1)
    exact (hEq.and (hRow.and (hc.and (ht.and hp)))).exs.exs.exs.exs.exs

theorem internalGodelExpressionTypedCallHistory_history {k X H : V}
    (hH : IsInternalGodelExpressionTypedCallHistory k X H) :
    IsInternalGodelExpressionCallHistory X H := by
  intro r hr
  obtain ⟨c,n,t,p,y,he,hRow,_⟩ := hH r hr
  exact ⟨c,n,t,p,y,he,hRow⟩

theorem internalGodelExpressionTypedCallHistory_row {k X H c n t p y : V}
    (hH : IsInternalGodelExpressionTypedCallHistory k X H)
    (hCall : internalGodelExpressionCall c n t p y ∈ H) :
    IsInternalGodelExpressionCallRow X H c n t p y ∧
      IsInternalGodelExpression k c ∧ t ∈ internalSetTerms X n ^ k ∧
      IsInternalBoundedFormula X (succ n) p := by
  obtain ⟨c',n',t',p',y',he,hRow⟩ := hH _ hCall
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := internalGodelExpressionCall_inj.mp he
  exact hRow

theorem internalGodelExpressionTypedCallHistory_empty (k X : V) :
    IsInternalGodelExpressionTypedCallHistory k X (∅ : V) := by
  intro r hr
  exact (not_mem_empty hr).elim

theorem internalGodelExpressionTypedCallHistory_union {k X H K : V}
    (hH : IsInternalGodelExpressionTypedCallHistory k X H)
    (hK : IsInternalGodelExpressionTypedCallHistory k X K) :
    IsInternalGodelExpressionTypedCallHistory k X (H ∪ K) := by
  intro r hr
  rcases mem_union_iff.mp hr with hr | hr
  · obtain ⟨c,n,t,p,y,he,hRow,hc,ht,hp⟩ := hH _ hr
    exact ⟨c,n,t,p,y,he,internalGodelExpressionCallRow_mono
      (fun x hx ↦ mem_union_iff.mpr (Or.inl hx)) hRow,hc,ht,hp⟩
  · obtain ⟨c,n,t,p,y,he,hRow,hc,ht,hp⟩ := hK _ hr
    exact ⟨c,n,t,p,y,he,internalGodelExpressionCallRow_mono
      (fun x hx ↦ mem_union_iff.mpr (Or.inr hx)) hRow,hc,ht,hp⟩

theorem internalGodelExpressionTypedCallHistory_insert {k X H c n t p y : V}
    (hH : IsInternalGodelExpressionTypedCallHistory k X H)
    (hRow : IsInternalGodelExpressionCallRow X H c n t p y)
    (hc : IsInternalGodelExpression k c) (ht : t ∈ internalSetTerms X n ^ k)
    (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalGodelExpressionTypedCallHistory k X
      (insert (internalGodelExpressionCall c n t p y) H) := by
  have hMono : H ⊆ insert (internalGodelExpressionCall c n t p y) H :=
    fun r hr ↦ mem_insert.mpr (Or.inr hr)
  intro r hr
  rcases mem_insert.mp hr with rfl | hr
  · exact ⟨c,n,t,p,y,rfl,internalGodelExpressionCallRow_mono hMono hRow,hc,ht,hp⟩
  · obtain ⟨a,m,u,q,z,he,hA,hc,ht,hp⟩ := hH _ hr
    exact ⟨a,m,u,q,z,he,internalGodelExpressionCallRow_mono hMono hA,hc,ht,hp⟩

theorem internalGodelExpression_mem_cumulativeHierarchy_omega {k c : V}
    (hc : IsInternalGodelExpression k c) : c ∈ cumulativeHierarchy (ω : V) := by
  apply IsInternalGodelExpression.induction (fun _ c ↦ c ∈ cumulativeHierarchy (ω : V))
    (by definability) ?_ ?_ ?_ hc
  · intro k i hk hi
    exact isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 0))
      (mem_cumulativeHierarchy_omega_of_mem_omega (IsOrdinal.ω.transitive k hk i hi))
  · intro k o a b ho _ha _hb hA hB
    exact isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 1))
      (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
        (mem_cumulativeHierarchy_omega_of_mem_omega
          (IsOrdinal.ω.transitive (5 : V) (ofNat_mem_ω 5) o ho))
        (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hA hB))
  · intro k o a ho _ha hA
    exact isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 2))
      (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
        (mem_cumulativeHierarchy_omega_of_mem_omega
          (IsOrdinal.ω.transitive (5 : V) (ofNat_mem_ω 5) o ho)) hA)

theorem internalGodelExpressionCall_mem_cumulativeHierarchy_omega_of_typed {k c X n t p : V}
    (hc : IsInternalGodelExpression k c) (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (hp : IsInternalBoundedFormula X (succ n) p) :
    internalGodelExpressionCall c n t p (internalGodelBodyCompile X c n t p) ∈
      cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
    (internalGodelExpression_mem_cumulativeHierarchy_omega hc)
    (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (internalGodelBodyCompileState_mem_of_typed hc.arity_mem_omega hX ht hp)
      (internalGodelBodyCompile_mem_cumulativeHierarchy_omega hc hX ht hp))

private def callHistoriesExist (k c : V) : Prop :=
  ∀ X n t p : V, X ∈ cumulativeHierarchy (ω : V) →
    t ∈ internalSetTerms X n ^ k → IsInternalBoundedFormula X (succ n) p →
    ∃ H ∈ cumulativeHierarchy (ω : V), IsInternalGodelExpressionTypedCallHistory k X H ∧
      internalGodelExpressionCall c n t p (internalGodelBodyCompile X c n t p) ∈ H

private theorem callHistoriesExist_definable :
    ℒₛₑₜ-relation[V] (callHistoriesExist (V := V)) := by
  letI : ℒₛₑₜ-relation[V] (fun a b : V ↦ a ∈ b) := by definability
  unfold callHistoriesExist
  apply Language.Definable.all
  apply Language.Definable.all
  apply Language.Definable.all
  apply Language.Definable.all
  apply Language.Definable.imp
  · definability
  · apply Language.Definable.imp
    · definability
    · apply Language.Definable.imp
      · definability
      · apply Language.Definable.exs
        have hHF : Language.Definable ℒₛₑₜ (fun w : Fin 7 → V ↦
            w 0 ∈ cumulativeHierarchy (ω : V)) := by definability
        have hHistory := Language.DefinableRel₃.comp (L := ℒₛₑₜ)
          (P := IsInternalGodelExpressionTypedCallHistory (V := V))
          (.projection (5 : Fin 7)) (.projection 4) (.projection 0)
        have hRecord := Language.DefinableRel.comp (L := ℒₛₑₜ) (P := fun a b : V ↦ a ∈ b)
          (Language.DefinableFunction₅.comp (F := internalGodelExpressionCall)
            (.projection (6 : Fin 7)) (.projection 3) (.projection 2) (.projection 1)
            (Language.DefinableFunction₅.comp (F := internalGodelBodyCompile)
              (.projection 4) (.projection 6) (.projection 3) (.projection 2) (.projection 1)))
          (.projection 0)
        exact hHF.and (hHistory.and hRecord)

/-- Every typed native call has an HF, adaptively dependency-closed history.
All rows retain the same input arity. Native induction, not external tree
recursion or a chosen semantic syntax witness, builds the union and root. -/
theorem exists_hf_internalGodelExpressionTypedCallHistory {k c X n t p : V}
    (hc : IsInternalGodelExpression k c) (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (hp : IsInternalBoundedFormula X (succ n) p) :
    ∃ H ∈ cumulativeHierarchy (ω : V), IsInternalGodelExpressionTypedCallHistory k X H ∧
      internalGodelExpressionCall c n t p (internalGodelBodyCompile X c n t p) ∈ H := by
  have hAll : callHistoriesExist k c := by
    apply IsInternalGodelExpression.induction callHistoriesExist callHistoriesExist_definable ?_ ?_ ?_ hc
    · intro k i hk hi X n t p hX ht hp
      have hC : IsInternalGodelExpression k (internalGodelVar i) :=
        isInternalGodelExpression_var_iff.mpr ⟨hk,hi⟩
      have hState := internalGodelBodyCompileState_mem_of_typed hk hX ht hp
      have hRow : IsInternalGodelExpressionCallRow X ∅ (internalGodelVar i) n t p
          (internalGodelBodyCompile X (internalGodelVar i) n t p) :=
        ⟨hState,Or.inl ⟨i,rfl,internalGodelBodyCompile_var X i n t p hState⟩⟩
      let r := internalGodelExpressionCall (internalGodelVar i) n t p
        (internalGodelBodyCompile X (internalGodelVar i) n t p)
      refine ⟨insert r ∅,isLimitOrdinal_omega.insert_mem_cumulativeHierarchy
        (internalGodelExpressionCall_mem_cumulativeHierarchy_omega_of_typed hC hX ht hp)
        (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 0)),?_,mem_insert.mpr (Or.inl rfl)⟩
      exact internalGodelExpressionTypedCallHistory_insert
        (internalGodelExpressionTypedCallHistory_empty k X) hRow hC ht hp
    · intro k o a b ho ha hb ihA ihB X n t p hX ht hp
      have hn : n ∈ (ω : V) :=
        IsOrdinal.ω.transitive (succ n) hp.formula.context_mem_omega n (mem_succ_self n)
      have hC : IsInternalGodelExpression k (internalGodelBinary o a b) :=
        isInternalGodelExpression_binary_iff.mpr ⟨ho,ha,hb⟩
      have hState := internalGodelBodyCompileState_mem_of_typed ha.arity_mem_omega hX ht hp
      have hP : IsInternalBoundedFormula X (succ (succ n)) (internalGodelCallBinaryBody X o n p) :=
        ((internalGodelSuppliedBinaryBody_deterministic ho).eliminates
          (internalSetBinaryBoundArgumentMap_mem_function hn)
          (internalSetBoundedBodyLift_bounded hn hp 2)).1
      have hLift := internalSetNativeMapLift_mem_function ht 1
      let P := internalGodelCallBinaryBody X o n p
      let Q := internalGodelBodyCompile X b (succ n) (internalSetNativeMapLift X n 1 t) P
      obtain ⟨B,hBHF,hB,hRight⟩ := ihB X (succ n) (internalSetNativeMapLift X n 1 t) P hX hLift hP
      have hQ : IsInternalBoundedFormula X (succ n) Q :=
        internalGodelBodyCompile_bounded hb hX hLift hP
      obtain ⟨A,hAHF,hA,hLeft⟩ := ihA X n t Q hX ht hQ
      have hCombined := internalGodelExpressionTypedCallHistory_union hA hB
      have he := internalGodelBodyCompile_binary X o a b n t p hState
      have hRow : IsInternalGodelExpressionCallRow X (A ∪ B) (internalGodelBinary o a b) n t p
          (internalGodelBodyCompile X (internalGodelBinary o a b) n t p) := by
        refine ⟨hState,Or.inr (Or.inl ⟨o,a,b,Q,ho,rfl,?_,?_⟩)⟩
        · exact mem_union_iff.mpr (Or.inr hRight)
        · apply mem_union_iff.mpr
          apply Or.inl
          simpa only [he] using hLeft
      let r := internalGodelExpressionCall (internalGodelBinary o a b) n t p
        (internalGodelBodyCompile X (internalGodelBinary o a b) n t p)
      refine ⟨insert r (A ∪ B),isLimitOrdinal_omega.insert_mem_cumulativeHierarchy
        (internalGodelExpressionCall_mem_cumulativeHierarchy_omega_of_typed hC hX ht hp)
        (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hAHF hBHF),?_,
        mem_insert.mpr (Or.inl rfl)⟩
      exact internalGodelExpressionTypedCallHistory_insert hCombined hRow hC ht hp
    · intro k o a ho ha ih X n t p hX ht hp
      have hn : n ∈ (ω : V) :=
        IsOrdinal.ω.transitive (succ n) hp.formula.context_mem_omega n (mem_succ_self n)
      have hC : IsInternalGodelExpression k (internalGodelUnary o a) :=
        isInternalGodelExpression_unary_iff.mpr ⟨ho,ha⟩
      have hState := internalGodelBodyCompileState_mem_of_typed ha.arity_mem_omega hX ht hp
      have hP : IsInternalBoundedFormula X (succ n) (internalGodelCallUnaryBody X o n p) :=
        internalSetComponentBody_bounded (internalGodelSuppliedUnaryBody_deterministic ho) hn hp
      obtain ⟨A,hAHF,hA,hChild⟩ := ih X n t (internalGodelCallUnaryBody X o n p) hX ht hP
      have he := internalGodelBodyCompile_unary X o a n t p hState
      have hRow : IsInternalGodelExpressionCallRow X A (internalGodelUnary o a) n t p
          (internalGodelBodyCompile X (internalGodelUnary o a) n t p) := by
        refine ⟨hState,Or.inr (Or.inr ⟨o,a,ho,rfl,?_⟩)⟩
        simpa only [he] using hChild
      let r := internalGodelExpressionCall (internalGodelUnary o a) n t p
        (internalGodelBodyCompile X (internalGodelUnary o a) n t p)
      refine ⟨insert r A,isLimitOrdinal_omega.insert_mem_cumulativeHierarchy
        (internalGodelExpressionCall_mem_cumulativeHierarchy_omega_of_typed hC hX ht hp) hAHF,?_,
        mem_insert.mpr (Or.inl rfl)⟩
      exact internalGodelExpressionTypedCallHistory_insert hA hRow hC ht hp
  exact hAll X n t p hX ht hp

end LO.FirstOrder.SetTheory
