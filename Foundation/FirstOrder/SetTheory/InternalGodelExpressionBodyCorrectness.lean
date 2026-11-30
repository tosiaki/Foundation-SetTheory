module

public import Foundation.FirstOrder.SetTheory.InternalGodelExpressionBodyCompilation
public import Foundation.FirstOrder.SetTheory.InternalSetBoundedFunctionDefinability
public import Foundation.FirstOrder.SetTheory.GodelClosedHulls
public import Foundation.FirstOrder.SetTheory.InternalGodelEqualityFormulas
public import Foundation.FirstOrder.SetTheory.InternalSetCarrierTranslationCorrectness

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Correctness of the actual table-lookup compiler at HF ordinary names.
The table itself is a set-valued reference object, not an HF certificate. -/
def IsInternalGodelBodyCompilationCorrect (k c : V) : Prop :=
  ∀ X n t p : V, X ∈ cumulativeHierarchy (ω : V) →
    t ∈ internalSetTerms X n ^ k → IsInternalBoundedFormula X (succ n) p →
    IsInternalSetBoundedFunctionElimination (fun w ↦ internalGodelEval w c)
      X n t p (internalGodelBodyCompile X c n t p)

instance IsInternalGodelBodyCompilationCorrect.definable :
    ℒₛₑₜ-relation[V] (IsInternalGodelBodyCompilationCorrect (V := V)) := by
  let F : V → V → V := fun c w ↦ internalGodelEval w c
  letI : ℒₛₑₜ-function₂[V] F :=
    Language.DefinableFunction₂.comp (F := internalGodelEval) (.projection 1) (.projection 0)
  unfold IsInternalGodelBodyCompilationCorrect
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
      · exact Language.Definable.substitution
          (f := ![(fun v : Fin 6 → V ↦ v 5),(fun v ↦ v 3),(fun v ↦ v 2),
            (fun v ↦ v 1),(fun v ↦ v 0),
            (fun v ↦ internalGodelBodyCompile (v 3) (v 5) (v 2) (v 1) (v 0))])
          (IsInternalSetBoundedFunctionElimination.definable_family F) (by
            intro i
            exact Fin.cases (.projection 5) (fun i ↦ Fin.cases (.projection 3) (fun i ↦
              Fin.cases (.projection 2) (fun i ↦ Fin.cases (.projection 1) (fun i ↦
                Fin.cases (.projection 0) (fun i ↦ Fin.cases
                  (Language.DefinableFunction₅.comp (F := internalGodelBodyCompile)
                    (.projection 3) (.projection 5) (.projection 2) (.projection 1) (.projection 0))
                  (fun j ↦ Fin.elim0 j) i) i) i) i) i) i)

/-- A typed query lies in the actual reference table domain. The proof
uses native finite arity, not an external enumeration of the input code. -/
theorem internalGodelBodyCompileState_mem_of_typed {k X n t p : V}
    (hk : k ∈ (ω : V)) (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k)
    (hp : IsInternalBoundedFormula X (succ n) p) :
    internalGodelBodyCompileState n t p ∈ cumulativeHierarchy (ω : V) := by
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive (succ n) hp.formula.context_mem_omega n (mem_succ_self n)
  exact internalGodelBodyCompileState_mem_cumulativeHierarchy_omega
    (mem_cumulativeHierarchy_omega_of_mem_omega hn)
    (internalSetTypedTermMap_mem_cumulativeHierarchy_omega hX hk ht)
    (hp.formula.mem_cumulativeHierarchy_omega_of_free_codes
      (fun x hx ↦ (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive X hX x hx))

/-- The genuine native expression fold compiles every native expression.
Child contracts are used only at the same fixed name set X. -/
theorem internalGodelBodyCompile_correct {k c : V}
    (hc : IsInternalGodelExpression k c) : IsInternalGodelBodyCompilationCorrect k c := by
  apply IsInternalGodelExpression.induction IsInternalGodelBodyCompilationCorrect
    IsInternalGodelBodyCompilationCorrect.definable ?_ ?_ ?_ hc
  · intro k i hk hi X n t p hX ht hp
    rw [internalGodelBodyCompile_var X i n t p
      (internalGodelBodyCompileState_mem_of_typed hk hX ht hp)]
    have hti : IsInternalSetTerm X n (t ‘ i) := mem_internalSetTerms.mp
      (range_subset_of_mem_function ht _ (value_mem_range ht hi))
    refine ⟨internalSetBoundedInstantiateBody_bounded hti hp,?_⟩
    intro M ε v _hM _hC hε hv
    rw [internalSetEval_boundedInstantiateBody hti hp.formula hε hv]
    change InternalSetEval M X ε
        (assignmentPrepend M n (internalSetTermValue ε v (t ‘ i)) v) p ↔
      InternalSetEval M X ε
        (assignmentPrepend M n (internalGodelEval (internalSetSubstitutionValues M ε v t)
          (internalGodelVar i)) v) p
    rw [internalGodelEval_var,internalSetSubstitutionValues_value ht hε hv hi]
  · intro k o a b ho ha hb ihA ihB X n t p hX ht hp
    rw [internalGodelBodyCompile_binary X o a b n t p
      (internalGodelBodyCompileState_mem_of_typed ha.arity_mem_omega hX ht hp)]
    have h := internalGodelSuppliedBodies_binaryComposition_eliminates_at
      (k := k) (X := X)
      (F := fun w ↦ internalGodelBinaryValue o (w ‘ 0) (w ‘ 1))
      (G0 := fun w ↦ internalGodelEval w a) (G1 := fun w ↦ internalGodelEval w b)
      (BF := internalGodelSuppliedBinaryBody o)
      (B0 := fun X n t p ↦ internalGodelBodyCompile X a n t p)
      (B1 := fun X n t p ↦ internalGodelBodyCompile X b n t p)
      (internalGodelSuppliedBinaryBody_deterministic ho)
      (fun M w _hM hC hw ↦ ha.eval_mem_closedSet hC w
        (fun i hi ↦ range_subset_of_mem_function hw _ (value_mem_range hw hi)))
      (fun M w _hM hC hw ↦ hb.eval_mem_closedSet hC w
        (fun i hi ↦ range_subset_of_mem_function hw _ (value_mem_range hw hi)))
      (fun {_n _t _p} ht hp ↦ ihA X _n _t _p hX ht hp)
      (fun {_n _t _p} ht hp ↦ ihB X _n _t _p hX ht hp) ht hp
    have hEq : (fun w : V ↦ internalGodelBinaryValue o
        ((internalSetBinaryArgumentMap (internalGodelEval w a) (internalGodelEval w b)) ‘ 0)
        ((internalSetBinaryArgumentMap (internalGodelEval w a) (internalGodelEval w b)) ‘ 1)) =
        (fun w : V ↦ internalGodelEval w (internalGodelBinary o a b)) := by
      funext w
      rw [internalSetBinaryArgumentMap_zero,internalSetBinaryArgumentMap_one,
        internalGodelEval_binary]
    rw [hEq] at h
    exact h
  · intro k o a ho ha ih X n t p hX ht hp
    rw [internalGodelBodyCompile_unary X o a n t p
      (internalGodelBodyCompileState_mem_of_typed ha.arity_mem_omega hX ht hp)]
    have h := internalGodelSuppliedBodies_unaryComposition_eliminates_at
      (k := k) (X := X)
      (F := fun w ↦ internalGodelUnaryValue o (w ‘ 0))
      (G := fun w ↦ internalGodelEval w a)
      (BF := internalGodelSuppliedUnaryBody o)
      (B := fun X n t p ↦ internalGodelBodyCompile X a n t p)
      (internalGodelSuppliedUnaryBody_deterministic ho)
      (fun M w _hM hC hw ↦ ha.eval_mem_closedSet hC w
        (fun i hi ↦ range_subset_of_mem_function hw _ (value_mem_range hw hi)))
      (fun {_n _t _p} ht hp ↦ ih X _n _t _p hX ht hp) ht hp
    have hEq : (fun w : V ↦ internalGodelUnaryValue o
        ((quoteNativeTuple ![internalGodelEval w a]) ‘ 0)) =
        (fun w : V ↦ internalGodelEval w (internalGodelUnary o a)) := by
      funext w
      have h0 : (quoteNativeTuple ![internalGodelEval w a]) ‘ (0 : V) = internalGodelEval w a :=
        quoteNativeTuple_value ![internalGodelEval w a] 0
      rw [h0,internalGodelEval_unary]
    rw [hEq] at h
    exact h

theorem internalGodelBodyCompile_eliminates {k c X n t p : V}
    (hc : IsInternalGodelExpression k c) (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k)
    (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalSetBoundedFunctionElimination (fun w ↦ internalGodelEval w c)
      X n t p (internalGodelBodyCompile X c n t p) :=
  internalGodelBodyCompile_correct hc X n t p hX ht hp

theorem internalGodelBodyCompile_bounded {k c X n t p : V}
    (hc : IsInternalGodelExpression k c) (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k)
    (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula X n (internalGodelBodyCompile X c n t p) :=
  (internalGodelBodyCompile_eliminates hc hX ht hp).1

theorem internalGodelBodyCompile_mem_cumulativeHierarchy_omega {k c X n t p : V}
    (hc : IsInternalGodelExpression k c) (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k)
    (hp : IsInternalBoundedFormula X (succ n) p) :
    internalGodelBodyCompile X c n t p ∈ cumulativeHierarchy (ω : V) :=
  (internalGodelBodyCompile_bounded hc hX ht hp).formula.mem_cumulativeHierarchy_omega_of_free_codes
    (fun x hx ↦ (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive X hX x hx)

theorem internalGodelBodyCompile_eval {k c X n t p M ε v : V}
    (hc : IsInternalGodelExpression k c) (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k)
    (hp : IsInternalBoundedFormula X (succ n) p)
    (hM : IsTransitive M) (hC : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) :
    InternalSetEval M X ε v (internalGodelBodyCompile X c n t p) ↔
      InternalSetEval M X ε
        (assignmentPrepend M n (internalGodelEval (internalSetSubstitutionValues M ε v t) c) v) p :=
  (internalGodelBodyCompile_eliminates hc hX ht hp).2 M ε v hM hC hε hv

private theorem compiledEquality_inputTerms_definable :
    ℒₛₑₜ-function₁[V] (internalGodelParameterInputTerms (V := V)) := by
  unfold internalGodelParameterInputTerms internalSetTermCons
  exact Language.DefinableFunction₄.comp (F := assignmentPrepend)
    (Language.DefinableFunction₂.comp (F := internalSetTerms) (.const ({0} : V)) (.projection 0))
    (.projection 0) (.const (internalSetFvar (0 : V)))
    (Language.DefinableFunction₁.comp (F := internalSetBoundIdentity) (.projection 0))

/-- Named full-output equality. The intermediate prefix is [d,c,tail],
so the final literal equality atom reads [1,0]. There is no dummy input. -/
noncomputable def internalGodelEqualityCompile (n c d : V) : V :=
  internalGodelBodyCompile ({0} : V) c n (internalGodelParameterInputTerms n)
    (internalGodelBodyCompile ({0} : V) d (succ n)
      (internalSetNativeMapLift ({0} : V) n 1 (internalGodelParameterInputTerms n))
      (internalSetRel 0 (internalSetBvar 1) (internalSetBvar 0)))

instance internalGodelEqualityCompile.definable :
    ℒₛₑₜ-function₃[V] internalGodelEqualityCompile := by
  letI := compiledEquality_inputTerms_definable (V := V)
  letI := internalSetNativeMapLift_function_definable (V := V) 1
  unfold internalGodelEqualityCompile
  exact Language.DefinableFunction₅.comp (F := internalGodelBodyCompile)
    (.const ({0} : V)) (.projection 1) (.projection 0)
    (Language.DefinableFunction₁.comp (F := internalGodelParameterInputTerms) (.projection 0))
    (Language.DefinableFunction₅.comp (F := internalGodelBodyCompile)
      (.const ({0} : V)) (.projection 2)
      (Language.DefinableFunction₁.comp (F := succ) (.projection 0))
      (Language.DefinableFunction₃.comp (F := fun X n t ↦ internalSetNativeMapLift X n 1 t)
        (.const ({0} : V)) (.projection 0)
        (Language.DefinableFunction₁.comp (F := internalGodelParameterInputTerms) (.projection 0)))
      (.const (internalSetRel 0 (internalSetBvar 1) (internalSetBvar 0))))

theorem internalGodelEqualityCompile_isEqualityFormula {n c d : V}
    (hc : IsInternalGodelExpression (succ n) c)
    (hd : IsInternalGodelExpression (succ n) d) :
    IsInternalGodelEqualityFormula n c d (internalGodelEqualityCompile n c d) := by
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive _ hc.arity_mem_omega _ (mem_succ_self n)
  have hX : ({0} : V) ∈ cumulativeHierarchy (ω : V) := by
    rw [← one_def]
    exact mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 1)
  have h0 : IsInternalSetTerm ({0} : V) (internalSetNativeContext 2 n) (internalSetBvar (0 : V)) :=
    isInternalSetTerm_bvar_iff.mpr
      ⟨internalSetNativeContext_mem_omega hn 2,internalSetNativeContext_prefixIndex hn (0 : Fin 2)⟩
  have h1 : IsInternalSetTerm ({0} : V) (internalSetNativeContext 2 n) (internalSetBvar (1 : V)) :=
    isInternalSetTerm_bvar_iff.mpr
      ⟨internalSetNativeContext_mem_omega hn 2,internalSetNativeContext_prefixIndex hn (1 : Fin 2)⟩
  have hr : (0 : V) ∈ (2 : V) := by simp
  have hp : IsInternalBoundedFormula ({0} : V) (internalSetNativeContext 2 n)
      (internalSetRel 0 (internalSetBvar 1) (internalSetBvar 0)) := .rel hr h1 h0
  have ht := internalGodelParameterInputTerms_mem_function hn
  have htL := internalSetNativeMapLift_mem_function ht 1
  have hD := internalGodelBodyCompile_eliminates hd hX htL hp
  have hC := internalGodelBodyCompile_eliminates hc hX ht hD.1
  refine ⟨hC.1,?_⟩
  intro M η v hM hClosed hη hv
  let w := internalSetSubstitutionValues M η v (internalGodelParameterInputTerms n)
  let a := internalGodelEval w c
  let b := internalGodelEval w d
  have hw : w ∈ M ^ succ n := internalSetSubstitutionValues_mem_function ht hη hv
  have ha : a ∈ M := hc.eval_mem_closedSet hClosed w
    (fun i hi ↦ range_subset_of_mem_function hw _ (value_mem_range hw hi))
  have hb : b ∈ M := hd.eval_mem_closedSet hClosed w
    (fun i hi ↦ range_subset_of_mem_function hw _ (value_mem_range hw hi))
  have heC := hC.2 M η v hM hClosed hη hv
  have heD := hD.2 M η (assignmentPrepend M n a v) hM hClosed hη (hv.prepend ha)
  have hShift : internalSetSubstitutionValues M η (assignmentPrepend M n a v)
      (internalSetNativeMapLift ({0} : V) n 1 (internalGodelParameterInputTerms n)) = w :=
    internalSetSubstitutionValues_shiftMap ht hη hv ha
  rw [hShift] at heD
  have hAtom : InternalSetEval M ({0} : V) η
      (assignmentPrepend M (succ n) b (assignmentPrepend M n a v))
      (internalSetRel 0 (internalSetBvar 1) (internalSetBvar 0)) ↔ a = b := by
    rw [internalSetEval_rel ((hv.prepend ha).prepend hb) hr h1 h0,
      internalSetAtomicTruth_eq,internalSetTermValue_bvar,internalSetTermValue_bvar]
    have hi : (0 : V) ∈ succ n := by
      letI := IsOrdinal.nat hn
      simpa only [zero_def] using
        (IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n,mem_succ_self n⟩ : (∅ : V) ∈ succ n)
    have hOne := assignmentPrepend_succ (hv.prepend ha) hb hi
    change (assignmentPrepend M (succ n) b (assignmentPrepend M n a v)) ‘ (1 : V) =
      (assignmentPrepend M n a v) ‘ (0 : V) at hOne
    rw [hOne,assignmentPrepend_zero hv ha,assignmentPrepend_zero (hv.prepend ha) hb]
  exact heC.trans (heD.trans hAtom)

/-- Deterministic carrier elimination AFTER full output comparison.
No expression output is assumed to lie in the original carrier. -/
noncomputable def internalGodelSetEqualityCompile (n c d : V) : V :=
  internalSetCarrierTranslation 0 (internalGodelEqualityCompile n c d)

instance internalGodelSetEqualityCompile.definable :
    ℒₛₑₜ-function₃[V] internalGodelSetEqualityCompile := by
  unfold internalGodelSetEqualityCompile
  exact Language.DefinableFunction₂.comp (F := internalSetCarrierTranslation) (.const 0)
    (Language.DefinableFunction₃.comp (F := internalGodelEqualityCompile)
      (.projection 0) (.projection 1) (.projection 2))

theorem internalGodelSetEqualityCompile_formula {n c d : V}
    (hc : IsInternalGodelExpression (succ n) c)
    (hd : IsInternalGodelExpression (succ n) d) :
    IsInternalSetFormula (∅ : V) n (internalGodelSetEqualityCompile n c d) := by
  have hp := (internalGodelEqualityCompile_isEqualityFormula hc hd).1
  have hNames : (insert (0 : V) (∅ : V)) = ({0} : V) := by ext i; simp
  exact (hNames.symm ▸ hp : IsInternalBoundedFormula (insert (0 : V) ∅) n _).carrierTranslation.1

theorem internalGodelSetEqualityCompile_eval {n c d A v : V}
    (hc : IsInternalGodelExpression (succ n) c)
    (hd : IsInternalGodelExpression (succ n) d)
    (hA : IsTransitive A) (hv : IsInternalAssignment A n v) :
    InternalSetEval A ∅ ∅ v (internalGodelSetEqualityCompile n c d) ↔
      internalGodelEval (internalGodelInputAssignment A n v) c =
        internalGodelEval (internalGodelInputAssignment A n v) d := by
  have hp := internalGodelEqualityCompile_isEqualityFormula hc hd
  have hNames : (insert (0 : V) (∅ : V)) = ({0} : V) := by ext i; simp
  have hp' : IsInternalBoundedFormula (insert (0 : V) (∅ : V)) n
      (internalGodelEqualityCompile n c d) := hNames.symm ▸ hp.1
  obtain ⟨M,hSeed,hM,hClosed⟩ := exists_transitive_godel_closed_hull ({A} : V)
  have hAMem : A ∈ M := hSeed A (mem_singleton_iff.mpr rfl)
  have hAM : A ⊆ M := hM.transitive A hAMem
  let η := quoteNativeTuple ![A]
  have hη : η ∈ M ^ ({0} : V) := by
    rw [← one_def]
    exact quoteNativeTuple_mem_function ![A] (Fin.cases hAMem (fun i ↦ Fin.elim0 i))
  have hCarrier : η ‘ (0 : V) = A := quoteNativeTuple_value ![A] 0
  have hFree : (∅ : V) ∈ A ^ (∅ : V) := (IsInternalAssignment.empty A).2
  have hElim := hp'.carrierTranslation.2 A M ∅ η v hA hAM hv hFree hCarrier
    (fun i hi ↦ False.elim (not_mem_empty hi))
  rw [hNames] at hElim
  have hSem := hp.2 M η v hM hClosed hη (hv.mono_carrier hAM)
  rw [internalGodelParameterInputTerms_values hv hAM hη hCarrier] at hSem
  exact hElim.symm.trans hSem

theorem internalGodelSetEqualityCompile_mem_cumulativeHierarchy_omega {n c d : V}
    (hc : IsInternalGodelExpression (succ n) c)
    (hd : IsInternalGodelExpression (succ n) d) :
    internalGodelSetEqualityCompile n c d ∈ cumulativeHierarchy (ω : V) :=
  (internalGodelSetEqualityCompile_formula hc hd).mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _)

theorem internalGodelSetEqualityCompile_in_satisfaction {n c d A v : V}
    (hc : IsInternalGodelExpression (succ n) c)
    (hd : IsInternalGodelExpression (succ n) d)
    (hA : IsTransitive A) (hv : IsInternalAssignment A n v) :
    (⟨internalGodelSetEqualityCompile n c d,v⟩ₖ : V) ∈ nativeClosedAssignmentSatisfaction A ↔
      internalGodelEval (internalGodelInputAssignment A n v) c =
        internalGodelEval (internalGodelInputAssignment A n v) d :=
  kpair_mem_nativeClosedAssignmentSatisfaction_iff.trans
    (internalGodelSetEqualityCompile_eval hc hd hA hv)

end LO.FirstOrder.SetTheory

