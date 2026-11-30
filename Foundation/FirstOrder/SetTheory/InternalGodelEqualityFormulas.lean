module

public import Foundation.FirstOrder.SetTheory.InternalGodelExpressionCertificates
public import Foundation.FirstOrder.SetTheory.NativeAssignmentTruthVerification

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Native expression inputs with the carrier in the sole free-name slot
and exactly the original parameter context. Unlike the membership trace
input map, no additional dummy element of the carrier is required. -/
noncomputable def internalGodelParameterInputTerms (n : V) : V :=
  internalSetTermCons ({0} : V) n n (internalSetFvar (0 : V)) (internalSetBoundIdentity n)

theorem internalGodelParameterInputTerms_mem_function {n : V} (hn : n ∈ (ω : V)) :
    internalGodelParameterInputTerms n ∈ internalSetTerms ({0} : V) n ^ succ n :=
  internalSetTermCons_mem_function hn (internalSetBoundIdentity_mem_function hn)
    (isInternalSetTerm_fvar_iff.mpr ⟨hn,mem_singleton_iff.mpr rfl⟩)

/-- The carrier-hole term map evaluates to the actual expression input
assignment, including zero and internally nonstandard parameter arities. -/
theorem internalGodelParameterInputTerms_values {A M n v η : V}
    (hv : IsInternalAssignment A n v) (hAM : A ⊆ M)
    (hη : η ∈ M ^ ({0} : V)) (hCarrier : η ‘ (0 : V) = A) :
    internalSetSubstitutionValues M η v (internalGodelParameterInputTerms n) =
      internalGodelInputAssignment A n v := by
  have hA : A ∈ M := hCarrier ▸
    range_subset_of_mem_function hη _ (value_mem_range hη (mem_singleton_iff.mpr rfl))
  have hvM := hv.mono_carrier hAM
  have ht : IsInternalSetTerm ({0} : V) n (internalSetFvar (0 : V)) :=
    isInternalSetTerm_fvar_iff.mpr ⟨hv.1,mem_singleton_iff.mpr rfl⟩
  rw [internalGodelParameterInputTerms,
    internalSetSubstitutionValues_termCons hv.1 (internalSetBoundIdentity_mem_function hv.1)
      ht hη hvM,internalSetSubstitutionValues_boundIdentity hη hvM,
    internalSetTermValue_fvar,hCarrier]
  apply nativeFunction_eq_of_values (hvM.prepend hA).2
    (internalGodelInputAssignment_valid_in hv hA hAM).2
  intro i hi
  rcases internalAssignmentIndex_cases hv.1 hi with rfl | ⟨j,hj,rfl⟩
  · rw [assignmentPrepend_zero hvM hA,internalGodelInputAssignment_zero hv]
  · rw [assignmentPrepend_succ hvM hA hj,internalGodelInputAssignment_succ hv hj]

/-- A bounded native formula compares the full outputs of two expressions.
This is not equality of their intersections or membership traces on the
carrier. The semantic specification does not claim to be a locally bounded
syntactic compiler certificate. -/
def IsInternalGodelEqualityFormula (n c d p : V) : Prop :=
  IsInternalBoundedFormula ({0} : V) n p ∧
    ∀ M η v : V, IsTransitive M →
      IsClosedUnderGodelOperations (fun x ↦ x ∈ M) →
      η ∈ M ^ ({0} : V) → IsInternalAssignment M n v →
      (InternalSetEval M ({0} : V) η v p ↔
        internalGodelEval
          (internalSetSubstitutionValues M η v (internalGodelParameterInputTerms n)) c =
        internalGodelEval
          (internalSetSubstitutionValues M η v (internalGodelParameterInputTerms n)) d)

/-- Simultaneously eliminate both expression values into a full equality
atom before eliminating the distinguished carrier. No intermediate output
needs to belong to the original carrier. -/
theorem IsInternalGodelExpression.exists_equalityFormula {n c d : V}
    (hc : IsInternalGodelExpression (succ n) c)
    (hd : IsInternalGodelExpression (succ n) d) :
    ∃ p : V, IsInternalGodelEqualityFormula n c d p := by
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive _ hc.arity_mem_omega _ (mem_succ_self n)
  have h0 : IsInternalSetTerm ({0} : V) (internalSetNativeContext 2 n)
      (internalSetBvar (0 : V)) :=
    isInternalSetTerm_bvar_iff.mpr
      ⟨internalSetNativeContext_mem_omega hn 2,internalSetNativeContext_prefixIndex hn (0 : Fin 2)⟩
  have h1 : IsInternalSetTerm ({0} : V) (internalSetNativeContext 2 n)
      (internalSetBvar (1 : V)) :=
    isInternalSetTerm_bvar_iff.mpr
      ⟨internalSetNativeContext_mem_omega hn 2,internalSetNativeContext_prefixIndex hn (1 : Fin 2)⟩
  have hr : (0 : V) ∈ (2 : V) := by simp
  have hp : IsInternalBoundedFormula ({0} : V) (internalSetNativeContext 2 n)
      (internalSetRel 0 (internalSetBvar 0) (internalSetBvar 1)) := .rel hr h0 h1
  let G : Fin 2 → V → V := ![(fun w ↦ internalGodelEval w c),(fun w ↦ internalGodelEval w d)]
  have hG : ∀ i, IsInternalSetBoundedFunctionCertificate (succ n) (G i) :=
    Fin.cases hc.boundedFunctionCertificate
      (Fin.cases hd.boundedFunctionCertificate (fun i ↦ Fin.elim0 i))
  have ht := internalGodelParameterInputTerms_mem_function hn
  obtain ⟨p,hp,hEval⟩ := exists_internalSetBoundedPrefixElimination G hG hn ht hp
  refine ⟨p,hp,?_⟩
  intro M η v hM hC hη hv
  have hw := internalSetSubstitutionValues_mem_function ht hη hv
  have hValues (i : Fin 2) : G i (internalSetSubstitutionValues M η v
      (internalGodelParameterInputTerms n)) ∈ M := (hG i).1 M _ hM hC hw
  rw [hEval M η v hM hC hη hv,
    internalSetEval_rel (internalAssignmentPrefix_valid hv hValues) hr h0 h1,
    internalSetAtomicTruth_eq,internalSetTermValue_bvar,internalSetTermValue_bvar]
  have hZero := internalAssignmentPrefix_value hv hValues (0 : Fin 2)
  have hOne := internalAssignmentPrefix_value hv hValues (1 : Fin 2)
  change (internalAssignmentPrefix M n
      (fun i ↦ G i (internalSetSubstitutionValues M η v
        (internalGodelParameterInputTerms n))) v) ‘ (0 : V) =
      internalGodelEval (internalSetSubstitutionValues M η v
        (internalGodelParameterInputTerms n)) c at hZero
  change (internalAssignmentPrefix M n
      (fun i ↦ G i (internalSetSubstitutionValues M η v
        (internalGodelParameterInputTerms n))) v) ‘ (1 : V) =
      internalGodelEval (internalSetSubstitutionValues M η v
        (internalGodelParameterInputTerms n)) d at hOne
  rw [hZero,hOne]

/-- Carrier elimination preserves full output equality. The syntax is
chosen before the transitive set or its parameter assignment, and its
bound context is exactly the original parameter arity. -/
theorem IsInternalGodelEqualityFormula.exists_carrierFreeFormula {n c d p : V}
    (hp : IsInternalGodelEqualityFormula n c d p) :
    ∃ q : V, IsInternalSetFormula (∅ : V) n q ∧
      ∀ A : V, IsTransitive A → ∀ v : V, IsInternalAssignment A n v →
        (InternalSetEval A ∅ ∅ v q ↔
          internalGodelEval (internalGodelInputAssignment A n v) c =
          internalGodelEval (internalGodelInputAssignment A n v) d) := by
  have hNames : (insert (0 : V) (∅ : V)) = ({0} : V) := by
    ext i
    simp
  have hp' : IsInternalBoundedFormula (insert (0 : V) (∅ : V)) n p :=
    hNames.symm ▸ hp.1
  obtain ⟨q,hq⟩ := hp'.exists_carrierElimination
  refine ⟨q,hq.1,?_⟩
  intro A hA v hv
  obtain ⟨M,hSeed,hM,hClosed⟩ := exists_transitive_godel_closed_hull ({A} : V)
  have hAMem : A ∈ M := hSeed A (mem_singleton_iff.mpr rfl)
  have hAM : A ⊆ M := hM.transitive A hAMem
  let η := quoteNativeTuple ![A]
  have hη : η ∈ M ^ ({0} : V) := by
    rw [← one_def]
    exact quoteNativeTuple_mem_function ![A] (Fin.cases hAMem (fun i ↦ Fin.elim0 i))
  have hCarrier : η ‘ (0 : V) = A := quoteNativeTuple_value ![A] 0
  have hFree : (∅ : V) ∈ A ^ (∅ : V) := (IsInternalAssignment.empty A).2
  have hElim := hq.2 A M ∅ η v hA hAM hv hFree hCarrier
    (fun i hi ↦ False.elim (not_mem_empty hi))
  rw [hNames] at hElim
  have hSem := hp.2 M η v hM hClosed hη (hv.mono_carrier hAM)
  rw [internalGodelParameterInputTerms_values hv hAM hη hCarrier] at hSem
  exact hElim.symm.trans hSem

/-- Full native output equality is expressible over every transitive
carrier using only the original element-parameters, even when one or
both outputs lie outside that carrier. -/
theorem IsInternalGodelExpression.exists_setEqualityFormula {n c d : V}
    (hc : IsInternalGodelExpression (succ n) c)
    (hd : IsInternalGodelExpression (succ n) d) :
    ∃ q : V, IsInternalSetFormula (∅ : V) n q ∧
      ∀ A : V, IsTransitive A → ∀ v : V, IsInternalAssignment A n v →
        (InternalSetEval A ∅ ∅ v q ↔
          internalGodelEval (internalGodelInputAssignment A n v) c =
          internalGodelEval (internalGodelInputAssignment A n v) d) := by
  obtain ⟨p,hp⟩ := hc.exists_equalityFormula hd
  exact hp.exists_carrierFreeFormula

/-- The same full-output comparison is a row of the uniform graph-based
native satisfaction relation. Its formula is hereditarily finite in the
ambient model; the native arity and expression depth need not be externally
standard. This does not assert a bounded checker linking expression codes
to this chosen syntax, or a bound for a whole equality-consumer relation. -/
theorem IsInternalGodelExpression.exists_setEqualityFormula_in_satisfaction {n c d : V}
    (hc : IsInternalGodelExpression (succ n) c)
    (hd : IsInternalGodelExpression (succ n) d) :
    ∃ q ∈ cumulativeHierarchy (ω : V), IsInternalSetFormula (∅ : V) n q ∧
      ∀ A : V, IsTransitive A → ∀ v : V, IsInternalAssignment A n v →
        ((⟨q,v⟩ₖ : V) ∈ nativeClosedAssignmentSatisfaction A ↔
          internalGodelEval (internalGodelInputAssignment A n v) c =
          internalGodelEval (internalGodelInputAssignment A n v) d) := by
  obtain ⟨q,hq,hEval⟩ := hc.exists_setEqualityFormula hd
  refine ⟨q,hq.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _),hq,?_⟩
  intro A hA v hv
  exact kpair_mem_nativeClosedAssignmentSatisfaction_iff.trans (hEval A hA v hv)

end LO.FirstOrder.SetTheory

