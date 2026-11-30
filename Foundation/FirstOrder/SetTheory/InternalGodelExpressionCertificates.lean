module

public import Foundation.FirstOrder.SetTheory.InternalGodelProductPresentations
public import Foundation.FirstOrder.SetTheory.InternalGodelPermutationPresentations
public import Foundation.FirstOrder.SetTheory.InternalSetBoundedFunctionDefinability
public import Foundation.FirstOrder.SetTheory.InternalGodelTraceFormulas
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Every native binary opcode has a bounded substitution certificate. -/
theorem internalGodelBinaryFunctionCertificate {o : V} (ho : o ∈ (5 : V)) :
    IsInternalSetBoundedFunctionCertificate (2 : V)
      (fun w ↦ internalGodelBinaryValue o (w ‘ (0 : V)) (w ‘ (1 : V))) := by
  obtain ⟨j,rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
  fin_cases j
  · change IsInternalSetBoundedFunctionCertificate (2 : V) (fun w ↦ internalGodelBinaryValue (0 : V) (w ‘ (0 : V)) (w ‘ (1 : V)))
    simpa only [internalGodelBinaryValue_zero] using internalGodelDoubletonFunctionCertificate (V := V)
  · letI : ℒₛₑₜ-function₁[V] (fun w : V ↦ (w ‘ (0 : V)) ×ˢ (w ‘ (1 : V))) := by definability
    change IsInternalSetBoundedFunctionCertificate (2 : V) (fun w ↦ internalGodelBinaryValue (1 : V) (w ‘ (0 : V)) (w ‘ (1 : V)))
    simpa only [internalGodelBinaryValue_one] using internalGodelProdPresentation.certificate (V := V)
  · letI : ℒₛₑₜ-function₁[V] (fun w : V ↦ membershipRestriction (w ‘ (0 : V)) (w ‘ (1 : V))) := by definability
    change IsInternalSetBoundedFunctionCertificate (2 : V) (fun w ↦ internalGodelBinaryValue (2 : V) (w ‘ (0 : V)) (w ‘ (1 : V)))
    simpa only [internalGodelBinaryValue_two] using internalGodelMembershipRestrictionPresentation.certificate (V := V)
  · letI : ℒₛₑₜ-function₁[V] (fun w : V ↦ (w ‘ (0 : V)) \ (w ‘ (1 : V))) := by definability
    change IsInternalSetBoundedFunctionCertificate (2 : V) (fun w ↦ internalGodelBinaryValue (3 : V) (w ‘ (0 : V)) (w ‘ (1 : V)))
    simpa only [internalGodelBinaryValue_three] using internalGodelDiffPresentation.certificate (V := V)
  · letI : ℒₛₑₜ-function₁[V] (fun w : V ↦ (w ‘ (0 : V)) ∩ (w ‘ (1 : V))) := by definability
    change IsInternalSetBoundedFunctionCertificate (2 : V) (fun w ↦ internalGodelBinaryValue (4 : V) (w ‘ (0 : V)) (w ‘ (1 : V)))
    simpa only [internalGodelBinaryValue_four] using internalGodelInterPresentation.certificate (V := V)

/-- Every native unary opcode has a bounded substitution certificate. -/
theorem internalGodelUnaryFunctionCertificate {o : V} (ho : o ∈ (5 : V)) :
    IsInternalSetBoundedFunctionCertificate (1 : V)
      (fun w ↦ internalGodelUnaryValue o (w ‘ (0 : V))) := by
  obtain ⟨j,rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
  fin_cases j
  · letI : ℒₛₑₜ-function₁[V] (fun w : V ↦ ⋃ˢ (w ‘ (0 : V))) := by definability
    change IsInternalSetBoundedFunctionCertificate (1 : V) (fun w ↦ internalGodelUnaryValue (0 : V) (w ‘ (0 : V)))
    simpa only [internalGodelUnaryValue_zero] using internalGodelSUnionPresentation.certificate (V := V)
  · letI : ℒₛₑₜ-function₁[V] (fun w : V ↦ domain (w ‘ (0 : V))) := by definability
    change IsInternalSetBoundedFunctionCertificate (1 : V) (fun w ↦ internalGodelUnaryValue (1 : V) (w ‘ (0 : V)))
    simpa only [internalGodelUnaryValue_one] using internalGodelDomainPresentation.certificate (V := V)
  · letI : ℒₛₑₜ-function₁[V] (fun w : V ↦ inverse (w ‘ (0 : V))) := by definability
    change IsInternalSetBoundedFunctionCertificate (1 : V) (fun w ↦ internalGodelUnaryValue (2 : V) (w ‘ (0 : V)))
    simpa only [internalGodelUnaryValue_two] using internalGodelInversePresentation.certificate (V := V)
  · letI : ℒₛₑₜ-function₁[V] (fun w : V ↦ tripleCycle (w ‘ (0 : V))) := by definability
    change IsInternalSetBoundedFunctionCertificate (1 : V) (fun w ↦ internalGodelUnaryValue (3 : V) (w ‘ (0 : V)))
    simpa only [internalGodelUnaryValue_three] using internalGodelTripleCyclePresentation.certificate (V := V)
  · letI : ℒₛₑₜ-function₁[V] (fun w : V ↦ tripleSwap (w ‘ (0 : V))) := by definability
    change IsInternalSetBoundedFunctionCertificate (1 : V) (fun w ↦ internalGodelUnaryValue (4 : V) (w ‘ (0 : V)))
    simpa only [internalGodelUnaryValue_four] using internalGodelTripleSwapPresentation.certificate (V := V)

/-- All internally finite expressions, including nonstandard arities and
depths, admit genuine native bounded body substitution. The induction
motive itself is a definable predicate of native codes. -/
theorem IsInternalGodelExpression.boundedFunctionCertificate {n c : V}
    (hc : IsInternalGodelExpression n c) :
    IsInternalSetBoundedFunctionCertificate n (fun w ↦ internalGodelEval w c) := by
  let F : V → V → V := fun c w ↦ internalGodelEval w c
  letI : ℒₛₑₜ-function₂[V] F := by definability
  apply IsInternalGodelExpression.induction
    (fun n c ↦ IsInternalSetBoundedFunctionCertificate n (F c))
    (IsInternalSetBoundedFunctionCertificate.definable_family F) ?_ ?_ ?_ hc
  · intro n i _hn hi
    exact (IsInternalSetBoundedFunctionCertificate.projection hi).congr
      (fun w ↦ (internalGodelEval_var w i).symm)
  · intro n o p q ho _hp _hq hP hQ
    let G : Fin 2 → V → V := ![F p,F q]
    have hG : ∀ i, IsInternalSetBoundedFunctionCertificate n (G i) :=
      Fin.cases hP (Fin.cases hQ (fun i ↦ Fin.elim0 i))
    apply ((internalGodelBinaryFunctionCertificate ho).comp hG).congr
    intro w
    have h0 : (quoteNativeTuple (fun i ↦ G i w)) ‘ (0 : V) = internalGodelEval w p :=
      quoteNativeTuple_value (fun i ↦ G i w) 0
    have h1 : (quoteNativeTuple (fun i ↦ G i w)) ‘ (1 : V) = internalGodelEval w q :=
      quoteNativeTuple_value (fun i ↦ G i w) 1
    change internalGodelBinaryValue o _ _ = internalGodelEval w (internalGodelBinary o p q)
    rw [h0,h1,internalGodelEval_binary]
  · intro n o p ho _hp hP
    let G : Fin 1 → V → V := ![F p]
    have hG : ∀ i, IsInternalSetBoundedFunctionCertificate n (G i) :=
      Fin.cases hP (fun i ↦ Fin.elim0 i)
    apply ((internalGodelUnaryFunctionCertificate ho).comp hG).congr
    intro w
    have h0 : (quoteNativeTuple (fun i ↦ G i w)) ‘ (0 : V) = internalGodelEval w p :=
      quoteNativeTuple_value (fun i ↦ G i w) 0
    change internalGodelUnaryValue o _ = internalGodelEval w (internalGodelUnary o p)
    rw [h0,internalGodelEval_unary]

/-- Native expression membership is bounded with the carrier as its only
auxiliary free name. No syntax, evaluation history, or operation value is
introduced as an object parameter. -/
theorem IsInternalGodelExpression.exists_membershipFormula {n c : V}
    (hc : IsInternalGodelExpression (succ n) c) :
    ∃ p : V, IsInternalGodelMembershipFormula n c p := by
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive _ hc.arity_mem_omega _ (mem_succ_self n)
  have h0 : IsInternalSetTerm ({0} : V) (succ (succ n)) (internalSetBvar (0 : V)) :=
    isInternalSetTerm_bvar_iff.mpr
      ⟨ω_succ_closed (ω_succ_closed hn),internalSetNativeContext_prefixIndex hn (0 : Fin 2)⟩
  have h1 : IsInternalSetTerm ({0} : V) (succ (succ n)) (internalSetBvar (1 : V)) :=
    isInternalSetTerm_bvar_iff.mpr
      ⟨ω_succ_closed (ω_succ_closed hn),internalSetNativeContext_prefixIndex hn (1 : Fin 2)⟩
  have hr : (1 : V) ∈ (2 : V) := by simp
  have hp : IsInternalBoundedFormula ({0} : V) (succ (succ n))
      (internalSetRel 1 (internalSetBvar 1) (internalSetBvar 0)) := .rel hr h1 h0
  have hT := internalGodelInputTerms_mem_function hn
  obtain ⟨q,hq⟩ := hc.boundedFunctionCertificate.eliminate hT hp
  refine ⟨q,hq.1,?_⟩
  intro M η w hM hC hη hw
  have hResult := hc.boundedFunctionCertificate.value_mem hM hC
    (internalSetSubstitutionValues_mem_function hT hη hw)
  rw [hq.2 M η w hM hC hη hw,
    internalSetEval_rel (hw.prepend hResult) hr h1 h0,
    internalSetAtomicTruth_mem,internalSetTermValue_bvar,internalSetTermValue_bvar]
  have hz : (0 : V) ∈ succ n := by
    letI := IsOrdinal.nat hn
    simpa only [zero_def] using
      (IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n,mem_succ_self n⟩ : (∅ : V) ∈ succ n)
  change (assignmentPrepend M (succ n) _ w) ‘ (succ (0 : V)) ∈
    (assignmentPrepend M (succ n) _ w) ‘ (0 : V) ↔ _
  rw [assignmentPrepend_succ hw hResult hz,assignmentPrepend_zero hw hResult]

end LO.FirstOrder.SetTheory
