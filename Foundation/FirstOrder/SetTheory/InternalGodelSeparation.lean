module

public import Foundation.FirstOrder.SetTheory.InternalGodelParameterPinning
public import Foundation.FirstOrder.SetTheory.InternalGodelSatisfactionCorrectness

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A native formula is compiled to a tuple sieve, pinned to the native
parameter inputs, and projected to its distinguished value coordinate.
Only the original ten expression constructors occur in the result. -/
noncomputable def internalGodelSeparationExpr (n p : V) : V :=
  internalGodelUnary 1 (internalGodelUnary 2
    (internalGodelPinPrefix n n (internalGodelSatExpr (succ n) p)))

instance internalGodelSeparationExpr.definable :
    ℒₛₑₜ-function₂[V] internalGodelSeparationExpr := by
  change Language.DefinableFunction ℒₛₑₜ (fun w : Fin 2 → V ↦
    internalGodelUnary 1 (internalGodelUnary 2
      (internalGodelPinPrefix (w 0) (w 0) (internalGodelSatExpr (succ (w 0)) (w 1)))))
  exact Language.DefinableFunction₂.comp (F := internalGodelUnary)
    (Language.DefinableFunction.const 1)
    (Language.DefinableFunction₂.comp (F := internalGodelUnary)
      (Language.DefinableFunction.const 2)
      (Language.DefinableFunction₃.comp (F := internalGodelPinPrefix)
        (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 0)
        (Language.DefinableFunction₂.comp (F := internalGodelSatExpr)
          (Language.DefinableFunction₁.comp (F := succ)
            (Language.DefinableFunction.projection 0))
          (Language.DefinableFunction.projection 1))))

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem separation_one_subset {n : V} (hn : n ∈ (ω : V)) : (1 : V) ⊆ succ n := by
  letI := IsOrdinal.nat hn
  intro x hx
  have hx0 : x = (0 : V) := mem_singleton_iff.mp ((one_def (V := V)) ▸ hx)
  subst x
  have h : (∅ : V) ∈ succ n := IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n,mem_succ_self n⟩
  simpa only [zero_def] using h

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem separation_opcode (i : Fin 5) : ((i : ℕ) : V) ∈ (5 : V) :=
  (SetSyntaxQuotation.natCode_mem_iff i 5).mpr i.isLt

theorem internalGodelSeparationExpr_valid {n p : V} (hn : n ∈ (ω : V))
    (hp : IsInternalSetFormula (∅ : V) (succ n) p) :
    IsInternalGodelExpression (succ n) (internalGodelSeparationExpr n p) :=
  isInternalGodelExpression_unary_iff.mpr ⟨separation_opcode 1,
    isInternalGodelExpression_unary_iff.mpr ⟨separation_opcode 2,
      internalGodelPinPrefix_valid hn
        ((internalGodelSatExpr_valid hp).mono_arity (ω_succ_closed hn) (separation_one_subset hn))
        hn (subset_refl n)⟩⟩

/-- Exact native separation semantics, including zero parameters and
nonstandard formula depths or parameter arities. No choice is used. -/
theorem mem_eval_internalGodelSeparationExpr {A n p v : V}
    (hp : IsInternalSetFormula (∅ : V) (succ n) p)
    (hv : IsInternalAssignment A n v) (x : V) :
    x ∈ internalGodelEval (internalGodelInputAssignment A n v) (internalGodelSeparationExpr n p) ↔
      x ∈ A ∧ InternalSetEval A ∅ ∅ (assignmentPrepend A n x v) p := by
  let env := internalGodelInputAssignment A n v
  have hA : env ‘ (0 : V) = A := internalGodelInputAssignment_zero hv
  have hSub := internalGodelSatExpr_subset hp env
  have hPin (z : V) := mem_eval_internalGodelPinPrefix hv.1 hv.1 (subset_refl n) env hSub z
  rw [internalGodelSeparationExpr,internalGodelEval_unary,internalGodelUnaryValue_one,
    internalGodelEval_unary,internalGodelUnaryValue_two,mem_domain_iff]
  simp only [kpair_mem_inverse_iff]
  change (∃ t, ⟨t,x⟩ₖ ∈ internalGodelEval env
      (internalGodelPinPrefix n n (internalGodelSatExpr (succ n) p))) ↔ _
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨hSat,hParams⟩ := (hPin _).mp ht
    have hBox := hSub _ hSat
    rw [hA,internalGodelTupleProduct_succ hv.1] at hBox
    have hx := (kpair_mem_iff.mp hBox).2
    have hShape := ((mem_internalGodelTupleProduct_iff (ω_succ_closed hv.1)
      (env ‘ (0 : V)) (⟨t,x⟩ₖ : V)).mp (hSub _ hSat)).1
    have hCode : (⟨t,x⟩ₖ : V) =
        internalGodelTupleCode (succ n) (assignmentPrepend A n x v) := by
      apply internalGodelTupleCode_eq_of_reads (ω_succ_closed hv.1) hShape
      intro i hi
      rcases internalAssignmentIndex_cases hv.1 hi with rfl | ⟨j,hj,rfl⟩
      · rw [internalGodelTupleRead_zero,kpair.π₂_kpair,assignmentPrepend_zero hv hx]
      · rw [hParams j hj,internalGodelInputAssignment_succ hv hj,assignmentPrepend_succ hv hx hj]
    have hAssignment : IsInternalAssignment (env ‘ (0 : V)) (succ n)
        (assignmentPrepend A n x v) := hA.symm ▸ hv.prepend hx
    have hTruth := (internalGodelSatExpr_code hp hAssignment).mp (hCode ▸ hSat)
    exact ⟨hx,hA ▸ hTruth⟩
  · rintro ⟨hx,hTruth⟩
    let w := assignmentPrepend A n x v
    have hw : IsInternalAssignment (env ‘ (0 : V)) (succ n) w := hA.symm ▸ hv.prepend hx
    have hSat : internalGodelTupleCode (succ n) w ∈
        internalGodelEval env (internalGodelSatExpr (succ n) p) :=
      (internalGodelSatExpr_code hp hw).mpr (hA.symm ▸ hTruth)
    refine ⟨internalGodelTupleCode n v,?_⟩
    apply (hPin _).mpr
    constructor
    · simpa only [w,internalGodelTupleCode_prepend hv hx] using hSat
    · intro j hj
      rw [internalGodelTupleRead_succ_kpair (IsOrdinal.ω.transitive _ hv.1 _ hj),
        (internalGodelTupleCode_spec hv.1 v).2 j hj,internalGodelInputAssignment_succ hv hj]

/-- Every subset in the fully native Def power set has a genuinely
internally finite ten-operation expression. This direction does not
require a transitive carrier. -/
theorem IsSetDefinableSubset.internallyGodelGenerated {A B : V}
    (h : IsSetDefinableSubset A B) : IsInternalGodelGenerated A B := by
  obtain ⟨hBA,n,p,v,hp,hv,hDef⟩ := h
  refine ⟨n,v,internalGodelSeparationExpr n p,hv,
    internalGodelSeparationExpr_valid hv.1 hp,?_⟩
  apply mem_ext
  intro x
  rw [mem_eval_internalGodelSeparationExpr hp hv x]
  exact ⟨fun hx ↦ ⟨hBA x hx,(hDef x (hBA x hx)).mp hx⟩,
    fun hx ↦ (hDef x hx.1).mpr hx.2⟩

theorem internallyGodelGenerated_of_mem_definablePowerSet {A B : V}
    (h : B ∈ definablePowerSet A) : IsInternalGodelGenerated A B :=
  (mem_definablePowerSet.mp h).internallyGodelGenerated

/-- The forward Def closure result is uniform over native formula codes,
not merely external quoted formulas. -/
theorem IsSetDefinableSubset.mem_definableClosedClass {A B : V}
    (h : IsSetDefinableSubset A B) {U : V → Prop}
    (hDef : ℒₛₑₜ-predicate[V] U) (hU : IsClosedUnderGodelOperations U)
    (hA : U A) (hMembers : ∀ x ∈ A, U x) : U B :=
  h.internallyGodelGenerated.mem_definableClosedClass hDef hU hA hMembers

end LO.FirstOrder.SetTheory
