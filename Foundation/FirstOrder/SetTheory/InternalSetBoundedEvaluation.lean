module

public import Foundation.FirstOrder.SetTheory.InternalSetBoundedFormulaInduction
public import Foundation.FirstOrder.SetTheory.InternalSetNegationSemantics

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem IsInternalAssignment.mono_carrier {A M n v : V}
    (hv : IsInternalAssignment A n v) (hAM : A ⊆ M) :
    IsInternalAssignment M n v :=
  ⟨hv.1,mem_function_of_mem_function_of_subset hv.2 hAM⟩

omit [V ⊧ₘ* 𝗭𝗙] in
/-- Prepending the same member to the same graph is independent of a
larger carrier once every graph value already belongs to the smaller one. -/
theorem assignmentPrepend_eq_of_subset {A M n v a : V}
    (hv : IsInternalAssignment A n v) (ha : a ∈ A) (hAM : A ⊆ M) :
    assignmentPrepend M n a v = assignmentPrepend A n a v := by
  have hvM := hv.mono_carrier hAM
  apply function_ext (hvM.prepend (hAM _ ha)).2
    ((hv.prepend ha).mono_carrier hAM).2
  intro i hi y _hy hmem
  have hm := (pair_mem_assignmentPrepend.mp hmem).2
  have hyA : y ∈ A := by
    rcases hm with ⟨_,rfl⟩ | ⟨j,hj,_,rfl⟩
    · exact ha
    · exact range_subset_of_mem_function hv.2 _ (value_mem_range hv.2 hj)
  exact pair_mem_assignmentPrepend.mpr ⟨⟨hi,hyA⟩,hm⟩

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem bound_zero {X n : V} (hn : n ∈ (ω : V)) :
    IsInternalSetTerm X (succ n) (internalSetBvar (0 : V)) := by
  apply isInternalSetTerm_bvar_iff.mpr
  refine ⟨ω_succ_closed hn,?_⟩
  letI := IsOrdinal.nat hn
  have h0 : (∅ : V) ∈ succ n :=
    IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n,mem_succ_self n⟩
  simpa only [zero_def] using h0

/-- Native membership-bounded universal semantics in an arbitrary set
carrier. The extra carrier condition is explicit: no transitivity is assumed. -/
theorem internalSetEval_membershipBall {A X ε n v t p : V}
    (hv : IsInternalAssignment A n v) (ht : IsInternalSetTerm X n t)
    (hp : IsInternalSetFormula X (succ n) p) :
    InternalSetEval A X ε v (internalSetMembershipBall t p) ↔
      ∀ x ∈ A, x ∈ internalSetTermValue ε v t →
        InternalSetEval A X ε (assignmentPrepend A n x v) p := by
  have hz : IsInternalSetTerm X (succ n) (internalSetBvar (0 : V)) := bound_zero hv.1
  have hg : IsInternalSetFormula X (succ n)
      (internalSetNRel (1 : V) (internalSetBvar (0 : V)) (internalSetTermShift t)) :=
    isInternalSetFormula_nrel_iff.mpr ⟨ω_succ_closed hv.1,by simp,hz,ht.shift⟩
  unfold internalSetMembershipBall
  rw [internalSetEval_all hv (isInternalSetFormula_or_iff.mpr ⟨hg,hp⟩)]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro hx
  rw [internalSetEval_or (hv.prepend hx) hg hp,
    internalSetEval_nrel (hv.prepend hx) (by simp) hz ht.shift,
    internalSetAtomicTruth_mem,internalSetTermValue_bvar,
    assignmentPrepend_zero hv hx,internalSetTermValue_shift ht hv hx]
  simp only [← imp_iff_not_or]

/-- Native membership-bounded existential semantics, including an
empty carrier and arbitrary native source contexts and codes. -/
theorem internalSetEval_membershipBex {A X ε n v t p : V}
    (hv : IsInternalAssignment A n v) (ht : IsInternalSetTerm X n t)
    (hp : IsInternalSetFormula X (succ n) p) :
    InternalSetEval A X ε v (internalSetMembershipBex t p) ↔
      ∃ x ∈ A, x ∈ internalSetTermValue ε v t ∧
        InternalSetEval A X ε (assignmentPrepend A n x v) p := by
  have hz : IsInternalSetTerm X (succ n) (internalSetBvar (0 : V)) := bound_zero hv.1
  have hg : IsInternalSetFormula X (succ n)
      (internalSetRel (1 : V) (internalSetBvar (0 : V)) (internalSetTermShift t)) :=
    isInternalSetFormula_rel_iff.mpr ⟨ω_succ_closed hv.1,by simp,hz,ht.shift⟩
  unfold internalSetMembershipBex
  rw [internalSetEval_exs hv (isInternalSetFormula_and_iff.mpr ⟨hg,hp⟩)]
  apply exists_congr
  intro x
  apply and_congr_right
  intro hx
  rw [internalSetEval_and (hv.prepend hx) hg hp,
    internalSetEval_rel (hv.prepend hx) (by simp) hz ht.shift,
    internalSetAtomicTruth_mem,internalSetTermValue_bvar,
    assignmentPrepend_zero hv hx,internalSetTermValue_shift ht hv hx]

end LO.FirstOrder.SetTheory
