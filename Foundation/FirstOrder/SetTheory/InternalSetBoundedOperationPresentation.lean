module

public import Foundation.FirstOrder.SetTheory.InternalSetBoundedSubstitution
public import Foundation.FirstOrder.SetTheory.InternalSetBoundedEvaluation
public import Foundation.FirstOrder.SetTheory.GodelExpression

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Native bounded membership and bounded element enumeration. Operation
arguments are a native finite term map, not an external list of terms.
All semantic comparisons use the same transitive, operation-closed set.
In particular neither syntax codes nor an evaluator are added to it. -/
structure InternalSetBoundedOperationPresentation (k : V) (F : V → V) : Prop where
  value_mem : ∀ M w : V, IsTransitive M →
    IsClosedUnderGodelOperations (fun x ↦ x ∈ M) → w ∈ M ^ k → F w ∈ M
  mem : ∀ {X n z t : V}, IsInternalSetTerm X n z →
    t ∈ internalSetTerms X n ^ k →
    ∃ q, IsInternalBoundedFormula X n q ∧
      ∀ M ε v : V, IsTransitive M → IsClosedUnderGodelOperations (fun x ↦ x ∈ M) →
        ε ∈ M ^ X → IsInternalAssignment M n v →
        (InternalSetEval M X ε v q ↔
          internalSetTermValue ε v z ∈ F (internalSetSubstitutionValues M ε v t))
  bex : ∀ {X n t p : V}, t ∈ internalSetTerms X n ^ k →
    IsInternalBoundedFormula X (succ n) p →
    ∃ q, IsInternalBoundedFormula X n q ∧
      ∀ M ε v : V, IsTransitive M → IsClosedUnderGodelOperations (fun x ↦ x ∈ M) →
        ε ∈ M ^ X → IsInternalAssignment M n v →
        (InternalSetEval M X ε v q ↔
          ∃ a ∈ M, a ∈ F (internalSetSubstitutionValues M ε v t) ∧
            InternalSetEval M X ε (assignmentPrepend M n a v) p)

namespace InternalSetBoundedOperationPresentation
variable {k : V} {F : V → V}

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem bound_zero {X n : V} (hn : n ∈ (ω : V)) :
    IsInternalSetTerm X (succ n) (internalSetBvar (0 : V)) := by
  apply isInternalSetTerm_bvar_iff.mpr
  refine ⟨ω_succ_closed hn,?_⟩
  letI := IsOrdinal.nat hn
  have h : (∅ : V) ∈ succ n :=
    IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n,mem_succ_self n⟩
  simpa only [zero_def] using h

/-- Element enumeration already gives membership: enumerate an element
equal to the supplied term. This avoids a second primitive template. -/
theorem of_bex
    (hValue : ∀ M w : V, IsTransitive M →
      IsClosedUnderGodelOperations (fun x ↦ x ∈ M) → w ∈ M ^ k → F w ∈ M)
    (hBex : ∀ {X n t p : V}, t ∈ internalSetTerms X n ^ k →
      IsInternalBoundedFormula X (succ n) p →
      ∃ q, IsInternalBoundedFormula X n q ∧
        ∀ M ε v : V, IsTransitive M → IsClosedUnderGodelOperations (fun x ↦ x ∈ M) →
          ε ∈ M ^ X → IsInternalAssignment M n v →
          (InternalSetEval M X ε v q ↔
            ∃ a ∈ M, a ∈ F (internalSetSubstitutionValues M ε v t) ∧
              InternalSetEval M X ε (assignmentPrepend M n a v) p)) :
    InternalSetBoundedOperationPresentation k F := by
  refine ⟨hValue,?_,hBex⟩
  intro X n z t hz ht
  have hz0 := bound_zero (X := X) hz.1
  have hBody : IsInternalBoundedFormula X (succ n)
      (internalSetRel (0 : V) (internalSetTermShift z) (internalSetBvar (0 : V))) :=
    .rel (by simp) hz.shift hz0
  obtain ⟨q,hq,hEval⟩ := hBex ht hBody
  refine ⟨q,hq,?_⟩
  intro M ε v hM hC hε hv
  rw [hEval M ε v hM hC hε hv]
  have hEq (a : V) (ha : a ∈ M) :
      InternalSetEval M X ε (assignmentPrepend M n a v)
        (internalSetRel (0 : V) (internalSetTermShift z) (internalSetBvar (0 : V))) ↔
        internalSetTermValue ε v z = a := by
    rw [internalSetEval_rel (hv.prepend ha) (by simp) hz.shift hz0,
      internalSetAtomicTruth_eq,internalSetTermValue_shift hz hv ha,
      internalSetTermValue_bvar,assignmentPrepend_zero hv ha]
  constructor
  · rintro ⟨a,ha,hF,hpa⟩
    exact (hEq a ha).mp hpa ▸ hF
  · intro hF
    have hzM := hz.value_mem hε hv
    exact ⟨_,hzM,hF,(hEq _ hzM).mpr rfl⟩

/-- Universal element enumeration is obtained by native negation, not
by an unbounded existential graph witness. -/
theorem ball (P : InternalSetBoundedOperationPresentation k F)
    {X n t p : V} (ht : t ∈ internalSetTerms X n ^ k)
    (hp : IsInternalBoundedFormula X (succ n) p) :
    ∃ q, IsInternalBoundedFormula X n q ∧
      ∀ M ε v : V, IsTransitive M → IsClosedUnderGodelOperations (fun x ↦ x ∈ M) →
        ε ∈ M ^ X → IsInternalAssignment M n v →
        (InternalSetEval M X ε v q ↔
          ∀ a ∈ M, a ∈ F (internalSetSubstitutionValues M ε v t) →
            InternalSetEval M X ε (assignmentPrepend M n a v) p) := by
  obtain ⟨q,hq,hEval⟩ := P.bex ht hp.neg
  refine ⟨internalSetNeg q,hq.neg,?_⟩
  intro M ε v hM hC hε hv
  rw [internalSetEval_neg hv hq.formula,hEval M ε v hM hC hε hv]
  constructor
  · intro h a ha hF
    by_contra hNot
    exact h ⟨a,ha,hF,(internalSetEval_neg (hv.prepend ha) hp.formula).mpr hNot⟩
  · rintro h ⟨a,ha,hF,hNot⟩
    exact (internalSetEval_neg (hv.prepend ha) hp.formula).mp hNot (h a ha hF)

/-- A bounded graph is derived from bounded membership and enumeration.
Both inclusions are checked inside M; transitivity and value closure
justify their equivalence to actual equality of ambient sets. -/
theorem graph (P : InternalSetBoundedOperationPresentation k F)
    {X n z t : V} (hz : IsInternalSetTerm X n z)
    (ht : t ∈ internalSetTerms X n ^ k) :
    ∃ q, IsInternalBoundedFormula X n q ∧
      ∀ M ε v : V, IsTransitive M → IsClosedUnderGodelOperations (fun x ↦ x ∈ M) →
        ε ∈ M ^ X → IsInternalAssignment M n v →
        (InternalSetEval M X ε v q ↔
          internalSetTermValue ε v z = F (internalSetSubstitutionValues M ε v t)) := by
  have h0 := bound_zero (X := X) hz.1
  obtain ⟨a,ha,hEvalA⟩ := P.mem h0 (internalSetShiftMap_mem_function ht)
  have hN : IsInternalBoundedFormula X (succ n)
      (internalSetNRel (1 : V) (internalSetBvar (0 : V)) (internalSetTermShift z)) :=
    .nrel (by simp) h0 hz.shift
  obtain ⟨b,hb,hEvalB⟩ := P.bex ht hN
  refine ⟨internalSetAnd (internalSetMembershipBall z a) (internalSetNeg b),
    (ha.ball hz).and hb.neg,?_⟩
  intro M ε v hM hC hε hv
  rw [internalSetEval_and hv (ha.ball hz).formula hb.formula.neg,
    internalSetEval_membershipBall hv hz ha.formula,
    internalSetEval_neg hv hb.formula,hEvalB M ε v hM hC hε hv]
  have hA (x : V) (hx : x ∈ M) :
      InternalSetEval M X ε (assignmentPrepend M n x v) a ↔
        x ∈ F (internalSetSubstitutionValues M ε v t) := by
    rw [hEvalA M ε _ hM hC hε (hv.prepend hx),
      internalSetTermValue_bvar,assignmentPrepend_zero hv hx,
      internalSetSubstitutionValues_shiftMap ht hε hv hx]
  have hB (x : V) (hx : x ∈ M) :
      InternalSetEval M X ε (assignmentPrepend M n x v)
        (internalSetNRel (1 : V) (internalSetBvar (0 : V)) (internalSetTermShift z)) ↔
        x ∉ internalSetTermValue ε v z := by
    rw [internalSetEval_nrel (hv.prepend hx) (by simp) h0 hz.shift,
      internalSetAtomicTruth_mem,internalSetTermValue_bvar,
      assignmentPrepend_zero hv hx,internalSetTermValue_shift hz hv hx]
  have hzM := hz.value_mem hε hv
  have hFM := P.value_mem M _ hM hC
    (internalSetSubstitutionValues_mem_function ht hε hv)
  constructor
  · rintro ⟨hLeft,hRight⟩
    apply mem_ext_iff.mpr
    intro x
    constructor
    · intro hx
      have hxM := hM.transitive _ hzM _ hx
      exact (hA x hxM).mp (hLeft x hxM hx)
    · intro hx
      have hxM := hM.transitive _ hFM _ hx
      by_contra hn
      exact hRight ⟨x,hxM,hx,(hB x hxM).mpr hn⟩
  · intro he
    constructor
    · intro x hxM hx
      exact (hA x hxM).mpr (he ▸ hx)
    · rintro ⟨x,hxM,hx,hNot⟩
      exact (hB x hxM).mp hNot (he.symm ▸ hx)

end InternalSetBoundedOperationPresentation
end LO.FirstOrder.SetTheory
