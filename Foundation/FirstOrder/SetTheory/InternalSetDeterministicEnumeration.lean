module

public import Foundation.FirstOrder.SetTheory.InternalSetBoundedOperationPresentation
public import Foundation.FirstOrder.SetTheory.InternalGodelBasicEnumerationTemplates

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Correctness of one explicitly supplied native element-enumeration
compiler. The compiler is data, not a choice of a formula satisfying a
semantic specification. Its first-order definability is a separate
hypothesis wherever it is needed. -/
structure IsInternalSetDeterministicEnumerator (k : V) (F : V → V)
    (E : V → V → V → V → V) : Prop where
  value_mem : ∀ M w : V, IsTransitive M →
    IsClosedUnderGodelOperations (fun x ↦ x ∈ M) → w ∈ M ^ k → F w ∈ M
  bounded : ∀ {X n t p : V}, t ∈ internalSetTerms X n ^ k →
    IsInternalBoundedFormula X (succ n) p →
    IsInternalBoundedFormula X n (E X n t p)
  eval : ∀ {X n t p : V}, t ∈ internalSetTerms X n ^ k →
    IsInternalBoundedFormula X (succ n) p →
    ∀ {M ε v : V}, IsTransitive M →
      IsClosedUnderGodelOperations (fun x ↦ x ∈ M) →
      ε ∈ M ^ X → IsInternalAssignment M n v →
      (InternalSetEval M X ε v (E X n t p) ↔
        ∃ a ∈ M, a ∈ F (internalSetSubstitutionValues M ε v t) ∧
          InternalSetEval M X ε (assignmentPrepend M n a v) p)

/-- Universal enumeration is a fixed native negation template. -/
noncomputable def internalSetEnumeratorBall (E : V → V → V → V → V)
    (X n t p : V) : V :=
  internalSetNeg (E X n t (internalSetNeg p))

/-- Membership is enumeration with the fixed equality body comparing
the shifted supplied term with the new bound variable. -/
noncomputable def internalSetEnumeratorMem (E : V → V → V → V → V)
    (X n z t : V) : V :=
  E X n t (internalSetRel (0 : V) (internalSetTermShift z) (internalSetBvar (0 : V)))

/-- No correctness or definability assumption on F is hidden here. -/
instance internalSetEnumeratorBall.definable (E : V → V → V → V → V)
    [ℒₛₑₜ-function₄[V] E] :
    ℒₛₑₜ-function₄[V] (internalSetEnumeratorBall E) :=
  Language.DefinableFunction₁.comp (F := internalSetNeg)
    (Language.DefinableFunction₄.comp (F := E)
      (.projection 0) (.projection 1) (.projection 2)
      (Language.DefinableFunction₁.comp (F := internalSetNeg) (.projection 3)))

instance internalSetEnumeratorMem.definable (E : V → V → V → V → V)
    [ℒₛₑₜ-function₄[V] E] :
    ℒₛₑₜ-function₄[V] (internalSetEnumeratorMem E) :=
  Language.DefinableFunction₄.comp (F := E)
    (.projection 0) (.projection 1) (.projection 3)
    (Language.DefinableFunction₃.comp (F := internalSetRel)
      (.const (0 : V))
      (Language.DefinableFunction₁.comp (F := internalSetTermShift) (.projection 2))
      (.const (internalSetBvar (0 : V))))

namespace IsInternalSetDeterministicEnumerator
variable {k : V} {F : V → V} {E : V → V → V → V → V}

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem bound_zero {X n : V} (hn : n ∈ (ω : V)) :
    IsInternalSetTerm X (succ n) (internalSetBvar (0 : V)) := by
  apply isInternalSetTerm_bvar_iff.mpr
  refine ⟨ω_succ_closed hn,?_⟩
  letI := IsOrdinal.nat hn
  have h : (∅ : V) ∈ succ n :=
    IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n,mem_succ_self n⟩
  simpa only [zero_def] using h

theorem ball_bounded (P : IsInternalSetDeterministicEnumerator k F E)
    {X n t p : V} (ht : t ∈ internalSetTerms X n ^ k)
    (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula X n (internalSetEnumeratorBall E X n t p) :=
  (P.bounded ht hp.neg).neg

theorem ball_eval (P : IsInternalSetDeterministicEnumerator k F E)
    {M X n t p ε v : V}
    (ht : t ∈ internalSetTerms X n ^ k)
    (hp : IsInternalBoundedFormula X (succ n) p)
    (hM : IsTransitive M) (hC : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) :
    InternalSetEval M X ε v (internalSetEnumeratorBall E X n t p) ↔
      ∀ a ∈ M, a ∈ F (internalSetSubstitutionValues M ε v t) →
        InternalSetEval M X ε (assignmentPrepend M n a v) p := by
  unfold internalSetEnumeratorBall
  rw [internalSetEval_neg hv (P.bounded ht hp.neg).formula,
    P.eval ht hp.neg hM hC hε hv]
  constructor
  · intro h a ha hF
    by_contra hNot
    exact h ⟨a,ha,hF,(internalSetEval_neg (hv.prepend ha) hp.formula).mpr hNot⟩
  · rintro h ⟨a,ha,hF,hNot⟩
    exact (internalSetEval_neg (hv.prepend ha) hp.formula).mp hNot (h a ha hF)

theorem mem_bounded (P : IsInternalSetDeterministicEnumerator k F E)
    {X n z t : V} (hz : IsInternalSetTerm X n z)
    (ht : t ∈ internalSetTerms X n ^ k) :
    IsInternalBoundedFormula X n (internalSetEnumeratorMem E X n z t) :=
  P.bounded ht (.rel (by simp) hz.shift (bound_zero hz.1))

theorem mem_eval (P : IsInternalSetDeterministicEnumerator k F E)
    {M X n z t ε v : V}
    (hz : IsInternalSetTerm X n z) (ht : t ∈ internalSetTerms X n ^ k)
    (hM : IsTransitive M) (hC : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) :
    InternalSetEval M X ε v (internalSetEnumeratorMem E X n z t) ↔
      internalSetTermValue ε v z ∈ F (internalSetSubstitutionValues M ε v t) := by
  have h0 := bound_zero (X := X) hz.1
  have hp : IsInternalBoundedFormula X (succ n)
      (internalSetRel (0 : V) (internalSetTermShift z) (internalSetBvar (0 : V))) :=
    .rel (by simp) hz.shift h0
  unfold internalSetEnumeratorMem
  rw [P.eval ht hp hM hC hε hv]
  have hEq (a : V) (ha : a ∈ M) :
      InternalSetEval M X ε (assignmentPrepend M n a v)
        (internalSetRel (0 : V) (internalSetTermShift z) (internalSetBvar (0 : V))) ↔
        internalSetTermValue ε v z = a := by
    rw [internalSetEval_rel (hv.prepend ha) (by simp) hz.shift h0,
      internalSetAtomicTruth_eq,internalSetTermValue_shift hz hv ha,
      internalSetTermValue_bvar,assignmentPrepend_zero hv ha]
  constructor
  · rintro ⟨a,ha,hF,hpa⟩
    exact (hEq a ha).mp hpa ▸ hF
  · intro hF
    have hzM := hz.value_mem hε hv
    exact ⟨_,hzM,hF,(hEq _ hzM).mpr rfl⟩

/-- Forgetting the explicit compiler recovers the earlier semantic
presentation, without selecting or changing any syntax. -/
theorem presentation (P : IsInternalSetDeterministicEnumerator k F E) :
    InternalSetBoundedOperationPresentation k F := by
  apply InternalSetBoundedOperationPresentation.of_bex P.value_mem
  intro X n t p ht hp
  refine ⟨E X n t p,P.bounded ht hp,?_⟩
  intro M ε v hM hC hε hv
  exact P.eval ht hp hM hC hε hv

end IsInternalSetDeterministicEnumerator

/-- The five basic deterministic templates realize their actual operations.
Only closure uses the older presentation; no syntax is extracted from it. -/
theorem internalGodelDoubletonEnumeration_deterministic :
    IsInternalSetDeterministicEnumerator (2 : V)
      (fun w ↦ doubleton (w ‘ (0 : V)) (w ‘ (1 : V)))
      internalGodelDoubletonEnumeration := by
  refine ⟨internalGodelDoubletonPresentation.value_mem,?_,?_⟩
  · intro X n t p ht hp
    exact internalGodelDoubletonEnumeration_bounded ht hp
  · intro X n t p ht hp M ε v hM _hC hε hv
    exact eval_internalGodelDoubletonEnumeration hM ht hp hε hv

theorem internalGodelDiffEnumeration_deterministic :
    IsInternalSetDeterministicEnumerator (2 : V)
      (fun w ↦ (w ‘ (0 : V)) \ (w ‘ (1 : V))) internalGodelDiffEnumeration := by
  refine ⟨internalGodelDiffPresentation.value_mem,?_,?_⟩
  · intro X n t p ht hp
    exact internalGodelDiffEnumeration_bounded ht hp
  · intro X n t p ht hp M ε v hM _hC hε hv
    exact eval_internalGodelDiffEnumeration hM ht hp hε hv

theorem internalGodelInterEnumeration_deterministic :
    IsInternalSetDeterministicEnumerator (2 : V)
      (fun w ↦ (w ‘ (0 : V)) ∩ (w ‘ (1 : V))) internalGodelInterEnumeration := by
  refine ⟨internalGodelInterPresentation.value_mem,?_,?_⟩
  · intro X n t p ht hp
    exact internalGodelInterEnumeration_bounded ht hp
  · intro X n t p ht hp M ε v hM _hC hε hv
    exact eval_internalGodelInterEnumeration hM ht hp hε hv

theorem internalGodelSUnionEnumeration_deterministic :
    IsInternalSetDeterministicEnumerator (1 : V)
      (fun w ↦ ⋃ˢ (w ‘ (0 : V))) internalGodelSUnionEnumeration := by
  refine ⟨internalGodelSUnionPresentation.value_mem,?_,?_⟩
  · intro X n t p ht hp
    exact internalGodelSUnionEnumeration_bounded ht hp
  · intro X n t p ht hp M ε v hM _hC hε hv
    exact eval_internalGodelSUnionEnumeration hM ht hp hε hv

theorem internalGodelDomainEnumeration_deterministic :
    IsInternalSetDeterministicEnumerator (1 : V)
      (fun w ↦ domain (w ‘ (0 : V))) internalGodelDomainEnumeration := by
  refine ⟨internalGodelDomainPresentation.value_mem,?_,?_⟩
  · intro X n t p ht hp
    exact internalGodelDomainEnumeration_bounded ht hp
  · intro X n t p ht hp M ε v hM _hC hε hv
    exact eval_internalGodelDomainEnumeration hM ht hp hε hv

end LO.FirstOrder.SetTheory

