module

public import Foundation.FirstOrder.SetTheory.InternalSetDeterministicEnumeration
public import Foundation.FirstOrder.SetTheory.InternalSetSyntaxRankBounds

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A deterministic full equality graph built from element enumeration.
Both inclusions are tested; no semantic witness is selected as syntax. -/
noncomputable def internalSetEnumeratorGraph (E : V → V → V → V → V)
    (X n z t : V) : V :=
  internalSetAnd
    (internalSetMembershipBall z
      (internalSetEnumeratorMem E X (succ n) (internalSetBvar (0 : V))
        (internalSetShiftMap X n t)))
    (internalSetNeg
      (E X n t (internalSetNRel (1 : V) (internalSetBvar (0 : V))
        (internalSetTermShift z))))

instance internalSetEnumeratorGraph.definable (E : V → V → V → V → V)
    [ℒₛₑₜ-function₄[V] E] : ℒₛₑₜ-function₄[V] (internalSetEnumeratorGraph E) := by
  exact Language.DefinableFunction₂.comp (F := internalSetAnd)
    (Language.DefinableFunction₂.comp (F := internalSetMembershipBall) (.projection 2)
      (Language.DefinableFunction₄.comp (F := internalSetEnumeratorMem E)
        (.projection 0)
        (Language.DefinableFunction₁.comp (F := succ) (.projection 1))
        (.const (internalSetBvar (0 : V)))
        (Language.DefinableFunction₃.comp (F := internalSetShiftMap)
          (.projection 0) (.projection 1) (.projection 3))))
    (Language.DefinableFunction₁.comp (F := internalSetNeg)
      (Language.DefinableFunction₄.comp (F := E)
        (.projection 0) (.projection 1) (.projection 3)
        (Language.DefinableFunction₃.comp (F := internalSetNRel)
          (.const (1 : V)) (.const (internalSetBvar (0 : V)))
          (Language.DefinableFunction₁.comp (F := internalSetTermShift) (.projection 2)))))

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem graph_bound_zero {X n : V} (hn : n ∈ (ω : V)) :
    IsInternalSetTerm X (succ n) (internalSetBvar (0 : V)) := by
  apply isInternalSetTerm_bvar_iff.mpr
  refine ⟨ω_succ_closed hn,?_⟩
  letI := IsOrdinal.nat hn
  have h : (∅ : V) ∈ succ n := IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n,mem_succ_self n⟩
  simpa only [zero_def] using h

namespace IsInternalSetDeterministicEnumerator
variable {k : V} {F : V → V} {E : V → V → V → V → V}

theorem graph_bounded (hE : IsInternalSetDeterministicEnumerator k F E)
    {X n z t : V} (hz : IsInternalSetTerm X n z)
    (ht : t ∈ internalSetTerms X n ^ k) :
    IsInternalBoundedFormula X n (internalSetEnumeratorGraph E X n z t) := by
  have h0 := graph_bound_zero (X := X) hz.1
  have hA := hE.mem_bounded h0 (internalSetShiftMap_mem_function ht)
  have hN : IsInternalBoundedFormula X (succ n)
      (internalSetNRel (1 : V) (internalSetBvar (0 : V)) (internalSetTermShift z)) :=
    .nrel (by simp) h0 hz.shift
  exact (hA.ball hz).and (hE.bounded ht hN).neg

/-- Actual ambient-set equality, not equality of traces on the carrier.
Transitivity and value closure are used for both ambient inclusions. -/
theorem graph_eval (hE : IsInternalSetDeterministicEnumerator k F E)
    {X n z t M ε v : V} (hz : IsInternalSetTerm X n z)
    (ht : t ∈ internalSetTerms X n ^ k)
    (hM : IsTransitive M) (hC : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) :
    InternalSetEval M X ε v (internalSetEnumeratorGraph E X n z t) ↔
      internalSetTermValue ε v z = F (internalSetSubstitutionValues M ε v t) := by
  have h0 := graph_bound_zero (X := X) hz.1
  have hA := hE.mem_bounded h0 (internalSetShiftMap_mem_function ht)
  have hN : IsInternalBoundedFormula X (succ n)
      (internalSetNRel (1 : V) (internalSetBvar (0 : V)) (internalSetTermShift z)) :=
    .nrel (by simp) h0 hz.shift
  have hB := hE.bounded ht hN
  unfold internalSetEnumeratorGraph
  rw [internalSetEval_and hv (hA.ball hz).formula hB.formula.neg,
    internalSetEval_membershipBall hv hz hA.formula,
    internalSetEval_neg hv hB.formula,hE.eval ht hN hM hC hε hv]
  have hLeft (x : V) (hx : x ∈ M) :
      InternalSetEval M X ε (assignmentPrepend M n x v)
        (internalSetEnumeratorMem E X (succ n) (internalSetBvar (0 : V))
          (internalSetShiftMap X n t)) ↔
        x ∈ F (internalSetSubstitutionValues M ε v t) := by
    rw [hE.mem_eval h0 (internalSetShiftMap_mem_function ht) hM hC hε (hv.prepend hx),
      internalSetTermValue_bvar,assignmentPrepend_zero hv hx,
      internalSetSubstitutionValues_shiftMap ht hε hv hx]
  have hRight (x : V) (hx : x ∈ M) :
      InternalSetEval M X ε (assignmentPrepend M n x v)
        (internalSetNRel (1 : V) (internalSetBvar (0 : V)) (internalSetTermShift z)) ↔
        x ∉ internalSetTermValue ε v z := by
    rw [internalSetEval_nrel (hv.prepend hx) (by simp) h0 hz.shift,
      internalSetAtomicTruth_mem,internalSetTermValue_bvar,
      assignmentPrepend_zero hv hx,internalSetTermValue_shift hz hv hx]
  have hzM := hz.value_mem hε hv
  have hFM := hE.value_mem M _ hM hC (internalSetSubstitutionValues_mem_function ht hε hv)
  constructor
  · rintro ⟨hSubset,hNoCounterexample⟩
    apply mem_ext_iff.mpr
    intro x
    constructor
    · intro hx
      have hxM := hM.transitive _ hzM _ hx
      exact (hLeft x hxM).mp (hSubset x hxM hx)
    · intro hx
      have hxM := hM.transitive _ hFM _ hx
      by_contra hn
      exact hNoCounterexample ⟨x,hxM,hx,(hRight x hxM).mpr hn⟩
  · intro he
    constructor
    · intro x hxM hx
      exact (hLeft x hxM).mpr (he ▸ hx)
    · rintro ⟨x,hxM,hx,hNot⟩
      exact (hRight x hxM).mp hNot (he.symm ▸ hx)

/-- Grammar alone yields actual HF output from pointwise HF free names.
This does not assert existence of a bounded production checker for E. -/
theorem graph_mem_cumulativeHierarchy_omega (hE : IsInternalSetDeterministicEnumerator k F E)
    {X n z t : V}
    (hz : IsInternalSetTerm X n z) (ht : t ∈ internalSetTerms X n ^ k)
    (hX : X ⊆ cumulativeHierarchy (ω : V)) :
    internalSetEnumeratorGraph E X n z t ∈ cumulativeHierarchy (ω : V) :=
  (hE.graph_bounded hz ht).formula.mem_cumulativeHierarchy_omega_of_free_codes hX

end IsInternalSetDeterministicEnumerator
end LO.FirstOrder.SetTheory
