module

public import Foundation.FirstOrder.SetTheory.InternalSetBinaryArgumentMaps
public import Foundation.FirstOrder.SetTheory.InternalSetDeterministicBodyCertificates

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Semantic correctness of a supplied, named body transformer. The
output is the actual B, never an existentially selected formula. Raw
definability and bounded production certificates remain separate data. -/
structure IsInternalSetDeterministicBody (k : V) (F : V → V)
    (B : V → V → V → V → V) : Prop where
  value_mem : ∀ M w : V, IsTransitive M →
    IsClosedUnderGodelOperations (fun x ↦ x ∈ M) → w ∈ M ^ k → F w ∈ M
  eliminates : ∀ {X n t p : V}, t ∈ internalSetTerms X n ^ k →
    IsInternalBoundedFormula X (succ n) p →
    IsInternalSetBoundedFunctionElimination F X n t p (B X n t p)

namespace IsInternalSetDeterministicBody
variable {k : V} {F G : V → V} {B : V → V → V → V → V}

theorem bounded (hB : IsInternalSetDeterministicBody k F B) {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ k) (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula X n (B X n t p) := (hB.eliminates ht hp).1

theorem eval (hB : IsInternalSetDeterministicBody k F B) {X n t p M ε v : V}
    (ht : t ∈ internalSetTerms X n ^ k) (hp : IsInternalBoundedFormula X (succ n) p)
    (hM : IsTransitive M) (hC : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) :
    InternalSetEval M X ε v (B X n t p) ↔
      InternalSetEval M X ε
        (assignmentPrepend M n (F (internalSetSubstitutionValues M ε v t)) v) p :=
  (hB.eliminates ht hp).2 M ε v hM hC hε hv

/-- Extensional equality changes only the semantic operation, not B. -/
theorem congr (hB : IsInternalSetDeterministicBody k F B) (hFG : ∀ w, F w = G w) :
    IsInternalSetDeterministicBody k G B := by
  have h : F = G := funext hFG
  exact h ▸ hB

/-- Only this adapter uses the definability assumptions of the inherited
native guarded-elimination induction. They are not contract fields. -/
theorem of_enumerator {E : V → V → V → V → V}
    [ℒₛₑₜ-function₄[V] E] [ℒₛₑₜ-function₁[V] F]
    (hE : IsInternalSetDeterministicEnumerator k F E) :
    IsInternalSetDeterministicBody k F (internalSetDeterministicBodyElimination E) :=
  ⟨hE.value_mem,fun ht hp ↦ internalSetDeterministicBodyElimination_eliminates hE ht hp⟩

end IsInternalSetDeterministicBody

/-- Fixed binary body composition. Runtime prefix order is [b,a,tail]:
B0 introduces a, B1 introduces b, and BF reads [Bvar1,Bvar0] as [a,b].
BodyLift2 removes both intermediate slots after BF's output. -/
noncomputable def internalSetBinaryBodyComposition
    (BF B0 B1 : V → V → V → V → V) (X n t p : V) : V :=
  B0 X n t
    (B1 X (succ n) (internalSetNativeMapLift X n 1 t)
      (BF X (internalSetNativeContext 2 n) internalSetBinaryBoundArgumentMap
        (internalSetBoundedBodyLift 2 X n p)))

instance internalSetBinaryBodyComposition.definable
    (BF B0 B1 : V → V → V → V → V)
    [ℒₛₑₜ-function₄[V] BF] [ℒₛₑₜ-function₄[V] B0] [ℒₛₑₜ-function₄[V] B1] :
    ℒₛₑₜ-function₄[V] (internalSetBinaryBodyComposition BF B0 B1) := by
  letI : ℒₛₑₜ-function₁[V] (internalSetNativeContext 2) :=
    internalSetNativeContext_function_definable 2
  letI : ℒₛₑₜ-function₃[V] (fun X n t ↦ internalSetNativeMapLift X n 1 t) :=
    internalSetNativeMapLift_function_definable 1
  letI : ℒₛₑₜ-function₃[V] (internalSetBoundedBodyLift 2) :=
    internalSetBoundedBodyLift_function_definable 2
  unfold internalSetBinaryBodyComposition
  exact Language.DefinableFunction₄.comp (F := B0) (.projection 0) (.projection 1) (.projection 2)
    (Language.DefinableFunction₄.comp (F := B1) (.projection 0)
      (Language.DefinableFunction₁.comp (F := succ) (.projection 1))
      (Language.DefinableFunction₃.comp (F := fun X n t ↦ internalSetNativeMapLift X n 1 t)
        (.projection 0) (.projection 1) (.projection 2))
      (Language.DefinableFunction₄.comp (F := BF) (.projection 0)
        (Language.DefinableFunction₁.comp (F := internalSetNativeContext 2) (.projection 1))
        (.const _)
        (Language.DefinableFunction₃.comp (F := internalSetBoundedBodyLift 2)
          (.projection 0) (.projection 1) (.projection 3))))

variable {k : V} {F G0 G1 : V → V} {BF B0 B1 : V → V → V → V → V}

/-- No semantic operation is required to be definable: the supplied
named body contracts already contain all semantic correctness needed. -/
theorem internalSetBinaryBodyComposition_eliminates
    (hF : IsInternalSetDeterministicBody (2 : V) F BF)
    (h0 : IsInternalSetDeterministicBody k G0 B0)
    (h1 : IsInternalSetDeterministicBody k G1 B1) {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ k) (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalSetBoundedFunctionElimination
      (fun w ↦ F (internalSetBinaryArgumentMap (G0 w) (G1 w))) X n t p
      (internalSetBinaryBodyComposition BF B0 B1 X n t p) := by
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive (succ n) hp.formula.context_mem_omega n (mem_succ_self n)
  have htl := internalSetNativeMapLift_mem_function ht 1
  have hBody := internalSetBoundedBodyLift_bounded hn hp 2
  have hOuter := hF.eliminates (internalSetBinaryBoundArgumentMap_mem_function hn) hBody
  have hMiddle := h1.eliminates htl hOuter.1
  have hFirst := h0.eliminates ht hMiddle.1
  refine ⟨hFirst.1,?_⟩
  intro M ε v hM hC hε hv
  let w := internalSetSubstitutionValues M ε v t
  let a := G0 w
  let b := G1 w
  have hw : w ∈ M ^ k := internalSetSubstitutionValues_mem_function ht hε hv
  have ha : a ∈ M := h0.value_mem M w hM hC hw
  have hb : b ∈ M := h1.value_mem M w hM hC hw
  have hpref : ∀ i : Fin 2, (![b,a] : Fin 2 → V) i ∈ M :=
    Fin.cases hb (Fin.cases ha (fun i ↦ Fin.elim0 i))
  have hvp := internalAssignmentPrefix_valid hv hpref
  have heFirst := hFirst.2 M ε v hM hC hε hv
  have heMiddle := hMiddle.2 M ε (assignmentPrepend M n a v) hM hC hε (hv.prepend ha)
  have hLiftValues : internalSetSubstitutionValues M ε (assignmentPrepend M n a v)
      (internalSetNativeMapLift X n 1 t) = w :=
    internalSetSubstitutionValues_shiftMap ht hε hv ha
  rw [hLiftValues] at heMiddle
  have heOuter := hOuter.2 M ε (internalAssignmentPrefix M n ![b,a] v) hM hC hε hvp
  rw [internalSetSubstitutionValues_binaryBoundArgumentMap hε hv ha hb] at heOuter
  have hz : F (internalSetBinaryArgumentMap a b) ∈ M :=
    hF.value_mem M _ hM hC
      ((internalSetBinaryArgumentMap_mem_function_iff M a b).mpr ⟨ha,hb⟩)
  exact heFirst.trans (heMiddle.trans (heOuter.trans
    (internalSetEval_boundedBodyLift hp.formula hε hv hz hpref)))

theorem internalSetBinaryBodyComposition_bounded
    (hF : IsInternalSetDeterministicBody (2 : V) F BF)
    (h0 : IsInternalSetDeterministicBody k G0 B0)
    (h1 : IsInternalSetDeterministicBody k G1 B1) {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ k) (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula X n (internalSetBinaryBodyComposition BF B0 B1 X n t p) :=
  (internalSetBinaryBodyComposition_eliminates hF h0 h1 ht hp).1

theorem internalSetBinaryBodyComposition_deterministic
    (hF : IsInternalSetDeterministicBody (2 : V) F BF)
    (h0 : IsInternalSetDeterministicBody k G0 B0)
    (h1 : IsInternalSetDeterministicBody k G1 B1) :
    IsInternalSetDeterministicBody k
      (fun w ↦ F (internalSetBinaryArgumentMap (G0 w) (G1 w)))
      (internalSetBinaryBodyComposition BF B0 B1) := by
  refine ⟨?_,fun ht hp ↦ internalSetBinaryBodyComposition_eliminates hF h0 h1 ht hp⟩
  intro M w hM hC hw
  exact hF.value_mem M _ hM hC ((internalSetBinaryArgumentMap_mem_function_iff M _ _).mpr
    ⟨h0.value_mem M w hM hC hw,h1.value_mem M w hM hC hw⟩)

/-- Pointwise ordinary-name HF suffices for output grammar HF. This is
not a sourceHF or finite production-certificate existence assertion. -/
theorem internalSetBinaryBodyComposition_mem_cumulativeHierarchy_omega
    (hF : IsInternalSetDeterministicBody (2 : V) F BF)
    (h0 : IsInternalSetDeterministicBody k G0 B0)
    (h1 : IsInternalSetDeterministicBody k G1 B1) {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ k) (hp : IsInternalBoundedFormula X (succ n) p)
    (hNames : X ⊆ cumulativeHierarchy (ω : V)) :
    internalSetBinaryBodyComposition BF B0 B1 X n t p ∈ cumulativeHierarchy (ω : V) :=
  (internalSetBinaryBodyComposition_bounded hF h0 h1 ht hp).formula.mem_cumulativeHierarchy_omega_of_free_codes hNames

theorem internalGodelDoubletonBody_deterministic :
    IsInternalSetDeterministicBody (2 : V)
      (fun w ↦ doubleton (w ‘ (0 : V)) (w ‘ (1 : V))) internalGodelDoubletonBody :=
  ⟨internalGodelDoubletonEnumeration_deterministic.value_mem,
    fun ht hp ↦ internalGodelDoubletonBody_eliminates ht hp⟩

/-- One actual Doubleton body call, with the first argument repeated.
Its native input still has arity two; no dummy coordinate is normalized. -/
noncomputable def internalGodelRepeatFirstDoubletonBody (X n t p : V) : V :=
  internalGodelDoubletonBody X n (internalSetBinaryRepeatArgumentMap t) p

instance internalGodelRepeatFirstDoubletonBody.definable :
    ℒₛₑₜ-function₄[V] internalGodelRepeatFirstDoubletonBody := by
  unfold internalGodelRepeatFirstDoubletonBody
  exact Language.DefinableFunction₄.comp (F := internalGodelDoubletonBody)
    (.projection 0) (.projection 1)
    (Language.DefinableFunction₁.comp (F := internalSetBinaryRepeatArgumentMap) (.projection 2))
    (.projection 3)

theorem internalGodelRepeatFirstDoubletonBody_deterministic :
    IsInternalSetDeterministicBody (2 : V)
      (fun w ↦ doubleton (w ‘ (0 : V)) (w ‘ (0 : V)))
      internalGodelRepeatFirstDoubletonBody := by
  refine ⟨?_,?_⟩
  · intro M w hM hC hw
    simpa only [internalSetBinaryRepeatArgumentMap,internalSetBinaryArgumentMap_zero,
      internalSetBinaryArgumentMap_one] using
      internalGodelDoubletonBody_deterministic.value_mem M _ hM hC
        (internalSetBinaryRepeatArgumentMap_mem_function hw)
  · intro X n t p ht hp
    have hBody := internalGodelDoubletonBody_deterministic.eliminates
      (internalSetBinaryRepeatArgumentMap_mem_function ht) hp
    refine ⟨hBody.1,?_⟩
    intro M ε v hM hC hε hv
    have h := hBody.2 M ε v hM hC hε hv
    rw [internalSetSubstitutionValues_binaryRepeatArgumentMap ht hε hv] at h
    simpa only [internalSetBinaryRepeatArgumentMap,internalSetBinaryArgumentMap_zero,
      internalSetBinaryArgumentMap_one] using h

/-- The named Kuratowski output body: exactly three actual Doubleton
body calls, with the fixed [b,a] intermediate layout above. -/
noncomputable def internalGodelKPairBody (X n t p : V) : V :=
  internalSetBinaryBodyComposition internalGodelDoubletonBody
    internalGodelRepeatFirstDoubletonBody internalGodelDoubletonBody X n t p

instance internalGodelKPairBody.definable : ℒₛₑₜ-function₄[V] internalGodelKPairBody := by
  unfold internalGodelKPairBody
  infer_instance

theorem internalGodelKPairBody_deterministic :
    IsInternalSetDeterministicBody (2 : V)
      (fun w ↦ ⟨w ‘ (0 : V),w ‘ (1 : V)⟩ₖ) internalGodelKPairBody := by
  apply (internalSetBinaryBodyComposition_deterministic internalGodelDoubletonBody_deterministic
    internalGodelRepeatFirstDoubletonBody_deterministic internalGodelDoubletonBody_deterministic).congr
  intro w
  change doubleton ((internalSetBinaryArgumentMap _ _) ‘ (0 : V))
    ((internalSetBinaryArgumentMap _ _) ‘ (1 : V)) = ⟨w ‘ (0 : V),w ‘ (1 : V)⟩ₖ
  rw [internalSetBinaryArgumentMap_zero,internalSetBinaryArgumentMap_one]
  unfold kpair
  rw [pair_eq_doubleton,pair_eq_doubleton]
  rfl

theorem internalGodelKPairBody_bounded {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ (2 : V)) (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula X n (internalGodelKPairBody X n t p) :=
  internalGodelKPairBody_deterministic.bounded ht hp

theorem internalGodelKPairBody_eliminates {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ (2 : V)) (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalSetBoundedFunctionElimination (fun w ↦ ⟨w ‘ (0 : V),w ‘ (1 : V)⟩ₖ)
      X n t p (internalGodelKPairBody X n t p) :=
  internalGodelKPairBody_deterministic.eliminates ht hp

theorem internalGodelKPairBody_mem_cumulativeHierarchy_omega {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ (2 : V)) (hp : IsInternalBoundedFormula X (succ n) p)
    (hNames : X ⊆ cumulativeHierarchy (ω : V)) :
    internalGodelKPairBody X n t p ∈ cumulativeHierarchy (ω : V) :=
  (internalGodelKPairBody_bounded ht hp).formula.mem_cumulativeHierarchy_omega_of_free_codes hNames

end LO.FirstOrder.SetTheory
