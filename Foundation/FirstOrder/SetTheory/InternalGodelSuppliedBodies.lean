module

public import Foundation.FirstOrder.SetTheory.InternalGodelOperationSubstitutionCertificates
public import Foundation.FirstOrder.SetTheory.InternalGodelComponentEnumerators

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The actual primitive bound-output compiler, using the fresh marker X.
No syntax is selected from semantic correctness or a production certificate. -/
noncomputable def internalGodelSuppliedBinaryBody (o X n t p : V) : V :=
  internalGodelBinaryOperationSubstitution o (internalSetGuardedEliminationSeed X X n t) 0
    (internalSetDeterministicBodySource X n p)

instance internalGodelSuppliedBinaryBody.definable :
    Language.DefinableFunction₅ ℒₛₑₜ (internalGodelSuppliedBinaryBody (V := V)) := by
  unfold internalGodelSuppliedBinaryBody
  exact Language.DefinableFunction₄.comp (F := internalGodelBinaryOperationSubstitution)
    (.projection 0)
    (Language.DefinableFunction₄.comp (F := internalSetGuardedEliminationSeed)
      (.projection 1) (.projection 1) (.projection 2) (.projection 3))
    (.const 0)
    (Language.DefinableFunction₃.comp (F := internalSetDeterministicBodySource)
      (.projection 1) (.projection 2) (.projection 4))

theorem internalGodelSuppliedBinaryBody_eq_fixed (i : Fin 5) (X n t p : V) :
    internalGodelSuppliedBinaryBody (i.val : V) X n t p =
      internalSetDeterministicBodyElimination (internalGodelSuppliedBinaryEnumeratorFixed i)
        X n t p := by
  unfold internalGodelSuppliedBinaryBody
  rw [internalGodelBinaryOperationSubstitution_eq_fixed]
  rfl

/-- Primitive semantics are global: no HF assumption on names, maps or
source syntax is needed. Definability of the concrete operation is internal. -/
theorem internalGodelSuppliedBinaryBody_deterministic {o : V} (ho : o ∈ (5 : V)) :
    IsInternalSetDeterministicBody (2 : V)
      (fun w ↦ internalGodelBinaryValue o (w ‘ 0) (w ‘ 1))
      (internalGodelSuppliedBinaryBody o) := by
  obtain ⟨i,rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
  letI : ℒₛₑₜ-function₁[V]
      (fun w : V ↦ internalGodelBinaryValue (i.val : V) (w ‘ 0) (w ‘ 1)) :=
    Language.DefinableFunction₃.comp (.const (i.val : V)) (by definability) (by definability)
  have h := IsInternalSetDeterministicBody.of_enumerator
    (internalGodelSuppliedBinaryEnumeratorFixed_deterministic (V := V) i)
  refine ⟨h.value_mem,?_⟩
  intro X n t p ht hp
  rw [internalGodelSuppliedBinaryBody_eq_fixed]
  exact h.eliminates ht hp

noncomputable def internalGodelSuppliedUnaryBody (o X n t p : V) : V :=
  internalGodelUnaryOperationSubstitution o (internalSetGuardedEliminationSeed X X n t) 0
    (internalSetDeterministicBodySource X n p)

instance internalGodelSuppliedUnaryBody.definable :
    Language.DefinableFunction₅ ℒₛₑₜ (internalGodelSuppliedUnaryBody (V := V)) := by
  unfold internalGodelSuppliedUnaryBody
  exact Language.DefinableFunction₄.comp (F := internalGodelUnaryOperationSubstitution)
    (.projection 0)
    (Language.DefinableFunction₄.comp (F := internalSetGuardedEliminationSeed)
      (.projection 1) (.projection 1) (.projection 2) (.projection 3))
    (.const 0)
    (Language.DefinableFunction₃.comp (F := internalSetDeterministicBodySource)
      (.projection 1) (.projection 2) (.projection 4))

theorem internalGodelSuppliedUnaryBody_eq_fixed (i : Fin 5) (X n t p : V) :
    internalGodelSuppliedUnaryBody (i.val : V) X n t p =
      internalSetDeterministicBodyElimination (internalGodelSuppliedUnaryEnumeratorFixed i)
        X n t p := by
  unfold internalGodelSuppliedUnaryBody
  rw [internalGodelUnaryOperationSubstitution_eq_fixed]
  rfl

theorem internalGodelSuppliedUnaryBody_deterministic {o : V} (ho : o ∈ (5 : V)) :
    IsInternalSetDeterministicBody (1 : V)
      (fun w ↦ internalGodelUnaryValue o (w ‘ 0)) (internalGodelSuppliedUnaryBody o) := by
  obtain ⟨i,rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
  letI : ℒₛₑₜ-function₁[V] (fun w : V ↦ internalGodelUnaryValue (i.val : V) (w ‘ 0)) :=
    Language.DefinableFunction₂.comp (.const (i.val : V)) (by definability)
  have h := IsInternalSetDeterministicBody.of_enumerator
    (internalGodelSuppliedUnaryEnumeratorFixed_deterministic (V := V) i)
  refine ⟨h.value_mem,?_⟩
  intro X n t p ht hp
  rw [internalGodelSuppliedUnaryBody_eq_fixed]
  exact h.eliminates ht hp

/-- Binary composition at one fixed ordinary-name context. Child
correctness is required only at this X, never promoted to a global body
contract. The actual intermediate prefix is [b,a], read as [a,b]. -/
theorem internalGodelSuppliedBodies_binaryComposition_eliminates_at
    {k X : V} {F G0 G1 : V → V} {BF B0 B1 : V → V → V → V → V}
    (hF : IsInternalSetDeterministicBody (2 : V) F BF)
    (h0Mem : ∀ M w : V, IsTransitive M →
      IsClosedUnderGodelOperations (fun x ↦ x ∈ M) → w ∈ M ^ k → G0 w ∈ M)
    (h1Mem : ∀ M w : V, IsTransitive M →
      IsClosedUnderGodelOperations (fun x ↦ x ∈ M) → w ∈ M ^ k → G1 w ∈ M)
    (h0 : ∀ {n t p : V}, t ∈ internalSetTerms X n ^ k →
      IsInternalBoundedFormula X (succ n) p →
      IsInternalSetBoundedFunctionElimination G0 X n t p (B0 X n t p))
    (h1 : ∀ {n t p : V}, t ∈ internalSetTerms X n ^ k →
      IsInternalBoundedFormula X (succ n) p →
      IsInternalSetBoundedFunctionElimination G1 X n t p (B1 X n t p))
    {n t p : V} (ht : t ∈ internalSetTerms X n ^ k)
    (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalSetBoundedFunctionElimination
      (fun w ↦ F (internalSetBinaryArgumentMap (G0 w) (G1 w))) X n t p
      (internalSetBinaryBodyComposition BF B0 B1 X n t p) := by
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive (succ n) hp.formula.context_mem_omega n (mem_succ_self n)
  have htl := internalSetNativeMapLift_mem_function ht 1
  have hBody := internalSetBoundedBodyLift_bounded hn hp 2
  have hOuter := hF.eliminates (internalSetBinaryBoundArgumentMap_mem_function hn) hBody
  have hMiddle := h1 htl hOuter.1
  have hFirst := h0 ht hMiddle.1
  refine ⟨hFirst.1,?_⟩
  intro M ε v hM hC hε hv
  let w := internalSetSubstitutionValues M ε v t
  let a := G0 w
  let b := G1 w
  have hw : w ∈ M ^ k := internalSetSubstitutionValues_mem_function ht hε hv
  have ha : a ∈ M := h0Mem M w hM hC hw
  have hb : b ∈ M := h1Mem M w hM hC hw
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

/-- Unary composition uses the one-element identity prefix, not the
reversed map used by binary composition. Ordinary names do not shift. -/
noncomputable def internalGodelSuppliedUnaryBodyComposition
    (BF B : V → V → V → V → V) (X n t p : V) : V :=
  B X n t (BF X (succ n) (internalSetComponentArgumentMap 1)
    (internalSetBoundedBodyLift 1 X n p))

instance internalGodelSuppliedUnaryBodyComposition.definable
    (BF B : V → V → V → V → V)
    [ℒₛₑₜ-function₄[V] BF] [ℒₛₑₜ-function₄[V] B] :
    ℒₛₑₜ-function₄[V] (internalGodelSuppliedUnaryBodyComposition BF B) := by
  letI : ℒₛₑₜ-function₃[V] (internalSetBoundedBodyLift 1) :=
    internalSetBoundedBodyLift_function_definable 1
  unfold internalGodelSuppliedUnaryBodyComposition
  exact Language.DefinableFunction₄.comp (F := B) (.projection 0) (.projection 1) (.projection 2)
    (Language.DefinableFunction₄.comp (F := BF) (.projection 0)
      (Language.DefinableFunction₁.comp (F := succ) (.projection 1)) (.const _)
      (Language.DefinableFunction₃.comp (F := internalSetBoundedBodyLift 1)
        (.projection 0) (.projection 1) (.projection 3)))

theorem internalGodelSuppliedBodies_unaryComposition_eliminates_at
    {k X : V} {F G : V → V} {BF B : V → V → V → V → V}
    (hF : IsInternalSetDeterministicBody (1 : V) F BF)
    (hMem : ∀ M w : V, IsTransitive M →
      IsClosedUnderGodelOperations (fun x ↦ x ∈ M) → w ∈ M ^ k → G w ∈ M)
    (hB : ∀ {n t p : V}, t ∈ internalSetTerms X n ^ k →
      IsInternalBoundedFormula X (succ n) p →
      IsInternalSetBoundedFunctionElimination G X n t p (B X n t p))
    {n t p : V} (ht : t ∈ internalSetTerms X n ^ k)
    (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalSetBoundedFunctionElimination
      (fun w ↦ F (quoteNativeTuple ![G w])) X n t p
      (internalGodelSuppliedUnaryBodyComposition BF B X n t p) := by
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive (succ n) hp.formula.context_mem_omega n (mem_succ_self n)
  have hOuter := internalSetComponentBody_bounded hF hn hp
  have hFirst := hB ht hOuter
  refine ⟨hFirst.1,?_⟩
  intro M ε v hM hC hε hv
  let w := internalSetSubstitutionValues M ε v t
  let a := G w
  have hw : w ∈ M ^ k := internalSetSubstitutionValues_mem_function ht hε hv
  have ha : a ∈ M := hMem M w hM hC hw
  have hPref : ∀ i : Fin 1, (![a] : Fin 1 → V) i ∈ M :=
    Fin.cases ha (fun i ↦ Fin.elim0 i)
  have he := hFirst.2 M ε v hM hC hε hv
  exact he.trans (eval_internalSetComponentBody hF hp hM hC hε hv ![a] hPref)

end LO.FirstOrder.SetTheory
