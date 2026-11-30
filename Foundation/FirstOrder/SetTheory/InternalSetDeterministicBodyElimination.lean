module

public import Foundation.FirstOrder.SetTheory.InternalSetGuardedEliminationCorrectness
public import Foundation.FirstOrder.SetTheory.InternalSetFixedSyntaxDefinability

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Replace the distinguished first bound input by a free marker X.
The ordinary free-name context is enlarged to insert X X, leaving the
arbitrary native bound tail unchanged. Foundation makes X fresh for X.
This is a total raw syntax function, not a selected semantic witness. -/
noncomputable def internalSetDeterministicBodySource (X n p : V) : V :=
  internalSetBoundedInstantiateBody (insert X X) n (internalSetFvar X) p

instance internalSetDeterministicBodySource.definable :
    ℒₛₑₜ-function₃[V] internalSetDeterministicBodySource := by
  letI : ℒₛₑₜ-function₄[V] internalSetBoundedInstantiateBody :=
    internalSetBoundedInstantiateBody_function_definable
  unfold internalSetDeterministicBodySource
  exact Language.DefinableFunction₄.comp (F := internalSetBoundedInstantiateBody)
    (Language.DefinableFunction₂.comp (F := insert) (.projection 0) (.projection 0))
    (.projection 1)
    (Language.DefinableFunction₁.comp (F := internalSetFvar) (.projection 0))
    (.projection 2)

private theorem deterministicBody_context_nat {X n p : V}
    (hp : IsInternalBoundedFormula X (succ n) p) : n ∈ (ω : V) :=
  IsOrdinal.ω.transitive (succ n) hp.formula.context_mem_omega n (mem_succ_self n)

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem deterministicBody_hole_term {X n : V} (hn : n ∈ (ω : V)) :
    IsInternalSetTerm (insert X X) n (internalSetFvar X) :=
  isInternalSetTerm_fvar_iff.mpr ⟨hn,mem_insert.mpr (.inl rfl)⟩

/-- Context naturalness comes from the bounded source formula, not from
the operation argument map. In particular no zero-arity exception is used. -/
theorem internalSetDeterministicBodySource_bounded {X n p : V}
    (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula (insert X X) n (internalSetDeterministicBodySource X n p) :=
  internalSetBoundedInstantiateBody_bounded
    (deterministicBody_hole_term (deterministicBody_context_nat hp))
    (hp.mono_free (fun _ hi ↦ mem_insert.mpr (.inr hi)))

variable (E : V → V → V → V → V) [ℒₛₑₜ-function₄[V] E]

/-- The specified bounded-output body transformer: first introduce the
fresh free marker X, then apply the unchanged native guarded elimination.
Only one requested output is returned, never its whole depth table.
The source fragment is bounded; no full-formula production is asserted. -/
noncomputable def internalSetDeterministicBodyElimination (X n t p : V) : V :=
  internalSetGuardedElimination E X X n t (internalSetDeterministicBodySource X n p)

instance internalSetDeterministicBodyElimination.definable :
    ℒₛₑₜ-function₄[V] (internalSetDeterministicBodyElimination E) := by
  unfold internalSetDeterministicBodyElimination
  exact Language.DefinableFunction₅.comp (F := internalSetGuardedElimination E)
    (.projection 0) (.projection 0) (.projection 1) (.projection 2)
    (Language.DefinableFunction₃.comp (F := internalSetDeterministicBodySource)
      (.projection 0) (.projection 1) (.projection 3))

variable {E}
variable {k : V} {F : V → V}

/-- Native bounded grammar is independent of definability of F and has
no HF premise on free names, source codes, input maps or semantic carriers. -/
theorem internalSetDeterministicBodyElimination_bounded
    (hE : IsInternalSetDeterministicEnumerator k F E) {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ k) (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula X n (internalSetDeterministicBodyElimination E X n t p) :=
  internalSetGuardedElimination_bounded hE (internalSetDeterministicBodySource_bounded hp) ht

/-- OutputHF follows from its bounded grammar and pointwise HF ordinary
names. This is not a sourceHF or a finite production-certificate theorem:
the erased fresh marker X itself may be non-HF. -/
theorem internalSetDeterministicBodyElimination_mem_cumulativeHierarchy_omega
    (hE : IsInternalSetDeterministicEnumerator k F E) {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ k) (hp : IsInternalBoundedFormula X (succ n) p)
    (hNames : X ⊆ cumulativeHierarchy (ω : V)) :
    internalSetDeterministicBodyElimination E X n t p ∈ cumulativeHierarchy (ω : V) :=
  (internalSetDeterministicBodyElimination_bounded hE ht hp).formula.mem_cumulativeHierarchy_omega_of_free_codes hNames

variable [ℒₛₑₜ-function₁[V] F]

/-- The named raw output has the existing full bounded-function semantic
contract. DefF is explicit for the inherited native semantic induction.
Only the selected value belongs to the semantic carrier; neither syntax
codes nor the temporary free-assignment graph are required to belong to it. -/
theorem internalSetDeterministicBodyElimination_eliminates
    (hE : IsInternalSetDeterministicEnumerator k F E) {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ k) (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalSetBoundedFunctionElimination F X n t p
      (internalSetDeterministicBodyElimination E X n t p) := by
  classical
  have hXY : X ⊆ insert X X := fun _ hi ↦ mem_insert.mpr (.inr hi)
  have hHoleTerm := deterministicBody_hole_term (X := X) (deterministicBody_context_nat hp)
  have hp' := hp.mono_free hXY
  have hBody := internalSetDeterministicBodySource_bounded hp
  have hElim := internalSetGuardedElimination_eliminates hE hBody ht
  refine ⟨internalSetDeterministicBodyElimination_bounded hE ht hp,?_⟩
  intro M ε v hM hC hε hv
  let a := F (internalSetSubstitutionValues M ε v t)
  have ha : a ∈ M := hE.value_mem M _ hM hC
    (internalSetSubstitutionValues_mem_function ht hε hv)
  let G : V → V := fun i ↦ if i = X then a else ε ‘ i
  have hG : ℒₛₑₜ-function₁[V] G := by
    have hd : ℒₛₑₜ-relation[V] (fun z i : V ↦
        (i = X ∧ z = a) ∨ (i ≠ X ∧ z = ε ‘ i)) := by
      apply Language.Definable.or
      · apply Language.Definable.and
        · definability
        · exact Language.Definable.substitution
            (f := ![(fun v : Fin 2 → V ↦ v 0),(fun _ ↦ a)]) Language.Definable.eq
            (by
              intro i
              exact Fin.cases (.projection 0)
                (fun j ↦ Fin.cases (.const a) (fun l ↦ Fin.elim0 l) j) i)
      · definability
    apply hd.of_iff
    intro w
    change w 0 = G (w 1) ↔ _
    by_cases h : w 1 = X <;> simp [G,h]
  let η := classFunctionRestriction G hG (insert X X)
  have hGmem (i : V) (hi : i ∈ insert X X) : G i ∈ M := by
    rcases (show i = X ∨ i ∈ X from by simpa using hi) with rfl | hi
    · simpa only [G,if_pos rfl] using ha
    · have hne : i ≠ X := fun he ↦ mem_irrefl X (he ▸ hi)
      simpa only [G,if_neg hne] using
        range_subset_of_mem_function hε _ (value_mem_range hε hi)
  have hη : η ∈ M ^ insert X X := by
    apply mem_function.intro
    · intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_classFunctionRestriction.mp hz
      exact kpair_mem_iff.mpr ⟨hi,hGmem i hi⟩
    · intro i hi
      exact ⟨G i,kpair_mem_classFunctionRestriction.mpr ⟨hi,rfl⟩,
        fun y hy ↦ (kpair_mem_classFunctionRestriction.mp hy).2⟩
  have hηValue (i : V) (hi : i ∈ insert X X) : η ‘ i = G i :=
    value_eq_of_kpair_mem hη (kpair_mem_classFunctionRestriction.mpr ⟨hi,rfl⟩)
  have hHole : η ‘ X = a := by
    rw [hηValue X (by simp)]
    simp only [G,if_pos rfl]
  have hAgree : ∀ i ∈ X, η ‘ i = ε ‘ i := by
    intro i hi
    rw [hηValue i (hXY i hi)]
    have hne : i ≠ X := fun he ↦ mem_irrefl X (he ▸ hi)
    exact show (if i = X then a else ε ‘ i) = ε ‘ i from if_neg hne
  change InternalSetEval M X ε v
      (internalSetGuardedElimination E X X n t (internalSetDeterministicBodySource X n p)) ↔ _
  rw [hElim.2 M ε η v hM hC hε hv hHole hAgree,internalSetDeterministicBodySource,
    internalSetEval_boundedInstantiateBody hHoleTerm hp'.formula hη hv,
    internalSetTermValue_fvar,hHole]
  exact (internalSetEval_mono_free hp.formula hXY (hv.prepend ha)
    (fun i hi ↦ (hAgree i hi).symm)).symm

theorem internalSetDeterministicBodyElimination_eval
    (hE : IsInternalSetDeterministicEnumerator k F E) {X n t p M ε v : V}
    (ht : t ∈ internalSetTerms X n ^ k) (hp : IsInternalBoundedFormula X (succ n) p)
    (hM : IsTransitive M) (hC : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) :
    InternalSetEval M X ε v (internalSetDeterministicBodyElimination E X n t p) ↔
      InternalSetEval M X ε
        (assignmentPrepend M n (F (internalSetSubstitutionValues M ε v t)) v) p :=
  (internalSetDeterministicBodyElimination_eliminates hE ht hp).2 M ε v hM hC hε hv

end LO.FirstOrder.SetTheory
