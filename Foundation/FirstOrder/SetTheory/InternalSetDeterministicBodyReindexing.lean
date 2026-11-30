module

public import Foundation.FirstOrder.SetTheory.InternalSetArgumentSelectionMaps
public import Foundation.FirstOrder.SetTheory.InternalSetDeterministicBodyComposition

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Reindex the operation's argument map, not the body's native bound
context. The supplied B is unchanged and no formula witness is selected. -/
noncomputable def internalSetBodyReindex {r : ℕ} (σ : Fin r → ℕ)
    (B : V → V → V → V → V) (X n t p : V) : V :=
  B X n (internalSetArgumentSelectionMap σ t) p

instance internalSetBodyReindex.definable {r : ℕ} (σ : Fin r → ℕ)
    (B : V → V → V → V → V) [ℒₛₑₜ-function₄[V] B] :
    ℒₛₑₜ-function₄[V] (internalSetBodyReindex σ B) := by
  unfold internalSetBodyReindex
  exact Language.DefinableFunction₄.comp (F := B) (.projection 0) (.projection 1)
    (Language.DefinableFunction₁.comp (F := internalSetArgumentSelectionMap σ) (.projection 2))
    (.projection 3)

/-- Semantic transport over a fixed finite selection from arbitrary
native arity. Correctness itself needs neither DefF nor DefB. -/
theorem internalSetBodyReindex_deterministic {r : ℕ} (σ : Fin r → ℕ)
    {k : V} {F : V → V} {B : V → V → V → V → V}
    (hB : IsInternalSetDeterministicBody (r : V) F B)
    (hσ : ∀ i, (σ i : V) ∈ k) :
    IsInternalSetDeterministicBody k (fun w ↦ F (internalSetArgumentSelectionMap σ w))
      (internalSetBodyReindex σ B) := by
  refine ⟨?_,?_⟩
  · intro M w hM hC hw
    exact hB.value_mem M _ hM hC (internalSetArgumentSelectionMap_mem_function σ hw hσ)
  · intro X n t p ht hp
    have h := hB.eliminates (internalSetArgumentSelectionMap_mem_function σ ht hσ) hp
    refine ⟨h.1,?_⟩
    intro M ε v hM hC hε hv
    have hEval := h.2 M ε v hM hC hε hv
    rw [internalSetSubstitutionValues_argumentSelectionMap σ ht hσ hε hv] at hEval
    exact hEval

theorem internalSetBodyReindex_bounded {r : ℕ} (σ : Fin r → ℕ)
    {k : V} {F : V → V} {B : V → V → V → V → V}
    (hB : IsInternalSetDeterministicBody (r : V) F B) (hσ : ∀ i, (σ i : V) ∈ k)
    {X n t p : V} (ht : t ∈ internalSetTerms X n ^ k)
    (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula X n (internalSetBodyReindex σ B X n t p) :=
  (internalSetBodyReindex_deterministic σ hB hσ).bounded ht hp

theorem internalSetBodyReindex_eliminates {r : ℕ} (σ : Fin r → ℕ)
    {k : V} {F : V → V} {B : V → V → V → V → V}
    (hB : IsInternalSetDeterministicBody (r : V) F B) (hσ : ∀ i, (σ i : V) ∈ k)
    {X n t p : V} (ht : t ∈ internalSetTerms X n ^ k)
    (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalSetBoundedFunctionElimination
      (fun w ↦ F (internalSetArgumentSelectionMap σ w)) X n t p
      (internalSetBodyReindex σ B X n t p) :=
  (internalSetBodyReindex_deterministic σ hB hσ).eliminates ht hp

/-- A fixed external index with arbitrary native input arity. The raw
lookup is total; its semantic contract separately requires index in arity. -/
noncomputable def internalSetProjectionBody (i : ℕ) (X n t p : V) : V :=
  internalSetBoundedInstantiateBody X n (t ‘ (i : V)) p

instance internalSetProjectionBody.definable (i : ℕ) :
    ℒₛₑₜ-function₄[V] (internalSetProjectionBody i) := by
  letI : ℒₛₑₜ-function₄[V] internalSetBoundedInstantiateBody :=
    internalSetBoundedInstantiateBody_function_definable
  unfold internalSetProjectionBody
  exact Language.DefinableFunction₄.comp (F := internalSetBoundedInstantiateBody)
    (.projection 0) (.projection 1)
    (Language.DefinableFunction₂.comp (F := value) (.projection 2) (.const (i : V)))
    (.projection 3)

theorem internalSetProjectionBody_deterministic (i : ℕ) {k : V} (hi : (i : V) ∈ k) :
    IsInternalSetDeterministicBody k (fun w ↦ w ‘ (i : V)) (internalSetProjectionBody i) := by
  refine ⟨?_,?_⟩
  · intro M w _hM _hC hw
    exact range_subset_of_mem_function hw _ (value_mem_range hw hi)
  · intro X n t p ht hp
    have hTerm : IsInternalSetTerm X n (t ‘ (i : V)) :=
      mem_internalSetTerms.mp (range_subset_of_mem_function ht _ (value_mem_range ht hi))
    refine ⟨internalSetBoundedInstantiateBody_bounded hTerm hp,?_⟩
    intro M ε v _hM _hC hε hv
    simpa only [internalSetProjectionBody,internalSetSubstitutionValues_value ht hε hv hi] using
      internalSetEval_boundedInstantiateBody hTerm hp.formula hε hv

/-- Normalize the operation only, retaining the exact reindexed pair
body program. This also handles repetitions and noninjective selectors. -/
theorem internalGodelKPairBodyReindex_deterministic (σ : Fin 2 → ℕ)
    {k : V} (hσ : ∀ i, (σ i : V) ∈ k) :
    IsInternalSetDeterministicBody k
      (fun w ↦ ⟨w ‘ (σ 0 : V),w ‘ (σ 1 : V)⟩ₖ)
      (internalSetBodyReindex σ internalGodelKPairBody) := by
  apply (internalSetBodyReindex_deterministic σ internalGodelKPairBody_deterministic hσ).congr
  intro w
  have h0 : (internalSetArgumentSelectionMap σ w) ‘ (0 : V) = w ‘ (σ 0 : V) :=
    internalSetArgumentSelectionMap_value σ w (0 : Fin 2)
  have h1 : (internalSetArgumentSelectionMap σ w) ‘ (1 : V) = w ‘ (σ 1 : V) :=
    internalSetArgumentSelectionMap_value σ w (1 : Fin 2)
  exact congrArg₂ (kpair (V := V)) h0 h1

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem body_reindex_finite_indices {r j : ℕ} (σ : Fin r → ℕ)
    (hσ : ∀ i, σ i < j) : ∀ i, (σ i : V) ∈ (j : V) :=
  fun i ↦ (SetSyntaxQuotation.natCode_mem_iff (σ i) j).mpr (hσ i)

/-- The left-nested triple output body, built from two actual KPair
body calls and the generic projection body. No output graph is selected. -/
noncomputable def internalGodelTripleBody (X n t p : V) : V :=
  internalSetBinaryBodyComposition internalGodelKPairBody
    (internalSetBodyReindex (![0,1] : Fin 2 → ℕ) internalGodelKPairBody)
    (internalSetProjectionBody 2) X n t p

instance internalGodelTripleBody.definable : ℒₛₑₜ-function₄[V] internalGodelTripleBody := by
  unfold internalGodelTripleBody
  infer_instance

theorem internalGodelTripleBody_deterministic :
    IsInternalSetDeterministicBody (3 : V)
      (fun w ↦ ⟨⟨w ‘ (0 : V),w ‘ (1 : V)⟩ₖ,w ‘ (2 : V)⟩ₖ) internalGodelTripleBody := by
  have h01 : ∀ i : Fin 2, ((![0,1] : Fin 2 → ℕ) i : V) ∈ (3 : V) := by
    exact body_reindex_finite_indices _ (by decide)
  have h2 : ((2 : ℕ) : V) ∈ (3 : V) :=
    (SetSyntaxQuotation.natCode_mem_iff 2 3).mpr (by decide)
  apply (internalSetBinaryBodyComposition_deterministic internalGodelKPairBody_deterministic
    (internalGodelKPairBodyReindex_deterministic (![0,1] : Fin 2 → ℕ) h01)
    (internalSetProjectionBody_deterministic 2 h2)).congr
  intro w
  exact congrArg₂ (kpair (V := V))
    (internalSetBinaryArgumentMap_zero _ _) (internalSetBinaryArgumentMap_one _ _)

theorem internalGodelTripleBody_bounded {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ (3 : V)) (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula X n (internalGodelTripleBody X n t p) :=
  internalGodelTripleBody_deterministic.bounded ht hp

theorem internalGodelTripleBody_eliminates {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ (3 : V)) (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalSetBoundedFunctionElimination
      (fun w ↦ ⟨⟨w ‘ (0 : V),w ‘ (1 : V)⟩ₖ,w ‘ (2 : V)⟩ₖ) X n t p
      (internalGodelTripleBody X n t p) := internalGodelTripleBody_deterministic.eliminates ht hp

theorem internalGodelTripleBody_mem_cumulativeHierarchy_omega {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ (3 : V)) (hp : IsInternalBoundedFormula X (succ n) p)
    (hNames : X ⊆ cumulativeHierarchy (ω : V)) :
    internalGodelTripleBody X n t p ∈ cumulativeHierarchy (ω : V) :=
  (internalGodelTripleBody_bounded ht hp).formula.mem_cumulativeHierarchy_omega_of_free_codes hNames

/-- Generic triple argument transport, with left nesting preserved. -/
theorem internalGodelTripleBodyReindex_deterministic (σ : Fin 3 → ℕ)
    {k : V} (hσ : ∀ i, (σ i : V) ∈ k) :
    IsInternalSetDeterministicBody k
      (fun w ↦ ⟨⟨w ‘ (σ 0 : V),w ‘ (σ 1 : V)⟩ₖ,w ‘ (σ 2 : V)⟩ₖ)
      (internalSetBodyReindex σ internalGodelTripleBody) := by
  apply (internalSetBodyReindex_deterministic σ internalGodelTripleBody_deterministic hσ).congr
  intro w
  have h0 : (internalSetArgumentSelectionMap σ w) ‘ (0 : V) = w ‘ (σ 0 : V) :=
    internalSetArgumentSelectionMap_value σ w (0 : Fin 3)
  have h1 : (internalSetArgumentSelectionMap σ w) ‘ (1 : V) = w ‘ (σ 1 : V) :=
    internalSetArgumentSelectionMap_value σ w (1 : Fin 3)
  have h2 : (internalSetArgumentSelectionMap σ w) ‘ (2 : V) = w ‘ (σ 2 : V) :=
    internalSetArgumentSelectionMap_value σ w (2 : Fin 3)
  exact congrArg₂ (kpair (V := V)) (congrArg₂ (kpair (V := V)) h0 h1) h2

/-- For a genuine pair-component input map [x,y]. ProductRows already
swaps its temporary [y,x] prefix, so this is not an extra product swap. -/
noncomputable def internalGodelSwappedPairBody (X n t p : V) : V :=
  internalSetBodyReindex (![1,0] : Fin 2 → ℕ) internalGodelKPairBody X n t p

instance internalGodelSwappedPairBody.definable : ℒₛₑₜ-function₄[V] internalGodelSwappedPairBody := by
  unfold internalGodelSwappedPairBody
  infer_instance

theorem internalGodelSwappedPairBody_deterministic :
    IsInternalSetDeterministicBody (2 : V)
      (fun w ↦ ⟨w ‘ (1 : V),w ‘ (0 : V)⟩ₖ) internalGodelSwappedPairBody :=
  internalGodelKPairBodyReindex_deterministic (![1,0] : Fin 2 → ℕ)
    (body_reindex_finite_indices _ (by decide))

/-- Input-map route [x,y,u,z] to [x,y,z], ignoring coordinate 2 only.
The bound tail n is unchanged. TripleRows already erases its temporary
bound slot by PrefixSubst[0,1,3]; that separate route is not doubled here. -/
noncomputable def internalGodelTripleErasedIntermediateBody (X n t p : V) : V :=
  internalSetBodyReindex (![0,1,3] : Fin 3 → ℕ) internalGodelTripleBody X n t p

instance internalGodelTripleErasedIntermediateBody.definable :
    ℒₛₑₜ-function₄[V] internalGodelTripleErasedIntermediateBody := by
  unfold internalGodelTripleErasedIntermediateBody
  infer_instance

theorem internalGodelTripleErasedIntermediateBody_deterministic :
    IsInternalSetDeterministicBody (4 : V)
      (fun w ↦ ⟨⟨w ‘ (0 : V),w ‘ (1 : V)⟩ₖ,w ‘ (3 : V)⟩ₖ)
      internalGodelTripleErasedIntermediateBody :=
  internalGodelTripleBodyReindex_deterministic (![0,1,3] : Fin 3 → ℕ)
    (body_reindex_finite_indices _ (by decide))

/-- Current TripleRows gives [x,y,z]; cycle output is <<z,x>,y>. -/
noncomputable def internalGodelTripleCycleBody (X n t p : V) : V :=
  internalSetBodyReindex (![2,0,1] : Fin 3 → ℕ) internalGodelTripleBody X n t p

instance internalGodelTripleCycleBody.definable : ℒₛₑₜ-function₄[V] internalGodelTripleCycleBody := by
  unfold internalGodelTripleCycleBody
  infer_instance

theorem internalGodelTripleCycleBody_deterministic :
    IsInternalSetDeterministicBody (3 : V)
      (fun w ↦ ⟨⟨w ‘ (2 : V),w ‘ (0 : V)⟩ₖ,w ‘ (1 : V)⟩ₖ) internalGodelTripleCycleBody :=
  internalGodelTripleBodyReindex_deterministic (![2,0,1] : Fin 3 → ℕ)
    (body_reindex_finite_indices _ (by decide))

/-- Current TripleRows gives [x,y,z]; swap output is <<x,z>,y>. -/
noncomputable def internalGodelTripleSwapBody (X n t p : V) : V :=
  internalSetBodyReindex (![0,2,1] : Fin 3 → ℕ) internalGodelTripleBody X n t p

instance internalGodelTripleSwapBody.definable : ℒₛₑₜ-function₄[V] internalGodelTripleSwapBody := by
  unfold internalGodelTripleSwapBody
  infer_instance

theorem internalGodelTripleSwapBody_deterministic :
    IsInternalSetDeterministicBody (3 : V)
      (fun w ↦ ⟨⟨w ‘ (0 : V),w ‘ (2 : V)⟩ₖ,w ‘ (1 : V)⟩ₖ) internalGodelTripleSwapBody :=
  internalGodelTripleBodyReindex_deterministic (![0,2,1] : Fin 3 → ℕ)
    (body_reindex_finite_indices _ (by decide))

end LO.FirstOrder.SetTheory
