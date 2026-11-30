module

public import Foundation.FirstOrder.SetTheory.InternalGodelFullOutputSubsetCollection
public import Foundation.FirstOrder.SetTheory.LocalSetCollection
public import Foundation.FirstOrder.SetTheory.InternalGodelDefinability
public import Foundation.FirstOrder.SetTheory.InternalGodelGenerationClosure

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- The entire full-output equality relation, checked via its local membership formula. -/
def internalGodelFullOutputEqualityQueriesFormula : Semisentence ℒₛₑₜ 2 :=
  localSetCollectionFormula internalGodelFullOutputEqualityQueryFormula

/-- The entire full-output subset relation, checked via its local membership formula. -/
def internalGodelFullOutputSubsetQueriesFormula : Semisentence ℒₛₑₜ 2 :=
  localSetCollectionFormula internalGodelFullOutputSubsetQueryFormula

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

private theorem queryGraph_carrier_and_eight_subset {α M : V}
    (hα : IsOrdinal α)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ M) :
    constructibleHierarchy α ∈ M ∧
      constructibleHierarchy (constructibleStageAdvance α 8) ⊆ M := by
  exact ⟨hBound _ (constructibleHierarchy_advance_mono hα (show 1 ≤ 9 by decide) _
    (constructibleHierarchy_mem_succ hα)),
    subset_trans (constructibleHierarchy_advance_mono hα (show 8 ≤ 9 by decide)) hBound⟩

theorem evalInSet_internalGodelFullOutputEqualityQueriesFormula_of_advance_nine_subset
    {α M D : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ M)
    (hD : D ∈ M) :
    evalInSet M ![D,constructibleHierarchy α] Empty.elim
      internalGodelFullOutputEqualityQueriesFormula ↔
      D = internalGodelFullOutputEqualityQueries (constructibleHierarchy α) := by
  obtain ⟨hA,hEight⟩ := queryGraph_carrier_and_eight_subset hα hBound
  have hQuery := hBound _
    (internalGodelFullOutputEqualityQueries_mem_constructibleHierarchy_advance_nine hα hω)
  apply evalInSet_localSetCollectionFormula_eq _ hM hD hA (hM.transitive _ hQuery)
  intro x hx
  exact (evalInSet_internalGodelFullOutputEqualityQueryFormula_of_advance_eight_subset
    hα hω hM hEight hx).trans mem_internalGodelFullOutputEqualityQueries_iff.symm

theorem existsUnique_evalInSet_internalGodelFullOutputEqualityQueriesFormula_of_advance_nine_subset
    {α M : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ M) :
    ∃! D : V, D ∈ M ∧ evalInSet M ![D,constructibleHierarchy α] Empty.elim
      internalGodelFullOutputEqualityQueriesFormula := by
  let E := internalGodelFullOutputEqualityQueries (constructibleHierarchy α)
  have hE : E ∈ M := hBound _
    (internalGodelFullOutputEqualityQueries_mem_constructibleHierarchy_advance_nine hα hω)
  have hExact := fun {D : V} (hD : D ∈ M) ↦
    evalInSet_internalGodelFullOutputEqualityQueriesFormula_of_advance_nine_subset
      hα hω hM hBound hD
  refine ⟨E,⟨hE,(hExact hE).mpr rfl⟩,?_⟩
  rintro D ⟨hD,hCheck⟩
  exact (hExact hD).mp hCheck

theorem evalInSet_internalGodelFullOutputSubsetQueriesFormula_of_advance_nine_subset
    {α M D : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ M)
    (hD : D ∈ M) :
    evalInSet M ![D,constructibleHierarchy α] Empty.elim
      internalGodelFullOutputSubsetQueriesFormula ↔
      D = internalGodelFullOutputSubsetQueries (constructibleHierarchy α) := by
  obtain ⟨hA,hEight⟩ := queryGraph_carrier_and_eight_subset hα hBound
  have hQuery := hBound _
    (internalGodelFullOutputSubsetQueries_mem_constructibleHierarchy_advance_nine hα hω)
  apply evalInSet_localSetCollectionFormula_eq _ hM hD hA (hM.transitive _ hQuery)
  intro x hx
  exact (evalInSet_internalGodelFullOutputSubsetQueryFormula_of_advance_eight_subset
    hα hω hM hEight hx).trans mem_internalGodelFullOutputSubsetQueries_iff.symm

theorem existsUnique_evalInSet_internalGodelFullOutputSubsetQueriesFormula_of_advance_nine_subset
    {α M : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ M) :
    ∃! D : V, D ∈ M ∧ evalInSet M ![D,constructibleHierarchy α] Empty.elim
      internalGodelFullOutputSubsetQueriesFormula := by
  let E := internalGodelFullOutputSubsetQueries (constructibleHierarchy α)
  have hE : E ∈ M := hBound _
    (internalGodelFullOutputSubsetQueries_mem_constructibleHierarchy_advance_nine hα hω)
  have hExact := fun {D : V} (hD : D ∈ M) ↦
    evalInSet_internalGodelFullOutputSubsetQueriesFormula_of_advance_nine_subset
      hα hω hM hBound hD
  refine ⟨E,⟨hE,(hExact hE).mpr rfl⟩,?_⟩
  rintro D ⟨hD,hCheck⟩
  exact (hExact hD).mp hCheck

/-- The collected subset queries present exactly the elements of Def(A)
by their full outputs. The raw output is not required to be an element
of A; only the explicit subset check is used. -/
theorem mem_definablePowerSet_iff_exists_fullOutputSubsetQuery {A B : V}
    (hA : IsTransitive A) :
    B ∈ definablePowerSet A ↔
      ∃ n c v : V,
        internalGodelSubsetQuery n c v ∈ internalGodelFullOutputSubsetQueries A ∧
        B = internalGodelEval (internalGodelInputAssignment A n v) c := by
  rw [mem_definablePowerSet_iff_internallyGodelGenerated hA]
  constructor
  · rintro ⟨hSub,n,v,c,hv,hc,rfl⟩
    exact ⟨n,c,v,internalGodelSubsetQuery_mem_iff.mpr ⟨hc,hv,hSub⟩,rfl⟩
  · rintro ⟨n,c,v,hq,rfl⟩
    obtain ⟨hc,hv,hSub⟩ := internalGodelSubsetQuery_mem_iff.mp hq
    exact ⟨hSub,n,v,c,hv,hc,rfl⟩

/-- Independent native presentations can be transported to one common
parameter assignment. Membership of the resulting row in the collected
relation then tests the original outputs for equality. This is an
ambient transport result, not a local graph for the transport itself. -/
theorem exists_amalgamated_fullOutputEqualityQuery
    {A n m v w c d : V} (hv : IsInternalAssignment A n v)
    (hw : IsInternalAssignment A m w) (hc : IsInternalGodelExpression (succ n) c)
    (hd : IsInternalGodelExpression (succ m) d) :
    ∃ k u c' d' : V, IsInternalAssignment A k u ∧
      IsInternalGodelExpression (succ k) c' ∧ IsInternalGodelExpression (succ k) d' ∧
      internalGodelEval (internalGodelInputAssignment A k u) c' =
        internalGodelEval (internalGodelInputAssignment A n v) c ∧
      internalGodelEval (internalGodelInputAssignment A k u) d' =
        internalGodelEval (internalGodelInputAssignment A m w) d ∧
      (internalGodelEqualityQuery k c' d' u ∈ internalGodelFullOutputEqualityQueries A ↔
        internalGodelEval (internalGodelInputAssignment A n v) c =
          internalGodelEval (internalGodelInputAssignment A m w) d) := by
  obtain ⟨k,u,ρ,χ,hu,hρ,hχ,hρValues,hχValues⟩ := hv.amalgamate_godelInputs hw
  have hc' := hc.reindex (ω_succ_closed hu.1) hρ
  have hd' := hd.reindex (ω_succ_closed hu.1) hχ
  have hcEval := hc.eval_reindex (σ := ρ)
    (e := internalGodelInputAssignment A n v) (f := internalGodelInputAssignment A k u)
    (fun i hi ↦ (hρValues i hi).symm)
  have hdEval := hd.eval_reindex (σ := χ)
    (e := internalGodelInputAssignment A m w) (f := internalGodelInputAssignment A k u)
    (fun i hi ↦ (hχValues i hi).symm)
  refine ⟨k,u,internalGodelReindex ρ c,internalGodelReindex χ d,hu,hc',hd',hcEval,hdEval,?_⟩
  rw [internalGodelEqualityQuery_mem_iff,hcEval,hdEval]
  exact ⟨fun h ↦ h.2.2.2,fun h ↦ ⟨hc',hd',hu,h⟩⟩

/-- Both relations are available as actual set parameters at every
strictly later limit stage. Taking a larger ambient carrier does not
change the underlying full-output queries. -/
theorem internalGodelFullOutputQueries_mem_constructibleHierarchy_limit
    {α δ : V} (hδ : IsLimitOrdinal δ) (hαδ : α ∈ δ) (hωα : (ω : V) ⊆ α) :
    internalGodelFullOutputEqualityQueries (constructibleHierarchy α) ∈
      constructibleHierarchy δ ∧
    internalGodelFullOutputSubsetQueries (constructibleHierarchy α) ∈
      constructibleHierarchy δ := by
  have hα := hδ.1.of_mem hαδ
  have hω := subset_trans hωα (ordinal_subset_constructibleHierarchy hα)
  have hSub := constructibleHierarchy_subset_of_mem hδ.1
    (constructibleStageAdvance_mem_limit hδ hαδ 9)
  exact ⟨hSub _ (internalGodelFullOutputEqualityQueries_mem_constructibleHierarchy_advance_nine hα hω),
    hSub _ (internalGodelFullOutputSubsetQueries_mem_constructibleHierarchy_advance_nine hα hω)⟩

end LO.FirstOrder.SetTheory
