module

public import Foundation.FirstOrder.SetTheory.ConstructibleFiniteDefMembership
public import Foundation.FirstOrder.SetTheory.LocalSetCollection

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- A local test of the entire Def output, with arguments [D,A].
No reference to a global evaluation predicate or an ordered hull is needed. -/
def finiteDefGraphFormula : Semisentence ℒₛₑₜ 2 :=
  localSetCollectionFormula finiteDefMemberFormula

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

private theorem carrier_and_def_mem_of_advance_eight {α M : V}
    (hα : IsOrdinal α)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 8) ⊆ M) :
    constructibleHierarchy α ∈ M ∧ definablePowerSet (constructibleHierarchy α) ∈ M := by
  have hD : definablePowerSet (constructibleHierarchy α) ∈
      constructibleHierarchy (constructibleStageAdvance α 2) := by
    change definablePowerSet (constructibleHierarchy α) ∈
      constructibleHierarchy (succ (succ α))
    rw [← constructibleHierarchy_succ hα]
    exact constructibleHierarchy_mem_succ hα.succ
  exact ⟨hBound _ (constructibleHierarchy_advance_mono hα (show 1 ≤ 8 by decide) _
    (constructibleHierarchy_mem_succ hα)),
    hBound _ (constructibleHierarchy_advance_mono hα (show 2 ≤ 8 by decide) _ hD)⟩

/-- The finite-stage local test is exact for every candidate D in M,
including incorrect candidates. M need not model any set theory. -/
theorem evalInSet_finiteDefGraphFormula_of_advance_eight_subset {α M D : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 8) ⊆ M)
    (hD : D ∈ M) :
    evalInSet M ![D,constructibleHierarchy α] Empty.elim finiteDefGraphFormula ↔
      D = definablePowerSet (constructibleHierarchy α) := by
  obtain ⟨hA,hDef⟩ := carrier_and_def_mem_of_advance_eight hα hBound
  exact evalInSet_localSetCollectionFormula_eq finiteDefMemberFormula hM hD hA
    (hM.transitive _ hDef)
    (fun x hx ↦ evalInSet_finiteDefMemberFormula_of_advance_eight_subset hα hω hM hBound hx)

/-- Local totality, not merely agreement when an output is supplied.
The actual successor stage is already a member of the carrier. -/
theorem existsUnique_evalInSet_finiteDefGraphFormula_of_advance_eight_subset {α M : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 8) ⊆ M) :
    ∃! D : V, D ∈ M ∧
      evalInSet M ![D,constructibleHierarchy α] Empty.elim finiteDefGraphFormula := by
  obtain ⟨hA,hDef⟩ := carrier_and_def_mem_of_advance_eight hα hBound
  exact existsUnique_evalInSet_localSetCollectionFormula finiteDefMemberFormula hM hA hDef
    (fun x hx ↦ evalInSet_finiteDefMemberFormula_of_advance_eight_subset hα hω hM hBound hx)

/-- Exact successor-stage certification in every later limit carrier,
for inputs at or beyond omega; no closure hypothesis on M is used. -/
theorem evalInSet_finiteDefGraphFormula_constructibleHierarchy_limit {α δ D : V}
    (hδ : IsLimitOrdinal δ) (hαδ : α ∈ δ) (hωα : (ω : V) ⊆ α)
    (hD : D ∈ constructibleHierarchy δ) :
    evalInSet (constructibleHierarchy δ) ![D,constructibleHierarchy α] Empty.elim
      finiteDefGraphFormula ↔ D = constructibleHierarchy (succ α) := by
  have hα := hδ.1.of_mem hαδ
  rw [constructibleHierarchy_succ hα]
  exact evalInSet_finiteDefGraphFormula_of_advance_eight_subset hα
    (subset_trans hωα (ordinal_subset_constructibleHierarchy hα))
    (constructibleHierarchy_isTransitive hδ.1)
    (constructibleHierarchy_subset_of_mem hδ.1 (constructibleStageAdvance_mem_limit hδ hαδ 8)) hD

end LO.FirstOrder.SetTheory
