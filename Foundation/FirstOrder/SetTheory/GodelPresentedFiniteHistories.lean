module

public import Foundation.FirstOrder.SetTheory.GodelPresentedRoundTables
public import Foundation.FirstOrder.SetTheory.ConstructibleFiniteStages
public import Foundation.FirstOrder.SetTheory.ConstructibleLimitOperations

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A finite restriction of a definable class function is in any Gödel-closed
carrier containing its indices and values. The values need not be finite. -/
theorem IsClosedUnderGodelOperations.finite_classFunctionRestriction_mem
    {M D : V} (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (G : V → V) (hG : ℒₛₑₜ-function₁[V] G)
    (hFin : IsFinite D) (hD : D ⊆ M) (hV : ∀ j ∈ D, G j ∈ M) :
    classFunctionRestriction G hG D ∈ M := by
  apply hM.finite_subset_mem hEmpty
  · apply IsFunction.finite_of_finite_domain
    simpa only [domain_classFunctionRestriction] using hFin
  · intro row hrow
    obtain ⟨j,hj,rfl⟩ := mem_classFunctionRestriction.mp hrow
    exact hM.kpair (hD j hj) (hV j hj)

/-- Graph of all the original saturated comparison tables from zero through
the native index k, including the endpoint table. -/
noncomputable def godelPresentedFiniteHistory (A R k : V) : V :=
  classFunctionRestriction (godelPresentedRoundTable A R) (by definability) (succ k)

theorem mem_godelPresentedFiniteHistory_iff {A R k z : V} :
    z ∈ godelPresentedFiniteHistory A R k ↔
      ∃ j ∈ succ k, z = ⟨j,godelPresentedRoundTable A R j⟩ₖ :=
  mem_classFunctionRestriction

@[simp] theorem kpair_mem_godelPresentedFiniteHistory_iff {A R k j T : V} :
    (⟨j,T⟩ₖ : V) ∈ godelPresentedFiniteHistory A R k ↔
      j ∈ succ k ∧ T = godelPresentedRoundTable A R j :=
  kpair_mem_classFunctionRestriction

instance godelPresentedFiniteHistory.definable :
    ℒₛₑₜ-function₃[V] godelPresentedFiniteHistory := by
  have h : ℒₛₑₜ-relation₄[V] (fun F A R k : V ↦
      ∀ row : V, row ∈ F ↔ ∃ j ∈ succ k, row = ⟨j,godelPresentedRoundTable A R j⟩ₖ) := by
    definability
  apply h.of_iff
  intro e
  simp only [mem_ext_iff,mem_godelPresentedFiniteHistory_iff]
  rfl

instance godelPresentedFiniteHistory.isFunction (A R k : V) :
    IsFunction (godelPresentedFiniteHistory A R k) :=
  classFunctionRestriction.isFunction _ _ _

@[simp] theorem domain_godelPresentedFiniteHistory (A R k : V) :
    domain (godelPresentedFiniteHistory A R k) = succ k :=
  domain_classFunctionRestriction _ _ _

theorem godelPresentedFiniteHistory_value {A R k j : V} (hj : j ∈ succ k) :
    (godelPresentedFiniteHistory A R k) ‘ j = godelPresentedRoundTable A R j :=
  value_eq_of_kpair_mem (IsFunction.mem_function _) (kpair_mem_godelPresentedFiniteHistory_iff.mpr ⟨hj,rfl⟩)

theorem godelPresentedFiniteHistory_finite (A R : V) {k : V} (hk : k ∈ (ω : V)) :
    IsFinite (godelPresentedFiniteHistory A R k) := by
  apply IsFunction.finite_of_finite_domain
  rw [domain_godelPresentedFiniteHistory]
  exact IsFinite.of_mem_ω (ω_succ_closed hk)

/-- No extraneous entries: a functional certificate with these values on this
domain is the canonical graph itself, not merely an agreeing approximation. -/
theorem godelPresentedFiniteHistory_eq_of_graph {F A R k : V} (hF : IsFunction F)
    (hd : domain F = succ k)
    (hRows : ∀ j ∈ succ k, ∀ T : V, ⟨j,T⟩ₖ ∈ F ↔ T = godelPresentedRoundTable A R j) :
    F = godelPresentedFiniteHistory A R k :=
  classFunctionRestriction_eq_of_graph _ hF hd hRows

theorem godelPresentedFiniteHistory_mem_constructibleHierarchy_limit {A R k δ : V}
    (hδ : IsLimitOrdinal δ) (hk : k ∈ (ω : V))
    (hTables : ∀ j ∈ succ k, godelPresentedRoundTable A R j ∈ constructibleHierarchy δ) :
    godelPresentedFiniteHistory A R k ∈ constructibleHierarchy δ := by
  have hM := constructibleHierarchy_limit_godelClosed hδ
  have hEmpty := mem_constructibleHierarchy_limit_of_hf hδ isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
  apply hM.finite_classFunctionRestriction_mem hEmpty _ _ (IsFinite.of_mem_ω (ω_succ_closed hk)) _ hTables
  intro j hj
  exact hM.naturals_subset hEmpty j (IsOrdinal.ω.transitive _ (ω_succ_closed hk) j hj)

/-- Uniform cost, independent of the native finite index, even when the
common stage containing the entries is not itself a limit. -/
theorem godelPresentedFiniteHistory_mem_constructibleHierarchy_advance_three {A R k γ : V}
    (hγ : IsOrdinal γ) (hω : (ω : V) ⊆ constructibleHierarchy γ) (hk : k ∈ (ω : V))
    (hTables : ∀ j ∈ succ k, godelPresentedRoundTable A R j ∈ constructibleHierarchy γ) :
    godelPresentedFiniteHistory A R k ∈ constructibleHierarchy (constructibleStageAdvance γ 3) :=
  classFunctionRestriction_mem_constructibleHierarchy_advance_three _ _ hγ
    (IsFinite.of_mem_ω (ω_succ_closed hk))
    (fun j hj ↦ hω j (IsOrdinal.ω.transitive _ (ω_succ_closed hk) j hj)) hTables

/-- At a limit stage, admitting the actual finite history is equivalent to
admitting all its entries. No bound on the ranks of those entries is needed. -/
theorem godelPresentedFiniteHistory_mem_constructibleHierarchy_limit_iff {A R k δ : V}
    (hδ : IsLimitOrdinal δ) (hk : k ∈ (ω : V)) :
    godelPresentedFiniteHistory A R k ∈ constructibleHierarchy δ ↔
      ∀ j ∈ succ k, godelPresentedRoundTable A R j ∈ constructibleHierarchy δ := by
  refine ⟨?_,godelPresentedFiniteHistory_mem_constructibleHierarchy_limit hδ hk⟩
  intro hF j hj
  have hM := constructibleHierarchy_isTransitive hδ.1
  have hRow := hM.transitive _ hF _ (kpair_mem_godelPresentedFiniteHistory_iff.mpr ⟨hj,rfl⟩)
  exact (kpair_components_mem_of_mem_transitive (U := fun x : V ↦ x ∈ constructibleHierarchy δ)
    (fun a ha b hb ↦ hM.transitive a ha b hb) hRow).2

end LO.FirstOrder.SetTheory
