module

public import Foundation.FirstOrder.SetTheory.GodelFiniteSupport
public import Foundation.FirstOrder.SetTheory.InternalGodelHullCharacterization
public import Foundation.FirstOrder.SetTheory.ConstructibleHierarchyOrdinals

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- All subsets of a native finite transitive carrier are definable over it
with finite element parameters. No external enumeration is used. -/
theorem IsTransitive.definablePowerSet_eq_power_of_finite {A : V}
    (hA : IsTransitive A) (hFin : IsFinite A) :
    definablePowerSet A = ℘ A := by
  apply mem_ext
  intro B
  constructor
  · intro hB
    exact definablePowerSet_subset_power A B hB
  · intro hB
    have hBA := mem_power_iff.mp hB
    have hClosed := internallyGodelGenerated_closed A
    have hDef : ℒₛₑₜ-predicate[V] (IsInternalGodelGenerated A) :=
      Language.DefinableRel.comp (P := IsInternalGodelGenerated)
        (Language.DefinableFunction.const A)
        (Language.DefinableFunction.projection 0)
    have hEmpty := hClosed.empty_of_nonempty ⟨A,internallyGodelGenerated_self A⟩
    have hGen : IsInternalGodelGenerated A B :=
      hClosed.finite_set hDef hEmpty (IsFinite.of_subset hBA hFin)
        (fun x hx ↦ internallyGodelGenerated_of_mem (hBA x hx))
    exact hGen.mem_definablePowerSet hA hBA

/-- The two hierarchies agree at every native finite index, including
internally nonstandard naturals in a nonstandard ambient model. -/
theorem constructibleHierarchy_eq_cumulativeHierarchy_of_mem_omega {n : V}
    (hn : n ∈ (ω : V)) : constructibleHierarchy n = cumulativeHierarchy n := by
  have hP : ℒₛₑₜ-predicate[V]
      (fun n ↦ constructibleHierarchy n = cumulativeHierarchy n) :=
    Language.DefinableRel.comp (P := Eq) constructibleHierarchy.definable
      cumulativeHierarchy.definable
  apply naturalNumber_induction
    (P := fun n ↦ constructibleHierarchy n = cumulativeHierarchy n) hP ?_ ?_ n hn
  · rw [constructibleHierarchy_zero,cumulativeHierarchy_zero]
  · intro i hi ih
    rw [constructibleHierarchy_succ (IsOrdinal.nat hi),ih,
      (cumulativeHierarchy_isTransitive (IsOrdinal.nat hi)).definablePowerSet_eq_power_of_finite
        (isFinite_cumulativeHierarchy_of_mem_omega hi),
      cumulativeHierarchy_succ (IsOrdinal.nat hi)]

/-- L_omega contains exactly the native hereditarily finite sets. -/
theorem constructibleHierarchy_omega_eq_cumulativeHierarchy :
    constructibleHierarchy (ω : V) = cumulativeHierarchy (ω : V) := by
  apply mem_ext
  intro x
  rw [mem_constructibleHierarchy_limit isLimitOrdinal_omega,
    mem_cumulativeHierarchy_limit isLimitOrdinal_omega]
  constructor
  · rintro ⟨n,hn,hx⟩
    exact ⟨n,hn,(constructibleHierarchy_eq_cumulativeHierarchy_of_mem_omega hn) ▸ hx⟩
  · rintro ⟨n,hn,hx⟩
    exact ⟨n,hn,(constructibleHierarchy_eq_cumulativeHierarchy_of_mem_omega hn).symm ▸ hx⟩

omit [V ⊧ₘ* 𝗭𝗙] in
/-- A nonzero limit ordinal contains every native natural. This is a
subset assertion, not the assertion that omega belongs to that ordinal. -/
theorem IsLimitOrdinal.omega_subset {δ : V} (hδ : IsLimitOrdinal δ) :
    (ω : V) ⊆ δ := by
  letI := hδ.1
  have hZero : (0 : V) ∈ δ := by
    have hNonempty : IsNonempty δ :=
      ne_empty_iff_isNonempty.mp (by simpa only [zero_def] using hδ.2.1)
    simpa only [zero_def] using (IsOrdinal.empty_mem_iff_nonempty.mpr hNonempty)
  exact naturalNumber_induction (P := fun n ↦ n ∈ δ) (by definability)
    hZero (fun _ _ ih ↦ hδ.succ_mem ih)

/-- Every native HF set belongs to every limit constructible stage.
The whole HF collection need not itself belong to such a stage. -/
theorem cumulativeHierarchy_omega_subset_constructibleHierarchy_limit {δ : V}
    (hδ : IsLimitOrdinal δ) :
    cumulativeHierarchy (ω : V) ⊆ constructibleHierarchy δ := by
  rw [← constructibleHierarchy_omega_eq_cumulativeHierarchy]
  exact constructibleHierarchy_mono IsOrdinal.ω hδ.1 hδ.omega_subset

theorem mem_constructibleHierarchy_limit_of_hf {δ x : V}
    (hδ : IsLimitOrdinal δ) (hx : x ∈ cumulativeHierarchy (ω : V)) :
    x ∈ constructibleHierarchy δ :=
  cumulativeHierarchy_omega_subset_constructibleHierarchy_limit hδ x hx

end LO.FirstOrder.SetTheory

