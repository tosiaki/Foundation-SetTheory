module

public import Foundation.FirstOrder.SetTheory.NativeAssignmentTruthSlices
public import Foundation.FirstOrder.SetTheory.InternalSetFormulaBounded

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Native finite class-function graphs cost three successor stages
once their keys and values are in the working stage. The graph is supplied
by Replacement, not by choosing witnesses or decoding native finiteness. -/
theorem classFunctionRestriction_mem_constructibleHierarchy_advance_three
    (G : V → V) (hG : ℒₛₑₜ-function₁[V] G) {α C : V}
    (hα : IsOrdinal α) (hFin : IsFinite C) (hC : C ⊆ constructibleHierarchy α)
    (hValues : ∀ c ∈ C, G c ∈ constructibleHierarchy α) :
    classFunctionRestriction G hG C ∈
      constructibleHierarchy (constructibleStageAdvance α 3) := by
  have hFinite : IsFinite (classFunctionRestriction G hG C) :=
    IsFunction.finite_of_finite_domain (by simpa only [domain_classFunctionRestriction] using hFin)
  apply hFinite.mem_constructibleHierarchy_succ_of_subset
    (constructibleStageAdvance_isOrdinal hα 2)
  intro z hz
  obtain ⟨c,hc,rfl⟩ := mem_classFunctionRestriction.mp hz
  exact kpair_mem_constructibleHierarchy_advance_two hα (hC c hc) (hValues c hc)

/-- Once L_alpha contains each native natural, it contains every native
hereditarily finite set. This uses the exact ordinal trace of L, not a
rank-to-constructibility inference. -/
theorem cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset {α : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α) :
    cumulativeHierarchy (ω : V) ⊆ constructibleHierarchy α := by
  rw [← constructibleHierarchy_omega_eq_cumulativeHierarchy]
  exact constructibleHierarchy_mono IsOrdinal.ω hα
    (fun n hn ↦ (ordinal_mem_constructibleHierarchy_iff hα (IsOrdinal.nat hn)).mp (hω n hn))

/-- Actual truth slices indexed by native context/formula pairs. This
collects only the given support, not all formulas or all arities. -/
noncomputable def nativeAssignmentTruthFamily (A C : V) : V :=
  classFunctionRestriction
    (fun c ↦ nativeAssignmentTruthSlice A (kpair.π₁ c) (kpair.π₂ c)) (by definability) C

instance nativeAssignmentTruthFamily.definable :
    ℒₛₑₜ-function₂[V] (nativeAssignmentTruthFamily (V := V)) := by
  have hEq : (fun H A C : V ↦ H = nativeAssignmentTruthFamily A C) =
      (fun H A C : V ↦ ∀ z, z ∈ H ↔ ∃ c ∈ C,
        z = ⟨c,nativeAssignmentTruthSlice A (kpair.π₁ c) (kpair.π₂ c)⟩ₖ) := by
    funext H A C
    apply propext
    rw [mem_ext_iff]
    simp only [nativeAssignmentTruthFamily,mem_classFunctionRestriction]
  show ℒₛₑₜ-relation₃[V] (fun H A C ↦ H = nativeAssignmentTruthFamily A C)
  rw [hEq]
  definability

instance nativeAssignmentTruthFamily.isFunction (A C : V) :
    IsFunction (nativeAssignmentTruthFamily A C) :=
  classFunctionRestriction.isFunction _ _ _

@[simp] theorem domain_nativeAssignmentTruthFamily (A C : V) :
    domain (nativeAssignmentTruthFamily A C) = C :=
  domain_classFunctionRestriction _ _ _

theorem kpair_mem_nativeAssignmentTruthFamily {A C c S : V} :
    ⟨c,S⟩ₖ ∈ nativeAssignmentTruthFamily A C ↔
      c ∈ C ∧ S = nativeAssignmentTruthSlice A (kpair.π₁ c) (kpair.π₂ c) :=
  kpair_mem_classFunctionRestriction

theorem nativeAssignmentTruthFamily_value {A C n p : V} (hc : (⟨n,p⟩ₖ : V) ∈ C) :
    value (nativeAssignmentTruthFamily A C) (⟨n,p⟩ₖ : V) = nativeAssignmentTruthSlice A n p := by
  apply value_eq_of_kpair_mem (IsFunction.mem_function (nativeAssignmentTruthFamily A C))
  apply kpair_mem_nativeAssignmentTruthFamily.mpr
  exact ⟨hc,by simp⟩

theorem nativeAssignmentTruthFamily_finite {A C : V} (hC : IsFinite C) :
    IsFinite (nativeAssignmentTruthFamily A C) :=
  IsFunction.finite_of_finite_domain (by simpa only [domain_nativeAssignmentTruthFamily] using hC)

/-- Every supplied HF parsing support has its actual truth-family graph
at one uniform eight-successor bound. Supported certificates guarantee
that every key is a valid context/formula pair, including quantified
subformulas at their correct successor contexts. -/
theorem nativeAssignmentTruthFamily_mem_constructibleHierarchy_advance_eight
    {α C U : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hC : C ∈ cumulativeHierarchy (ω : V))
    (hCert : IsSupportedInternalSetFormulaCertificate (∅ : V) C U) :
    nativeAssignmentTruthFamily (constructibleHierarchy α) C ∈
      constructibleHierarchy (constructibleStageAdvance α 8) := by
  have hHF := cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset hα hω
  have hKeys : C ⊆ constructibleHierarchy (constructibleStageAdvance α 5) := by
    intro c hc
    exact constructibleHierarchy_advance_mono hα (show 0 ≤ 5 by decide) c
      (hHF c (isLimitOrdinal_omega.transitive_cumulativeHierarchy.transitive C hC c hc))
  have hValues : ∀ c ∈ C,
      nativeAssignmentTruthSlice (constructibleHierarchy α) (kpair.π₁ c) (kpair.π₂ c) ∈
        constructibleHierarchy (constructibleStageAdvance α 5) := by
    intro c hc
    obtain ⟨n,_hn,p,_hp,rfl,_hclause⟩ := hCert c hc
    simpa only [kpair.π₁_kpair,kpair.π₂_kpair] using
      nativeAssignmentTruthSlice_mem_constructibleHierarchy_advance_five hα hω
        (hCert.forget.formula hc)
  simpa only [constructibleStageAdvance] using
    classFunctionRestriction_mem_constructibleHierarchy_advance_three
      (fun c ↦ nativeAssignmentTruthSlice (constructibleHierarchy α) (kpair.π₁ c) (kpair.π₂ c))
      (by definability) (constructibleStageAdvance_isOrdinal hα 5)
      (isFinite_of_mem_cumulativeHierarchy_omega hC) hKeys hValues

/-- Every native formula has actual finite truth-family witnesses at the
same bound, independent of its native depth and arity. Existing native
HF parsing certificates provide the support; no new syntax encoding,
external enumeration, or object-level choice is needed. -/
theorem IsInternalSetFormula.exists_nativeAssignmentTruthFamily_mem_advance_eight
    {α n p : V} (hp : IsInternalSetFormula (∅ : V) n p)
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α) :
    ∃ C ∈ cumulativeHierarchy (ω : V), ∃ U ∈ cumulativeHierarchy (ω : V),
      V ⊧/![(∅ : V),n,p,C,U] boundedInternalSetFormulaWitness ∧
      nativeAssignmentTruthFamily (constructibleHierarchy α) C ∈
        constructibleHierarchy (constructibleStageAdvance α 8) := by
  obtain ⟨C,hC,U,hU,hWitness⟩ :=
    hp.exists_hf_bounded_certificate_of_free_codes (empty_subset _)
  have hCert := (eval_boundedInternalSetFormulaWitness_iff _).mp hWitness
  exact ⟨C,hC,U,hU,hWitness,
    nativeAssignmentTruthFamily_mem_constructibleHierarchy_advance_eight hα hω hC hCert.1⟩

/-- These actual finite truth-family witnesses already belong to every
later nonzero limit stage. A full uniform satisfaction collector still
requires a separate certificate checker and its correctness proof. -/
theorem IsInternalSetFormula.exists_nativeAssignmentTruthFamily_mem_limit
    {α δ n p : V} (hp : IsInternalSetFormula (∅ : V) n p)
    (hδ : IsLimitOrdinal δ) (hαδ : α ∈ δ)
    (hω : (ω : V) ⊆ constructibleHierarchy α) :
    ∃ C ∈ cumulativeHierarchy (ω : V), ∃ U ∈ cumulativeHierarchy (ω : V),
      V ⊧/![(∅ : V),n,p,C,U] boundedInternalSetFormulaWitness ∧
      nativeAssignmentTruthFamily (constructibleHierarchy α) C ∈ constructibleHierarchy δ := by
  obtain ⟨C,hC,U,hU,hWitness,hFamily⟩ :=
    hp.exists_nativeAssignmentTruthFamily_mem_advance_eight (hδ.1.of_mem hαδ) hω
  exact ⟨C,hC,U,hU,hWitness,
    constructibleHierarchy_subset_of_mem hδ.1 (constructibleStageAdvance_mem_limit hδ hαδ 8)
      _ hFamily⟩

end LO.FirstOrder.SetTheory

