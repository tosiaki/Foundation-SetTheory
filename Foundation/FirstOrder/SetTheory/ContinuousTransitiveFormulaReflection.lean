module

public import Foundation.FirstOrder.SetTheory.FormulaReflection
public import Foundation.FirstOrder.SetTheory.ContinuousTransitiveWitnessClosure

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Reflection at arbitrarily late limit stages of a definable continuous
transitive chain, relative to its class union. The additional successor
power-set bound is unnecessary. -/
theorem IsContinuousTransitiveChain.exists_reflecting_formula_family_limit
    {F : V → V} (hF : IsContinuousTransitiveChain F)
    (hDef : ℒₛₑₜ-function₁[V] F) (ps : List FormulaReflectionRequest)
    {X β : V} (hβ : IsOrdinal β) (hX : X ⊆ F β) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧ X ⊆ F δ ∧
      ∀ p ∈ ps, ReflectsFormulaInClass (ordinalChainUnion F) (F δ) p.formula := by
  let U := ordinalChainUnion F
  let rs := formulaReflectionRequirements ps
  have hU : ℒₛₑₜ-predicate[V] U := ordinalChainUnion.definable F hDef
  obtain ⟨δ, hδ, hβδ, hXδ, hClosed⟩ := hF.exists_family_witness_closed_limit hDef
    (formulaWitnessFamily rs U) (formulaWitnessFamily_definable rs U hU)
    (rs.length : V) hβ hX
  have hClosed' : IsFamilyWitnessClosed (formulaWitnessFamily rs U) (rs.length : V) (F δ) := by
    intro i hi t ht hEx
    have hEx' : ∃ w, U w ∧ formulaWitnessFamily rs U i t w := by
      obtain ⟨w, hw⟩ := hEx
      obtain ⟨j, hj, hBody⟩ := hw
      exact ⟨w, hBody.1, j, hj, hBody⟩
    obtain ⟨w, hw, _, hR⟩ := hClosed i hi t ht hEx'
    exact ⟨w, hw, hR⟩
  exact ⟨δ, hδ, hβδ, hXδ,
    reflects_formula_family_of_witness_closed U (hF.subset_union hδ.1) ps hClosed'⟩

/-- Each seed whose members lie somewhere in the chain union has a common
stage bound. Reflection stages can be required to exceed any given ordinal. -/
theorem IsContinuousTransitiveChain.exists_reflecting_formula_family_limit_of_subset_union
    {F : V → V} (hF : IsContinuousTransitiveChain F)
    (hDef : ℒₛₑₜ-function₁[V] F) (ps : List FormulaReflectionRequest)
    (X : V) {β : V} (hβ : IsOrdinal β)
    (hX : ∀ x ∈ X, ordinalChainUnion F x) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧ X ⊆ F δ ∧
      ∀ p ∈ ps, ReflectsFormulaInClass (ordinalChainUnion F) (F δ) p.formula := by
  obtain ⟨ξ, hξ, hXξ⟩ := hF.exists_stage_of_subset_union hDef hX
  have hMax := ordinalMax_isOrdinal hβ hξ
  have hXMax : X ⊆ F (ordinalMax β ξ) := subset_trans hXξ
    (hF.mono ξ (ordinalMax β ξ) hξ hMax (subset_union_right β ξ))
  obtain ⟨δ, hδ, hMaxδ, hXδ, hReflect⟩ :=
    hF.exists_reflecting_formula_family_limit hDef ps hMax hXMax
  have hβδ : β ∈ δ := by
    letI := hβ
    letI := hMax
    rcases (IsOrdinal.subset_iff (α := β) (β := ordinalMax β ξ)).mp
      (subset_union_left β ξ) with he | hm
    · exact he ▸ hMaxδ
    · exact hδ.1.transitive _ hMaxδ β hm
  exact ⟨δ, hδ, hβδ, hXδ, hReflect⟩

/-- Levy reflection in cumulative-hierarchy stages, simultaneously for a
finite family. The ordinal can be required to be limit and arbitrarily late.
This theorem is entirely in ZF. -/
theorem exists_cumulativeHierarchy_reflecting_formula_family_limit
    (ps : List FormulaReflectionRequest) (X : V) {β : V} (hβ : IsOrdinal β) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧ X ⊆ cumulativeHierarchy δ ∧
      ∀ p ∈ ps, ReflectsFormula (cumulativeHierarchy δ) p.formula := by
  let rs := formulaReflectionRequirements ps
  obtain ⟨δ, hδ, hβδ, hXδ, hClosed⟩ := exists_cumulativeHierarchy_family_witness_closed_limit
    (formulaWitnessFamily rs (fun _ : V ↦ True))
    (formulaWitnessFamily_definable rs _ (Language.Definable.const True))
    (rs.length : V) X hβ
  refine ⟨δ, hδ, hβδ, hXδ, ?_⟩
  intro p hp
  apply (reflectsFormula_iff_univ p.formula).mpr
  exact reflects_formula_family_of_witness_closed _ (fun _ _ ↦ True.intro) ps hClosed p hp

theorem exists_cumulativeHierarchy_reflecting_formula_limit
    {n : ℕ} (φ : Semisentence ℒₛₑₜ n) (X : V) {β : V} (hβ : IsOrdinal β) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧ X ⊆ cumulativeHierarchy δ ∧
      ReflectsFormula (cumulativeHierarchy δ) φ := by
  let p : FormulaReflectionRequest := ⟨n, φ⟩
  obtain ⟨δ, hδ, hβδ, hXδ, hReflect⟩ :=
    exists_cumulativeHierarchy_reflecting_formula_family_limit [p] X hβ
  exact ⟨δ, hδ, hβδ, hXδ, hReflect p (List.mem_cons_self)⟩

/-- The transitive reflecting-hull variant follows already from the
limit-rank version. No cardinal-smallness claim is combined with it. -/
theorem exists_transitive_reflecting_formula_family
    (ps : List FormulaReflectionRequest) (X : V) :
    ∃ H : V, X ⊆ H ∧ IsTransitive H ∧ ∀ p ∈ ps, ReflectsFormula H p.formula := by
  obtain ⟨δ, hδ, _, hXδ, hReflect⟩ :=
    exists_cumulativeHierarchy_reflecting_formula_family_limit ps X (IsOrdinal.zero (V := V))
  exact ⟨cumulativeHierarchy δ, hXδ, cumulativeHierarchy_isTransitive hδ.1, hReflect⟩

theorem exists_transitive_reflecting_formula {n : ℕ}
    (φ : Semisentence ℒₛₑₜ n) (X : V) :
    ∃ H : V, X ⊆ H ∧ IsTransitive H ∧ ReflectsFormula H φ := by
  let p : FormulaReflectionRequest := ⟨n, φ⟩
  obtain ⟨H, hXH, hTrans, hReflect⟩ := exists_transitive_reflecting_formula_family [p] X
  exact ⟨H, hXH, hTrans, hReflect p (List.mem_cons_self)⟩

end LO.FirstOrder.SetTheory
