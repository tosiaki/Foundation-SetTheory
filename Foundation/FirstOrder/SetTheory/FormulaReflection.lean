module

public import Foundation.FirstOrder.SetTheory.FormulaReflectionCriterion
public import Foundation.FirstOrder.SetTheory.WitnessClosure
public import Foundation.FirstOrder.SetTheory.WitnessClosedHullCardinality

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A finite family of formulas may have different parameter arities. -/
structure FormulaReflectionRequest where
  arity : ℕ
  formula : Semisentence ℒₛₑₜ arity

/-- All quantifier requirements for a finite family, with duplicates harmless. -/
def formulaReflectionRequirements (ps : List FormulaReflectionRequest) : List FormulaWitnessRule :=
  ps.flatMap (fun p ↦ formulaWitnessRules p.formula)

omit [V ⊧ₘ* 𝗭𝗙] in
/-- A native set-indexed witness-closed carrier reflects every formula
whose finite list of quantifier requirements it includes. No index is
required to be in the carrier. -/
theorem reflectsFormulaInClass_of_family_witness_closed
    (U : V → Prop) {H : V} (hHU : ∀ x ∈ H, U x)
    (rs : List FormulaWitnessRule)
    (hClosed : IsFamilyWitnessClosed (formulaWitnessFamily rs U) (rs.length : V) H)
    {n : ℕ} (φ : Semisentence ℒₛₑₜ n)
    (hInclude : ∀ r ∈ formulaWitnessRules φ, r ∈ rs) :
    ReflectsFormulaInClass U H φ := by
  apply reflectsFormulaInClass_of_witness_rules U H hHU φ
  intro r hr e he hEx
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp (hInclude r hr)
  have hrj : rs[j] = r := hj
  let t := quoteInternalAssignment H e
  have ht : t ∈ internalFiniteAssignments H :=
    (quoteInternalAssignment_valid e he).mem_internalFiniteAssignments
  have hRead : (fun i : Fin r.arity ↦ t ‘ ((i : ℕ) : V)) = e := by
    funext i
    exact quoteInternalAssignment_value e he i
  have hHolds (w : V) : (rs[j]).Holds U t w ↔
      U w ∧ if r.positive then evalInClass U (w :> e) r.body
        else ¬evalInClass U (w :> e) r.body := by
    rw [hrj]
    simp only [FormulaWitnessRule.Holds, hRead]
  have hIndex : ((j : ℕ) : V) ∈ (rs.length : V) :=
    (mem_natCast_iff_exists_fin rs.length _).mpr ⟨j, rfl⟩
  have hEx' : ∃ w, formulaWitnessFamily rs U ((j : ℕ) : V) t w := by
    obtain ⟨w, hw⟩ := hEx
    exact ⟨w, (formulaWitnessFamily_at_index rs U j t w).mpr ((hHolds w).mpr hw)⟩
  obtain ⟨w, hw, hR⟩ := hClosed _ hIndex t ht hEx'
  exact ⟨w, hw, ((hHolds w).mp
    ((formulaWitnessFamily_at_index rs U j t w).mp hR)).2⟩

omit [V ⊧ₘ* 𝗭𝗙] in
/-- The same carrier reflects all formulas in a supplied finite family. -/
theorem reflects_formula_family_of_witness_closed (U : V → Prop) {H : V}
    (hHU : ∀ x ∈ H, U x) (ps : List FormulaReflectionRequest)
    (hClosed : IsFamilyWitnessClosed
      (formulaWitnessFamily (formulaReflectionRequirements ps) U)
      ((formulaReflectionRequirements ps).length : V) H) :
    ∀ p ∈ ps, ReflectsFormulaInClass U H p.formula := by
  intro p hp
  apply reflectsFormulaInClass_of_family_witness_closed U hHU
    (formulaReflectionRequirements ps) hClosed p.formula
  intro r hr
  exact List.mem_flatMap.mpr ⟨p, hp, hr⟩

/-- Reflection in the ambient universe for one fixed external formula. -/
def ReflectsFormula (H : V) {n : ℕ} (φ : Semisentence ℒₛₑₜ n) : Prop :=
  ∀ e : Fin n → V, (∀ i, e i ∈ H) →
    (evalInSet H e Empty.elim φ ↔ V ⊧/e φ)

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
theorem reflectsFormula_iff_univ {H : V} {n : ℕ} (φ : Semisentence ℒₛₑₜ n) :
    ReflectsFormula H φ ↔ ReflectsFormulaInClass (fun _ : V ↦ True) H φ := by
  simp only [ReflectsFormula, ReflectsFormulaInClass, evalInClass_univ]

/-- Levy reflection for a finite external family, without any choice axiom.
The size of this hull is unrestricted. -/
theorem exists_reflecting_formula_family (ps : List FormulaReflectionRequest) (X : V) :
    ∃ H : V, X ⊆ H ∧ ∀ p ∈ ps, ReflectsFormula H p.formula := by
  let rs := formulaReflectionRequirements ps
  obtain ⟨H, hXH, hClosed⟩ := exists_family_witness_closed_hull
    (formulaWitnessFamily rs (fun _ : V ↦ True))
    (formulaWitnessFamily_definable rs _ (Language.Definable.const True)) (rs.length : V) X
  refine ⟨H, hXH, ?_⟩
  intro p hp
  apply (reflectsFormula_iff_univ p.formula).mpr
  exact reflects_formula_family_of_witness_closed _ (fun _ _ ↦ True.intro) ps hClosed p hp

/-- Each fixed set-theoretic predicate reflects in a set containing any
given seed. This is a schema, not a uniform universe truth predicate. -/
theorem exists_reflecting_formula {n : ℕ} (φ : Semisentence ℒₛₑₜ n) (X : V) :
    ∃ H : V, X ⊆ H ∧ ReflectsFormula H φ := by
  let p : FormulaReflectionRequest := ⟨n, φ⟩
  obtain ⟨H, hXH, hReflect⟩ := exists_reflecting_formula_family [p] X
  exact ⟨H, hXH, hReflect p (List.mem_cons_self)⟩

/-- Under explicit choice the finite-formula hull can be kept no larger
than the seed together with omega, i.e. max(|X|,aleph-zero). Transitivity
is not asserted for this cardinal-small variant. -/
theorem exists_small_reflecting_formula_family (hAC : HasChoice V)
    (ps : List FormulaReflectionRequest) (X : V) :
    ∃ H : V, X ⊆ H ∧ H ≤# (X ∪ (ω : V)) ∧
      ∀ p ∈ ps, ReflectsFormula H p.formula := by
  let rs := formulaReflectionRequirements ps
  have hI : (rs.length : V) ≤# (ω : V) :=
    cardLE_of_subset (IsOrdinal.ω.transitive _ (ofNat_mem_ω rs.length))
  obtain ⟨H, hXH, hSize, hClosed⟩ := exists_countable_family_small_witness_closed_hull hAC
    (formulaWitnessFamily rs (fun _ : V ↦ True))
    (formulaWitnessFamily_definable rs _ (Language.Definable.const True))
    (rs.length : V) X hI
  refine ⟨H, hXH, hSize, ?_⟩
  intro p hp
  apply (reflectsFormula_iff_univ p.formula).mpr
  exact reflects_formula_family_of_witness_closed _ (fun _ _ ↦ True.intro) ps hClosed p hp

theorem exists_small_reflecting_formula (hAC : HasChoice V)
    {n : ℕ} (φ : Semisentence ℒₛₑₜ n) (X : V) :
    ∃ H : V, X ⊆ H ∧ H ≤# (X ∪ (ω : V)) ∧ ReflectsFormula H φ := by
  let p : FormulaReflectionRequest := ⟨n, φ⟩
  obtain ⟨H, hXH, hSize, hReflect⟩ := exists_small_reflecting_formula_family hAC [p] X
  exact ⟨H, hXH, hSize, hReflect p (List.mem_cons_self)⟩

end LO.FirstOrder.SetTheory
