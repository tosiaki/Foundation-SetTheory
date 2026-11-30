module

public import Foundation.FirstOrder.SetTheory.LevyConstructibleHierarchy
public import Foundation.FirstOrder.SetTheory.LevyAbsoluteness
public import Foundation.FirstOrder.SetTheory.ConstructibleZF

@[expose] public section
namespace LO.FirstOrder.SetTheory

universe v
variable {V : Type v} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

section TransitiveZFModels
variable {U : Set V} [Nonempty U] [U ⊧ₘ* 𝗭] [U ⊧ₘ* 𝗭𝗙]

/-- The ordinal-guarded constructible hierarchy graph is absolute between
a ZF model and a transitive induced ZF submodel. The model hypotheses are
essential: no arbitrary limit constructible stage is treated as a ZF model. -/
theorem constructibleHierarchy_graph_absolute
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (e : Fin 2 → U) :
    (IsOrdinal (e 1) ∧ e 0 = constructibleHierarchy (e 1)) ↔
      (IsOrdinal (e 1).val ∧ (e 0).val = constructibleHierarchy (e 1).val) := by
  have hAbs := constructibleHierarchyFormula_deltaOne.1.delta_one_absolute hU
    constructibleHierarchyFormula_deltaOne.2 e (Empty.elim : Empty → U)
  exact (eval_constructibleHierarchyFormula e Empty.elim).symm.trans
    (hAbs.trans (eval_constructibleHierarchyFormula _ _))

/-- At every ordinal of the transitive ZF submodel, its native L stage
has exactly the ambient stage as its underlying set. -/
theorem constructibleHierarchy_values_agree
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (α : U) (hα : IsOrdinal α.val) :
    (constructibleHierarchy α).val = constructibleHierarchy α.val := by
  have hαSmall : IsOrdinal α := (isOrdinal_subtype_iff hU α).mpr hα
  exact ((constructibleHierarchy_graph_absolute hU ![constructibleHierarchy α,α]).mp
    ⟨hαSmall,rfl⟩).2

/-- Stage membership agrees as well, provided the common index is an
ordinal. Off-ordinal defaults are deliberately not compared. -/
theorem constructibleStageMembership_absolute
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (x α : U) (hα : IsOrdinal α.val) :
    x ∈ constructibleHierarchy α ↔ x.val ∈ constructibleHierarchy α.val := by
  change x.val ∈ (constructibleHierarchy α).val ↔ _
  rw [constructibleHierarchy_values_agree hU α hα]

end TransitiveZFModels

/-- The fixed set-language sentence V=L. Its constituent unbounded
constructibility predicate is Sigma-one, not asserted Delta-one. -/
def axiomOfConstructibility : Sentence ℒₛₑₜ := ∀⁰ isConstructibleFormula

theorem eval_axiomOfConstructibility :
    (V ⊧ₘ axiomOfConstructibility) ↔ ∀ x : V, IsConstructible x := by
  simp only [models_iff,axiomOfConstructibility,Semiformula.eval_all,
    eval_isConstructibleFormula,Matrix.cons_val_zero]

section ConstructibleModel
attribute [local instance] constructible_modelsZermelo constructible_modelsZF

/-- Global L computes the same hierarchy at each of its ordinals. This
uses the already proved ZF class model, not a local-stage reflection claim. -/
theorem constructibleHierarchy_in_constructible (α : Constructible V)
    (hα : IsOrdinal α.val) :
    (constructibleHierarchy α).val = constructibleHierarchy α.val := by
  letI : Nonempty (constructibleClass (V := V)) := constructibleNonempty
  letI : (constructibleClass (V := V)) ⊧ₘ* 𝗭 := constructible_modelsZermelo
  letI : (constructibleClass (V := V)) ⊧ₘ* 𝗭𝗙 := constructible_modelsZF
  exact constructibleHierarchy_values_agree (U := constructibleClass (V := V))
    constructibleClass_isTransitive α hα

/-- Every member of the ambient constructible class is constructible
also according to that class's own native hierarchy. No choice is used. -/
theorem constructible_isInternallyConstructible (x : Constructible V) :
    IsConstructible x := by
  obtain ⟨α,hα,hx⟩ := x.property
  let αL : Constructible V := ⟨α,isConstructible_of_isOrdinal hα⟩
  refine ⟨αL,(isOrdinal_subtype_iff constructibleClass_isTransitive αL).mpr hα,?_⟩
  change x.val ∈ (constructibleHierarchy αL).val
  rw [constructibleHierarchy_in_constructible αL hα]
  exact hx

/-- The induced global constructible model satisfies the actual fixed
sentence V=L, in addition to the previously established ZF axioms. -/
theorem constructible_modelsAxiomOfConstructibility :
    (Constructible V) ⊧ₘ axiomOfConstructibility :=
  eval_axiomOfConstructibility.mpr constructible_isInternallyConstructible

/-- Equivalent fixed-formula relativization of L's V=L theorem. -/
theorem constructible_evalInClass_axiomOfConstructibility :
    evalInClass (IsConstructible (V := V)) ![] axiomOfConstructibility :=
  (constructible_modelsSentence_iff axiomOfConstructibility).mp
    constructible_modelsAxiomOfConstructibility

end ConstructibleModel
end LO.FirstOrder.SetTheory
