module

public import Foundation.FirstOrder.SetTheory.LevyConstructibleWellOrder
public import Foundation.FirstOrder.SetTheory.ConstructibleClassWellOrder
public import Foundation.FirstOrder.SetTheory.ConstructibleSelfModel
public import Foundation.FirstOrder.SetTheory.TransitiveSetOperations

@[expose] public section
namespace LO.FirstOrder.SetTheory
universe v
variable {V : Type v} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

section TransitiveZFModels
variable {U : Set V} [Nonempty U] [U ⊧ₘ* 𝗭] [U ⊧ₘ* 𝗭𝗙]

/-- The actual fixed canonical-order graph is absolute between transitive
ZF models. The smaller-model ZF hypothesis is essential to this use of
uniform ZF-equivalent Delta-one normal forms. -/
theorem constructibleWellOrder_graph_absolute
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (e : Fin 2 → U) :
    (IsOrdinal (e 1) ∧ e 0 = constructibleWellOrder (e 1)) ↔
      (IsOrdinal (e 1).val ∧ (e 0).val = constructibleWellOrder (e 1).val) := by
  have hAbs := constructibleWellOrderFormula_deltaOne.1.delta_one_absolute hU
    constructibleWellOrderFormula_deltaOne.2 e (Empty.elim : Empty → U)
  exact (eval_constructibleWellOrderFormula e Empty.elim).symm.trans
    (hAbs.trans (eval_constructibleWellOrderFormula _ _))

theorem constructibleWellOrder_values_agree
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (α : U) (hα : IsOrdinal α.val) :
    (constructibleWellOrder α).val = constructibleWellOrder α.val := by
  have hαSmall : IsOrdinal α := (isOrdinal_subtype_iff hU α).mpr hα
  exact ((constructibleWellOrder_graph_absolute hU ![constructibleWellOrder α,α]).mp
    ⟨hαSmall,rfl⟩).2

/-- Internal constructibility of the target supplies a common internal
stage, so its full predecessor relation is absolute. Ambient
constructibility alone is not used to manufacture an internal witness. -/
theorem constructibleLess_absolute_of_internal_constructible
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (x y : U)
    (hy : IsConstructible y) :
    constructibleLess x y ↔ constructibleLess x.val y.val := by
  obtain ⟨α,hα,hyα⟩ := hy
  have hαVal : IsOrdinal α.val := (isOrdinal_subtype_iff hU α).mp hα
  have hStage := constructibleHierarchy_values_agree hU α hαVal
  have hyVal : y.val ∈ constructibleHierarchy α.val := by
    rw [← hStage]
    exact hyα
  rw [constructibleLess_predecessor_iff hα hyα,
    constructibleLess_predecessor_iff hαVal hyVal]
  change (x.val ∈ (constructibleHierarchy α).val ∧
    (⟨x,y⟩ₖ : U).val ∈ (constructibleWellOrder α).val) ↔ _
  rw [hStage,transitiveSubtype_kpair_val hU,
    constructibleWellOrder_values_agree hU α hαVal]

/-- Upward comparison needs no separate internal-constructibility
premise: an internal comparison already supplies it for both endpoints. -/
theorem constructibleLess_upward
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (x y : U)
    (hxy : constructibleLess x y) : constructibleLess x.val y.val :=
  (constructibleLess_absolute_of_internal_constructible hU x y
    (constructibleLess_support hxy).2).mp hxy

end TransitiveZFModels

section ConstructibleModel
attribute [local instance] constructible_modelsZermelo constructible_modelsZF

/-- Global L computes the same canonical order at all its ordinals.
This is a ZF-model absoluteness theorem, not a local limit-stage claim. -/
theorem constructibleWellOrder_in_constructible (α : Constructible V)
    (hα : IsOrdinal α.val) :
    (constructibleWellOrder α).val = constructibleWellOrder α.val := by
  letI : Nonempty (constructibleClass (V := V)) := constructibleNonempty
  letI : (constructibleClass (V := V)) ⊧ₘ* 𝗭 := constructible_modelsZermelo
  letI : (constructibleClass (V := V)) ⊧ₘ* 𝗭𝗙 := constructible_modelsZF
  exact constructibleWellOrder_values_agree (U := constructibleClass (V := V))
    constructibleClass_isTransitive α hα

/-- The actual ambient canonical stage-order relation belongs to L,
by computing the same uniform construction within the ZF class model L. -/
theorem isConstructible_constructibleWellOrder {α : V} (hα : IsOrdinal α) :
    IsConstructible (constructibleWellOrder α) := by
  let αL : Constructible V := ⟨α,isConstructible_of_isOrdinal hα⟩
  have h := constructibleWellOrder_in_constructible αL hα
  rw [← h]
  exact (constructibleWellOrder αL).property

theorem hasConstructibleStageWellOrders : HasConstructibleStageWellOrders V := by
  intro α hα
  exact ⟨constructibleWellOrder α,isConstructible_constructibleWellOrder hα,
    constructibleWellOrder_isWellOrderOn hα⟩

/-- Actual comparisons in global L agree with ambient comparisons.
Its prior V=L theorem supplies internal, not merely ambient, endpoint
constructibility. No analogous claim is made for arbitrary transitive sets. -/
theorem constructibleLess_in_constructible (x y : Constructible V) :
    constructibleLess x y ↔ constructibleLess x.val y.val := by
  letI : Nonempty (constructibleClass (V := V)) := constructibleNonempty
  letI : (constructibleClass (V := V)) ⊧ₘ* 𝗭 := constructible_modelsZermelo
  letI : (constructibleClass (V := V)) ⊧ₘ* 𝗭𝗙 := constructible_modelsZF
  exact constructibleLess_absolute_of_internal_constructible
    (U := constructibleClass (V := V)) constructibleClass_isTransitive x y
    (constructible_isInternallyConstructible y)

end ConstructibleModel
end LO.FirstOrder.SetTheory
