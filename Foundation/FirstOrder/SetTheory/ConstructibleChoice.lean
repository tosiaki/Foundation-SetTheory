module

public import Foundation.FirstOrder.SetTheory.ConstructibleSelfModel
public import Foundation.FirstOrder.SetTheory.TransitiveSetOperations
public import Foundation.FirstOrder.SetTheory.WellOrderRestriction

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- An ambient well-order remains a well-order in a transitive induced
Zermelo submodel containing its relation and carrier. Only downward
well-foundedness is claimed; the converse is false in general. -/
theorem isWellOrderOn_transitiveSubtype_of_ambient {U : Set V}
    [Nonempty U] [U ⊧ₘ* 𝗭] (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (R X : U) (hR : IsWellOrderOn R.val X.val) : IsWellOrderOn R X := by
  have hp (x y : U) : (⟨x,y⟩ₖ : U) ∈ R ↔
      (⟨x.val,y.val⟩ₖ : V) ∈ R.val := by
    change (⟨x,y⟩ₖ : U).val ∈ R.val ↔ _
    rw [transitiveSubtype_kpair_val hU]
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro p hpR
    change p.val ∈ (X ×ˢ X : U).val
    rw [transitiveSubtype_prod_val hU]
    exact hR.1.subset_prod p.val hpR
  · intro x hx hxx
    exact hR.1.irrefl hx ((hp x x).mp hxx)
  · intro x hx y hy z hz hxy hyz
    exact (hp x z).mpr (hR.1.trans hx hy hz ((hp x y).mp hxy) ((hp y z).mp hyz))
  · intro x hx y hy
    rcases hR.1.trichotomy hx hy with h | h | h
    · exact Or.inl ((hp x y).mpr h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr ((hp y x).mpr h))
  · intro A hAX hn
    have hnVal : A.val ≠ (∅ : V) := by
      intro h
      apply hn
      apply Subtype.val_injective
      exact h.trans (transitiveSubtype_empty_val hU).symm
    obtain ⟨m,hm,hLeast⟩ := hR.2 A.val ((subset_subtype_iff hU A X).mp hAX) hnVal
    let mU : U := ⟨m,hU A.val A.property m hm⟩
    refine ⟨mU,hm,fun a ha ↦ ?_⟩
    rcases hLeast a.val ha with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr ((hp mU a).mpr h)

variable [V ⊧ₘ* 𝗭𝗙]

attribute [local instance] constructible_modelsZermelo constructible_modelsZF

/-- A stage-wise well-ordering hypothesis implies well-ordering of all
sets in a universe satisfying V=L. This implication assumes no AC. -/
theorem hasWellOrdering_of_constructibleStages
    (hVL : ∀ X : V, IsConstructible X)
    (hStages : ∀ α : V, IsOrdinal α → IsWellOrderable (constructibleHierarchy α)) :
    HasWellOrdering V := by
  intro X
  obtain ⟨α,hα,hX⟩ := hVL X
  apply (hStages α hα).of_subset
  intro x hx
  exact (constructibleHierarchy_isTransitive hα).transitive X hX x hx

/-- Explicit construction obligation for choice in L: each ambient L
stage has an ambient well-order whose relation itself belongs to L.
This is not assumed to follow merely from ambient well-orderability. -/
def HasConstructibleStageWellOrders (V : Type*) [SetStructure V] [Nonempty V]
    [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] : Prop :=
  ∀ α : V, IsOrdinal α → ∃ R : V,
    IsConstructible R ∧ IsWellOrderOn R (constructibleHierarchy α)

theorem constructible_stage_isWellOrderable_of_constructibleStageWellOrders
    (hStages : HasConstructibleStageWellOrders V) (α : Constructible V)
    (hα : IsOrdinal α) :
    IsWellOrderable (constructibleHierarchy α) := by
  letI : Nonempty (constructibleClass (V := V)) := constructibleNonempty
  letI : (constructibleClass (V := V)) ⊧ₘ* 𝗭 := constructible_modelsZermelo
  letI : (constructibleClass (V := V)) ⊧ₘ* 𝗭𝗙 := constructible_modelsZF
  have hαVal : IsOrdinal α.val :=
    (isOrdinal_subtype_iff constructibleClass_isTransitive α).mp hα
  obtain ⟨R,hRL,hR⟩ := hStages α.val hαVal
  let RL : Constructible V := ⟨R,hRL⟩
  refine ⟨RL,isWellOrderOn_transitiveSubtype_of_ambient
    (U := constructibleClass (V := V)) constructibleClass_isTransitive
    RL (constructibleHierarchy α) ?_⟩
  rwa [constructibleHierarchy_in_constructible α hαVal]

theorem constructible_hasWellOrdering_of_constructibleStageWellOrders
    (hStages : HasConstructibleStageWellOrders V) : HasWellOrdering (Constructible V) := by
  letI := constructible_modelsZermelo (V := V)
  letI := constructible_modelsZF (V := V)
  exact hasWellOrdering_of_constructibleStages constructible_isInternallyConstructible
    (constructible_stage_isWellOrderable_of_constructibleStageWellOrders hStages)

theorem constructible_hasChoice_of_constructibleStageWellOrders
    (hStages : HasConstructibleStageWellOrders V) : HasChoice (Constructible V) := by
  letI := constructible_modelsZermelo (V := V)
  exact (constructible_hasWellOrdering_of_constructibleStageWellOrders hStages).hasChoice

/-- Conditional choice-in-L theorem. The substantive canonical-stage
well-order construction is retained as the explicit hypothesis. -/
theorem constructible_modelsZFC_of_constructibleStageWellOrders
    (hStages : HasConstructibleStageWellOrders V) : (Constructible V) ⊧ₘ* 𝗭𝗙𝗖 := by
  letI := constructible_modelsZermelo (V := V)
  exact ModelsTheory.add_iff.mpr ⟨constructible_modelsZF,
    models_AC_iff.mpr (constructible_hasChoice_of_constructibleStageWellOrders hStages)⟩

end LO.FirstOrder.SetTheory
