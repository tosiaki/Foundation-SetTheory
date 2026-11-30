module

public import Foundation.FirstOrder.SetTheory.ExpandedSetZFCompleteness
public import Foundation.FirstOrder.SetTheory.ExpandedSetZFDefinableSchemas
public import Foundation.FirstOrder.SetTheory.SetExpansionCollection
public import Foundation.FirstOrder.SetTheory.LevyConstructibleHierarchy

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {E : ℕ → Type}
local notation "L[" E "]" => Language.setWithRelations E

/-- The witness predicate is a genuine formula of the expanded language,
not membership in a set coding a relation. -/
def expandedCollectionSentence (φ : Semisentence L[E] 2) : Sentence L[E] :=
  “∀ A, ∃ B, ∀ x ∈ A, (∃ y, !φ x y) → ∃ y ∈ B, !φ x y”

/-- A *single* constructible stage collects witnesses to the given class
relation for every input in A that has any constructible witness. A need
not be constructible, and different inputs may have many witnesses. -/
def expandedConstructibleCollectionSentence (φ : Semisentence L[E] 2) : Sentence L[E] :=
  let C := isConstructibleFormula.lMap (Language.toSetWithRelations E)
  let H := constructibleHierarchyFormula.lMap (Language.toSetWithRelations E)
  “∀ A, ∃ α B, !H B α ∧ ∀ x ∈ A, (∃ y, !C y ∧ !φ x y) → ∃ y ∈ B, !φ x y”

section Model
variable {V : Type*} [Nonempty V] [SetStructure V] [s : Structure L[E] V]
    [Structure.Eq L[E] V] [V ⊧ₘ* (expandedSetZFAxioms E).toTheory]
    [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem expandedSetZF_collection_rank_bound
    (hred : s.lMap (Language.toSetWithRelations E) = standardStructure V)
    (R : V → V → Prop) (hR : L[E]-relation[V] R) (A : V) :
    ∃ γ : V, IsOrdinal γ ∧ ∀ x ∈ A, (∃ y : V, R x y) → ∃ y ∈ cumulativeHierarchy γ, R x y :=
  collection_rank_bound_in_setExpansion hred (fun P hP X ↦ expandedSetZF_separation_definable hred X P hP)
    (expandedSetZF_replacement_definable_total hred) R hR A

theorem expandedSetZF_constructible_witness_stage
    (hred : s.lMap (Language.toSetWithRelations E) = standardStructure V)
    (R : V → V → Prop) (hR : L[E]-relation[V] R) (A : V) :
    ∃ α : V, IsOrdinal α ∧ ∀ x ∈ A, (∃ y : V, IsConstructible y ∧ R x y) →
      ∃ y ∈ constructibleHierarchy α, R x y := by
  letI := hR
  letI : L[E]-predicate[V] IsConstructible := definable_in_setExpansion hred IsConstructible.definable
  obtain ⟨γ,_,h⟩ := expandedSetZF_collection_rank_bound hred
    (fun x y ↦ IsConstructible y ∧ R x y) (by definability) A
  let D : V := sep (cumulativeHierarchy γ) IsConstructible IsConstructible.definable
  obtain ⟨α,hα,hD⟩ := exists_constructibleHierarchy_stage_of_subset (X := D)
    (fun _ hz ↦ (mem_sep_iff.mp hz).2)
  refine ⟨α,hα,fun x hx he ↦ ?_⟩
  obtain ⟨y,hy,hL,hRxy⟩ := h x hx he
  exact ⟨y,hD y (mem_sep_iff.mpr ⟨hy,hL⟩),hRxy⟩

end Model

private def matrixRelation {M : Type*} [Structure L[E] M] (φ : Semisentence L[E] 2) (x y : M) : Prop :=
  Semiformula.Evalbm M ![x,y] φ

private instance matrixRelation_defined {M : Type*} [Structure L[E] M] (φ : Semisentence L[E] 2) :
    L[E]-relation[M] (matrixRelation φ) via φ := by
  refine ⟨fun e ↦ ?_⟩
  change Semiformula.Evalbm M e φ ↔ Semiformula.Evalbm M ![e 0,e 1] φ
  exact (congrArg (fun v ↦ Semiformula.Evalbm M v φ) (show e = ![e 0,e 1] from Matrix.fun_eq_vec_two)).to_iff

theorem expandedZF_proves_collection (φ : Semisentence L[E] 2) :
    (expandedSetZFAxioms E).toTheory ⊢ expandedCollectionSentence φ := by
  apply expandedSetZF_provable_of_models.{0} E
  intro M _ _ s _ _ _ _ hred
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  simp [expandedCollectionSentence,models_iff]
  intro A
  obtain ⟨γ,_,h⟩ := expandedSetZF_collection_rank_bound hred (matrixRelation φ)
    (matrixRelation_defined φ).to_definable A
  exact ⟨cumulativeHierarchy γ,fun x hx y hy ↦ h x hx ⟨y,hy⟩⟩

theorem expandedZF_proves_constructibleCollection (φ : Semisentence L[E] 2) :
    (expandedSetZFAxioms E).toTheory ⊢ expandedConstructibleCollectionSentence φ := by
  apply expandedSetZF_provable_of_models.{0} E
  intro M _ _ s _ _ _ _ hred
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  letI : L[E]-predicate[M] IsConstructible via (isConstructibleFormula.lMap (Language.toSetWithRelations E)) :=
    ⟨fun e ↦ (Semiformula.eval_lMap.trans (by rw [hred]; exact eval_isConstructibleFormula e Empty.elim))⟩
  letI : Defined (fun e : Fin 2 → M ↦ IsOrdinal (e 1) ∧ e 0 = constructibleHierarchy (e 1))
      (constructibleHierarchyFormula.lMap (Language.toSetWithRelations E)) :=
    ⟨fun e ↦ (Semiformula.eval_lMap.trans (by rw [hred]; exact eval_constructibleHierarchyFormula e Empty.elim))⟩
  simp [expandedConstructibleCollectionSentence,models_iff]
  intro A
  obtain ⟨α,hα,h⟩ := expandedSetZF_constructible_witness_stage hred (matrixRelation φ)
    (matrixRelation_defined φ).to_definable A
  exact ⟨α,hα,fun x hx y hL hy ↦ h x hx ⟨y,hL,hy⟩⟩

/-- Actual native ZF proofs of both Collection and the constructible
witness bound for a supplied arbitrary-depth binary predicate. The body
has the two indicated arguments and no hidden free names. -/
theorem nativeZFProvable_schematic_witness_collection {V : Type*} [SetStructure V] [Nonempty V]
    [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] {p : V} (hp : IsInternalSetFormula (∅ : V) (2 : V) p) :
    let I := nativeSetPredicateExpansion hp
    let P : Semisentence (Language.setWithRelations (Language.SingleSetRelation 2)) 2 :=
      .rel (Language.singleSetRelationSymbol 2) ![#0,#1]
    InternalSetZFProvable (I.value (expandedCollectionSentence P : SyntacticFormula _)) ∧
      InternalSetZFProvable (I.value (expandedConstructibleCollectionSentence P : SyntacticFormula _)) :=
  ⟨expandedSinglePredicateZF_replay hp (expandedZF_proves_collection _),
    expandedSinglePredicateZF_replay hp (expandedZF_proves_constructibleCollection _)⟩

end LO.FirstOrder.SetTheory
