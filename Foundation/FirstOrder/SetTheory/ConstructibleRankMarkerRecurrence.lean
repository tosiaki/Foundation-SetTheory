module

public import Foundation.FirstOrder.SetTheory.InternalSetMixedPredicateComposition
public import Foundation.FirstOrder.SetTheory.ConstructibleRankTaggedMarkerIteration

@[expose] public section
namespace LO.FirstOrder.SetTheory
local notation "Lₘ" => Language.setWithRelations RankMarkerSlots
local notation "S₄" => Language.setWithRelations (Language.SingleSetRelation 4)
local notation "ι₄" => Language.toSetWithRelations (Language.SingleSetRelation 4)

def rankMarkerTemplates (prev next : Semisentence S₄ 2) (name : Semisentence S₄ 1) :
    {k : ℕ} → RankMarkerSlots k → Semisentence S₄ k
  | _, .inl (.inl h) => h.down ▸ prev
  | _, .inl (.inr h) => h.down ▸ next
  | _, .inr h => h.down ▸ name

def rankMarkerStepTemplates : {k : ℕ} → RankMarkerSlots k → Semisentence S₄ k := rankMarkerTemplates rankTaggedRank
  (replaceFreshRelation constructibleRankTaggedStep rankTaggedRank) (isEmpty.lMap ι₄)

def rankMarkerBaseTemplates : {k : ℕ} → RankMarkerSlots k → Semisentence S₄ k := rankMarkerTemplates
  (replaceFreshRelation constructibleRankTaggedSeed rankTaggedRank) rankTaggedRank (isEmpty.lMap ι₄)

def rankMarkerStepSlot {n : ℕ} : RankMarkerSlots n → Prop
  | .inl _ => True
  | .inr _ => False

def rankMarkerBaseSlot {n : ℕ} : RankMarkerSlots n → Prop
  | .inl (.inr _) => False
  | _ => True

private def markerTemplateStructure {M : Type*} (s : Structure S₄ M) (prev next : Semisentence S₄ 2)
    (name : Semisentence S₄ 1) : Structure Lₘ M :=
  mixedRelationStructure s (fun j e ↦ Semiformula.Eval s e Empty.elim (rankMarkerTemplates prev next name j))

section Slots
variable {M : Type*} (s : Structure S₄ M) (prev next : Semisentence S₄ 2) (name : Semisentence S₄ 1)
local notation "t" => markerTemplateStructure s prev next name
private theorem markerTemplatePrevious :
    @Defined Lₘ M t 2 (fun e ↦ Semiformula.Eval s e Empty.elim prev) rankMarkerPrevious := by
  letI : Structure Lₘ M := t
  refine ⟨fun e ↦ ?_⟩
  simp only [rankMarkerPrevious,Semiformula.eval_rel₂,Semiterm.val_bvar]
  exact (congrArg (fun v ↦ Semiformula.Eval s v Empty.elim prev) (Matrix.fun_eq_vec_two (v := e)).symm).to_iff
private theorem markerTemplateFollowing :
    @Defined Lₘ M t 2 (fun e ↦ Semiformula.Eval s e Empty.elim next) rankMarkerFollowing := by
  letI : Structure Lₘ M := t
  refine ⟨fun e ↦ ?_⟩
  simp only [rankMarkerFollowing,Semiformula.eval_rel₂,Semiterm.val_bvar]
  exact (congrArg (fun v ↦ Semiformula.Eval s v Empty.elim next) (Matrix.fun_eq_vec_two (v := e)).symm).to_iff
private theorem markerTemplateNumeral :
    @Defined Lₘ M t 1 (fun e ↦ Semiformula.Eval s e Empty.elim name) rankMarkerNumeral := by
  letI : Structure Lₘ M := t
  refine ⟨fun e ↦ ?_⟩
  simp only [rankMarkerNumeral,Semiformula.eval_rel₁,Semiterm.val_bvar]
  exact (congrArg (fun v ↦ Semiformula.Eval s v Empty.elim name) (Matrix.fun_eq_vec_one (v := e)).symm).to_iff
end Slots

/-- The actual previous and next predicates satisfy the mixed marker
recursion. Its unary numeral slot is absent, not assumed constructible. -/
theorem expandedZF_proves_rankMarkerStepTemplates :
    (expandedSetZFAxioms (Language.SingleSetRelation 4)).toTheory ⊢ replaceSetRelations rankMarkerStepTemplates rankMarkerRecursion := by
  apply expandedSetZF_provable_of_models.{0} _
  intro M _ _ s _ _ _ _ hr
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  let a := rankTaggedRank
  let b := replaceFreshRelation constructibleRankTaggedStep rankTaggedRank
  let z := isEmpty.lMap ι₄
  letI t := markerTemplateStructure s a b z
  have ht : t.lMap (Language.toSetWithRelations RankMarkerSlots) = standardStructure M := hr
  letI := markerTemplatePrevious s a b z
  letI := markerTemplateFollowing s a b z
  rw [models_iff,eval_replaceSetRelations]
  change Semiformula.Eval t ![] Empty.elim rankMarkerRecursion
  letI := rankTaggedRank_defined s hr
  letI := rankTaggedRank_replace_defined s hr constructibleRankTaggedStep
  simp [rankMarkerRecursion,Semiformula.eval_lMap,ht,a,b,eval_constructibleRankTaggedStep s hr]

theorem expandedZF_proves_rankMarkerBaseTemplates :
    (expandedSetZFAxioms (Language.SingleSetRelation 4)).toTheory ⊢ replaceSetRelations rankMarkerBaseTemplates
      (rankMarkerAgree rankMarkerPrevious rankMarkerNumeral) := by
  apply expandedSetZF_provable_of_models.{0} _
  intro M _ _ s _ _ _ _ hr
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  let a := replaceFreshRelation constructibleRankTaggedSeed rankTaggedRank
  let b := rankTaggedRank
  let z := isEmpty.lMap ι₄
  letI t := markerTemplateStructure s a b z
  letI := markerTemplatePrevious s a b z
  letI := markerTemplateNumeral s a b z
  letI := rankTaggedRank_replace_defined s hr constructibleRankTaggedSeed
  rw [models_iff,eval_replaceSetRelations]
  change Semiformula.Eval t ![] Empty.elim (rankMarkerAgree rankMarkerPrevious rankMarkerNumeral)
  simp [rankMarkerAgree,a,z,Semiformula.eval_lMap,hr,eval_constructibleRankTaggedSeed s hr,isEmpty_iff_eq_empty,zero_def]

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem schematicPredicateStep_emptyName {p : V} (hp : IsInternalSetFormula (∅ : V) (4 : V) p) :
    schematicPredicateStep (isEmpty.lMap ι₄) p = internalSetCodeName (0 : V) := by
  rw [schematicPredicateStep_eq _ hp,zero_def,internalSetCodeName_empty,internalSetEmptyName_quote]
  change (nativeSetPredicateExpansion hp).value (Rewriting.emb (isEmpty.lMap ι₄) : SyntacticSemiformula S₄ 1) = _
  rw [← Semiformula.lMap_emb]
  change (nativeSetExpansion (fun {_} (_ : Language.SingleSetRelation 4 _) ↦ p) (fun i ↦ i.down ▸ hp)).value _ = _
  rw [nativeSetExpansion_value_lMap]
  rfl

/-- Native ZF proof of the missing recursion premise for the actual rows.
No interpretation of the independent numeral slot is required. -/
theorem nativeRankMarkerRecursion_of_step {p name : V}
    (hp : IsInternalSetFormula (∅ : V) (4 : V) p) (hn : IsInternalSetFormula (∅ : V) (1 : V) name) :
    let prev := schematicPredicateStep rankTaggedRank p
    let next := schematicPredicateStep rankTaggedRank (schematicPredicateStep constructibleRankTaggedStep p)
    let I := nativeSetExpansion (rankMarkerBodies prev next name) (rankMarkerBodies_typed
      (schematicPredicateStep_typed _ hp) (schematicPredicateStep_typed _ (schematicPredicateStep_typed _ hp)) hn)
    InternalSetZFProvable (I.value (rankMarkerRecursion : SyntacticFormula Lₘ)) := by
  intro prev next I
  have h := expandedSinglePredicateZF_replay hp expandedZF_proves_rankMarkerStepTemplates
  apply Eq.mp (congrArg InternalSetZFProvable ?_) h
  apply nativeSetPredicateExpansion_value_replaceSetRelations hp rankMarkerStepTemplates rankMarkerStepSlot
  · intro k j hj
    rcases j with ((j|j)|j)
    · obtain ⟨rfl⟩ := j
      rfl
    · obtain ⟨rfl⟩ := j
      exact schematicPredicateStep_compose _ _ hp
    · exact hj.elim
  · repeat' constructor

/-- The seed row recognizes exactly the compiler's native name of zero.
The following-marker slot may already be any unrelated binary formula. -/
theorem nativeRankMarkerAgree_seed {p next : V}
    (hp : IsInternalSetFormula (∅ : V) (4 : V) p) (hq : IsInternalSetFormula (∅ : V) (2 : V) next) :
    let prev := schematicPredicateStep rankTaggedRank (schematicPredicateStep constructibleRankTaggedSeed p)
    let name := internalSetCodeName (0 : V)
    let I := nativeSetExpansion (rankMarkerBodies prev next name) (rankMarkerBodies_typed
      (schematicPredicateStep_typed _ (schematicPredicateStep_typed _ hp)) hq (internalSetCodeName_formula 0))
    InternalSetZFProvable (I.value (rankMarkerAgree rankMarkerPrevious rankMarkerNumeral : SyntacticFormula Lₘ)) := by
  intro prev name I
  have h := expandedSinglePredicateZF_replay hp expandedZF_proves_rankMarkerBaseTemplates
  apply Eq.mp (congrArg InternalSetZFProvable ?_) h
  apply nativeSetPredicateExpansion_value_replaceSetRelations hp rankMarkerBaseTemplates rankMarkerBaseSlot
  · intro k j hj
    rcases j with ((j|j)|j)
    · obtain ⟨rfl⟩ := j
      exact schematicPredicateStep_compose _ _ hp
    · exact hj.elim
    · obtain ⟨rfl⟩ := j
      exact schematicPredicateStep_emptyName hp
  · repeat' constructor

end LO.FirstOrder.SetTheory
