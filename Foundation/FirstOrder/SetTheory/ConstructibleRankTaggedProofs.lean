module

public import Foundation.FirstOrder.SetTheory.ConstructibleRankTaggedTruth
public import Foundation.FirstOrder.SetTheory.InternalSetSchematicPredicateComposition

@[expose] public section
namespace LO.FirstOrder.SetTheory

local notation "S₄" => Language.setWithRelations (Language.SingleSetRelation 4)
local notation "ι" => Language.toSetWithRelations (Language.SingleSetRelation 4)

theorem eval_replaceRankTaggedGood {M : Type*} [SetStructure M] [Nonempty M]
    [M ⊧ₘ* 𝗭] [M ⊧ₘ* 𝗭𝗙] (s : Structure S₄ M) (hr : s.lMap ι = standardStructure M)
    (body : Semisentence S₄ 4) :
    Semiformula.Eval s ![] Empty.elim (replaceFreshRelation body constructibleRankTaggedGood) ↔
      NativeRankTaggedGood (fun e ↦ Semiformula.Eval s e Empty.elim body) := by
  rw [eval_replaceFreshRelation]
  exact eval_constructibleRankTaggedGood _ ((freshRelationStructure_reduct s _).trans hr)

/-- Both sides use exactly the same GOOD template. On the right its
fresh symbol has been capture-avoidantly replaced by the step template. -/
theorem expandedZF_proves_constructibleRankTaggedAdvance :
    (expandedSetZFAxioms (Language.SingleSetRelation 4)).toTheory ⊢
      constructibleRankTaggedGood ➝ replaceFreshRelation constructibleRankTaggedStep constructibleRankTaggedGood := by
  apply expandedSetZF_provable_of_models.{0} _
  intro M _ _ s _ _ _ _ hr
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  simp [models_iff,eval_constructibleRankTaggedGood s hr,eval_replaceRankTaggedGood s hr]
  rw [show (fun e ↦ Semiformula.Eval s e Empty.elim constructibleRankTaggedStep) =
    nativeRankTaggedStep (s.rel (Language.singleSetRelationSymbol 4)) from
    funext fun e ↦ propext (eval_constructibleRankTaggedStep s hr e)]
  exact NativeRankTaggedGood.step

/-- No assumption on the interpretation of the additional symbol is
needed to start the program; its seed is pure. -/
theorem expandedZF_proves_constructibleRankTaggedBase :
    (expandedSetZFAxioms (Language.SingleSetRelation 4)).toTheory ⊢
      replaceFreshRelation constructibleRankTaggedSeed constructibleRankTaggedGood := by
  apply expandedSetZF_provable_of_models.{0} _
  intro M _ _ s _ _ _ _ hr
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  rw [models_iff,eval_replaceRankTaggedGood s hr]
  rw [show (fun e ↦ Semiformula.Eval s e Empty.elim constructibleRankTaggedSeed) =
    (fun e : Fin 4 → M ↦ e 0 = 1 ∧ e 2 = 0) from
    funext fun e ↦ propext (eval_constructibleRankTaggedSeed s hr e)]
  exact nativeRankTaggedGood_seed

/-- Read the rank slot after *literal* template substitution, at arbitrary
arguments of the enclosing rule. -/
theorem rankTaggedRank_replace_defined {M : Type*} [SetStructure M] [Nonempty M] [M ⊧ₘ* 𝗭]
    (s : Structure S₄ M) (hr : s.lMap ι = standardStructure M) (body : Semisentence S₄ 4) :
    @Defined S₄ M s 2 (fun e ↦ Semiformula.Eval s ![1,e 0,e 1,e 1] Empty.elim body)
      (replaceFreshRelation body rankTaggedRank) := by
  refine ⟨fun e ↦ ?_⟩
  rw [eval_replaceFreshRelation]
  exact (rankTaggedRank_defined _ ((freshRelationStructure_reduct s _).trans hr)).iff e

def constructibleRankTaggedMarkerBase : Sentence S₄ :=
  let Z := isEmpty.lMap ι
  “∀ ε a, !(replaceFreshRelation constructibleRankTaggedSeed rankTaggedRank) ε a ↔ !Z a”

def constructibleRankTaggedMarkerAdvance : Sentence S₄ :=
  let S := succ.dfn.lMap ι
  “∀ ε b, !(replaceFreshRelation constructibleRankTaggedStep rankTaggedRank) ε b ↔
    ∃ a, !rankTaggedRank ε a ∧ !S b a”

/-- The seed marker is precisely zero, not merely some ordinal. -/
theorem expandedZF_proves_constructibleRankTaggedMarkerBase :
    (expandedSetZFAxioms (Language.SingleSetRelation 4)).toTheory ⊢ constructibleRankTaggedMarkerBase := by
  apply expandedSetZF_provable_of_models.{0} _
  intro M _ _ s _ _ _ _ hr
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  letI := rankTaggedRank_replace_defined s hr constructibleRankTaggedSeed
  simp [constructibleRankTaggedMarkerBase,models_iff,Semiformula.eval_lMap,hr,
    eval_constructibleRankTaggedSeed s hr,isEmpty_iff_eq_empty,zero_def]

/-- The new marker is precisely the successor of a previous marker.
No assumption of uniqueness or coherence is needed for this code law. -/
theorem expandedZF_proves_constructibleRankTaggedMarkerAdvance :
    (expandedSetZFAxioms (Language.SingleSetRelation 4)).toTheory ⊢ constructibleRankTaggedMarkerAdvance := by
  apply expandedSetZF_provable_of_models.{0} _
  intro M _ _ s _ _ _ _ hr
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  letI := rankTaggedRank_defined s hr
  letI := rankTaggedRank_replace_defined s hr constructibleRankTaggedStep
  simp [constructibleRankTaggedMarkerAdvance,models_iff,Semiformula.eval_lMap,hr,
    eval_constructibleRankTaggedStep s hr]

end LO.FirstOrder.SetTheory
