module

public import Foundation.FirstOrder.SetTheory.InternalSetSchematicPredicateComposition
public import Foundation.FirstOrder.SetTheory.InternalSetSchematicProofIteration

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]
variable {r n : ℕ}
local notation "S[" r "]" => Language.setWithRelations (Language.SingleSetRelation r)

theorem schematicPredicateStep_compose (F : Semisentence S[r] r) (H : Semisentence S[r] n)
    {p : V} (hp : IsInternalSetFormula (∅ : V) (r : V) p) :
    schematicPredicateStep (replaceFreshRelation F H) p = schematicPredicateStep H (schematicPredicateStep F p) := by
  rw [schematicPredicateStep_eq (replaceFreshRelation F H) hp,schematicPredicateStep_eq F hp,
    schematicPredicateStep_eq H ((nativeSetPredicateExpansion hp).value_semisentence_formula F)]
  exact nativeSetPredicateExpansion_value_replaceFreshRelation_semisentence hp F H

/-- Promote two fixed schematic derivations to a single object-theoretic
theorem giving a native proof for every row of a native ω-iteration. Neither
the seed parameter nor the number of iterations is bounded externally. -/
theorem zf_proves_schematicProgramInvariantSentence
    (seed step : Semisentence S[r] r) (test : Sentence S[r])
    (hbase : (expandedSetZFAxioms (Language.SingleSetRelation r)).toTheory ⊢ replaceFreshRelation seed test)
    (hstep : (expandedSetZFAxioms (Language.SingleSetRelation r)).toTheory ⊢ test ➝ replaceFreshRelation step test) :
    𝗭𝗙 ⊢ schematicProgramInvariantSentence seed step test := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  apply (models_schematicProgramInvariantSentence ..).mpr
  intro p hp
  apply provable_along_schematicPredicateIteration step test (schematicPredicateStep_typed seed hp)
  · rw [← schematicPredicateStep_compose seed test hp,schematicPredicateStep_eq _ hp]
    exact expandedSinglePredicateZF_replay hp hbase
  · intro x hx
    rw [← schematicPredicateStep_compose step test hx,schematicPredicateStep_eq test hx,
      schematicPredicateStep_eq (replaceFreshRelation step test) hx,
      ← NativeSetRelationAssignment.value_sentence_imp]
    exact expandedSinglePredicateZF_replay hx hstep

/-- A schematic consequence of the invariant is itself provable at every
native iteration index. This avoids rerunning the induction when extracting
different consequences (for example truth clauses and schema witnesses). -/
theorem zf_proves_schematicProgramInvariant_consequence
    (seed step : Semisentence S[r] r) {test out : Sentence S[r]}
    (hInv : 𝗭𝗙 ⊢ schematicProgramInvariantSentence seed step test)
    (hout : (expandedSetZFAxioms (Language.SingleSetRelation r)).toTheory ⊢ test ➝ out) :
    𝗭𝗙 ⊢ schematicProgramInvariantSentence seed step out := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  have h := (models_schematicProgramInvariantSentence ..).mp
    (models_of_provable (inferInstanceAs (M ⊧ₘ* 𝗭𝗙)) hInv)
  apply (models_schematicProgramInvariantSentence ..).mpr
  intro p hp k hk
  have ht := schematicPredicateIteration_typed step (schematicPredicateStep_typed seed hp) k hk
  have himp := expandedSinglePredicateZF_replay ht hout
  rw [NativeSetRelationAssignment.value_sentence_imp] at himp
  rw [schematicPredicateStep_eq _ ht]
  exact himp.modusPonens (schematicPredicateStep_eq _ ht ▸ h p hp k hk)

end LO.FirstOrder.SetTheory
