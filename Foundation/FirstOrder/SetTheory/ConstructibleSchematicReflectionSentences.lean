module

public import Foundation.FirstOrder.SetTheory.InternalSetSchematicReplaySentence
public import Foundation.FirstOrder.SetTheory.ConstructibleSchematicWitnessClosure

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- The interpreted predicate is an open binary formula: only its two arguments
are available. The predicate code itself is quantified in the replay sentence. -/
def schematicWitnessRelation : Semisentence (Language.setWithRelations (Language.SingleSetRelation 2)) 2 :=
  .rel (Language.singleSetRelationSymbol 2) ![#0,#1]

/-- ZF proves that every native binary predicate has a native proof of its
Collection instance, even when the model's formula depth is nonstandard. -/
theorem zf_proves_schematicWitnessCollection :
    𝗭𝗙 ⊢ schematicZFReplaySentence (expandedCollectionSentence schematicWitnessRelation) :=
  zf_proves_schematicZFReplaySentence (expandedZF_proves_collection _)

/-- Without choosing individual witnesses, there is a uniform proof that one
constructible stage collects the constructible witnesses for a set of inputs. -/
theorem zf_proves_schematicConstructibleWitnessCollection :
    𝗭𝗙 ⊢ schematicZFReplaySentence (expandedConstructibleCollectionSentence schematicWitnessRelation) :=
  zf_proves_schematicZFReplaySentence (expandedZF_proves_constructibleCollection _)

/-- The resulting stage may instead be taken arbitrarily high, limit indexed,
and closed under constructible witnesses for its own inputs. This is a
syntactic schema theorem, not a truth predicate for the class L. -/
theorem zf_proves_schematicConstructibleWitnessClosure :
    𝗭𝗙 ⊢ schematicZFReplaySentence (expandedConstructibleWitnessClosureSentence schematicWitnessRelation) :=
  zf_proves_schematicZFReplaySentence (expandedZF_proves_constructibleWitnessClosure _)

end LO.FirstOrder.SetTheory
