module

public import Foundation.FirstOrder.SetTheory.ConstructibleRankTaggedTarskiReplay
public import Foundation.FirstOrder.SetTheory.ConstructibleRankTaggedSchemas
public import Foundation.FirstOrder.SetTheory.InternalSetSchematicProgramInvariant

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- At every index of its own ω, ZF can produce a native proof that the
constructible truth approximation is coherent below its marked ordinal.
The rank and truth slots are advanced by the same syntactic iteration. -/
theorem zf_proves_constructibleNativeRankIteration :
    𝗭𝗙 ⊢ schematicProgramInvariantSentence constructibleRankTaggedSeed
      constructibleRankTaggedStep constructibleRankTaggedGood :=
  zf_proves_schematicProgramInvariantSentence _ _ _
    expandedZF_proves_constructibleRankTaggedBase expandedZF_proves_constructibleRankTaggedAdvance

/-- At every native iteration index there is a ZF proof of the joint
Separation and partial Replacement conclusions through the marked rank,
for every admissible tuple of constructible parameters. -/
theorem zf_proves_constructibleNativeRankSchemaIteration :
    𝗭𝗙 ⊢ schematicProgramInvariantSentence constructibleRankTaggedSeed
      constructibleRankTaggedStep constructibleRankTaggedSchemas :=
  zf_proves_schematicProgramInvariant_consequence _ _
    zf_proves_constructibleNativeRankIteration expandedZF_proves_constructibleRankTaggedSchemas

/-- Each of the eight guarded Tarski rules is unconditionally available
as a native proof at every internal round of the very same program. -/
theorem zf_proves_constructibleNativeClauseIteration (node : SetSatisfactionNode) :
    𝗭𝗙 ⊢ schematicProgramInvariantSentence constructibleRankTaggedSeed
      constructibleRankTaggedStep node.rankTaggedClause :=
  zf_proves_schematicProgramInvariant_consequence _ _
    zf_proves_constructibleNativeRankIteration node.expandedZF_proves_rankTaggedClause

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Extract the actual internally provable schema sentence from the program
at a specified native index. No standardness hypothesis on that index. -/
theorem nativeZFProvable_constructibleRankSchemaIteration {p k : V}
    (hp : IsInternalSetFormula (∅ : V) (4 : V) p) (hk : k ∈ (ω : V)) :
    InternalSetZFProvable (schematicPredicateStep constructibleRankTaggedSchemas (value
      (schematicPredicateIteration constructibleRankTaggedStep
        (schematicPredicateStep constructibleRankTaggedSeed p)) k)) :=
  ((models_schematicProgramInvariantSentence ..).mp
    (models_of_provable (inferInstanceAs (V ⊧ₘ* 𝗭𝗙))
      zf_proves_constructibleNativeRankSchemaIteration)) p hp k hk

/-- The seed is a pure set-language template; falsum supplies a canonical
input. Both certificates below apply to literally the same native predicate. -/
theorem nativeZFProvable_constructibleRankIteration_certificates {k : V} (hk : k ∈ (ω : V)) :
    let P := value (schematicPredicateIteration constructibleRankTaggedStep
      (schematicPredicateStep constructibleRankTaggedSeed (internalSetFalsum : V))) k
    InternalSetZFProvable (schematicPredicateStep constructibleRankTaggedGood P) ∧
    InternalSetZFProvable (schematicPredicateStep constructibleRankTaggedSchemas P) := by
  have hp : IsInternalSetFormula (∅ : V) (4 : V) internalSetFalsum :=
    isInternalSetFormula_falsum_iff.mpr (ofNat_mem_ω 4)
  exact ⟨((models_schematicProgramInvariantSentence ..).mp
    (models_of_provable (inferInstanceAs (V ⊧ₘ* 𝗭𝗙)) zf_proves_constructibleNativeRankIteration))
      _ hp k hk, nativeZFProvable_constructibleRankSchemaIteration hp hk⟩

end LO.FirstOrder.SetTheory
