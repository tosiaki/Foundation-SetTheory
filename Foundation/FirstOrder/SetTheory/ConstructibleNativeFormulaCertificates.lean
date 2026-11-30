module

public import Foundation.FirstOrder.SetTheory.ConstructibleExactNativeRankMarker
public import Foundation.FirstOrder.SetTheory.ConstructibleNativeRankIteration
public import Foundation.FirstOrder.SetTheory.InternalSetRankGuardReplay

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- One canonical row, with no choices and no external bound on the
input formula's depth or its finite free-name labels. -/
noncomputable def constructibleTruthRow (k : V) : V :=
  value (schematicPredicateIteration constructibleRankTaggedStep
    (schematicPredicateStep constructibleRankTaggedSeed (internalSetFalsum : V))) k

def constructibleTruthRow.dfn : Semisentence ℒₛₑₜ 2 :=
  f“R k. !value.dfn R (!(schematicPredicateIteration.dfn constructibleRankTaggedStep)
    (!(schematicPredicateStep.dfn constructibleRankTaggedSeed) (!internalSetFalsum.dfn))) k”

instance constructibleTruthRow.defined :
    ℒₛₑₜ-function₁[V] constructibleTruthRow via constructibleTruthRow.dfn :=
  ⟨fun e ↦ by simp [constructibleTruthRow.dfn,constructibleTruthRow]⟩

theorem constructibleTruthRow_typed {k : V} (hk : k ∈ (ω : V)) :
    IsInternalSetFormula (∅ : V) (4 : V) (constructibleTruthRow k) :=
  schematicPredicateIteration_typed _ (schematicPredicateStep_typed constructibleRankTaggedSeed
    (isInternalSetFormula_falsum_iff.mpr (ofNat_mem_ω 4))) k hk

theorem constructibleTruthRow_exact {k : V} (hk : k ∈ (ω : V)) :
    HasRankMarkerCertificate (constructibleTruthRow k) k :=
  constructibleRankMarkerIteration_exact (isInternalSetFormula_falsum_iff.mpr (ofNat_mem_ω 4)) k hk

/-- The same rank certificate suffices for all descendants of the input;
the chosen ordinal is one more than the actual set rank of the code. -/
theorem IsInternalSetFormula.constructibleTruthRow_certificates {n p : V}
    (hp : IsInternalSetFormula (ω : V) n p) :
    let k := succ (rank p)
    let R := constructibleTruthRow k
    k ∈ (ω : V) ∧ rank p ∈ k ∧ HasRankMarkerCertificate R k ∧
    InternalSetZFProvable (schematicPredicateStep constructibleRankTaggedGood R) ∧
    InternalSetZFProvable (schematicPredicateStep constructibleRankTaggedSchemas R) := by
  intro k R
  have hk : k ∈ (ω : V) := ω_succ_closed (rank_mem_omega_of_mem_cumulativeHierarchy_omega
    hp.codeTree.mem_cumulativeHierarchy_omega)
  exact ⟨hk,mem_succ_self _,constructibleTruthRow_exact hk,
    nativeZFProvable_constructibleRankIteration_certificates hk⟩

def constructibleNativeFormulaCertificatesSentence : Sentence ℒₛₑₜ :=
  f“∀ n p, !IsInternalSetFormula.dfn (!isω) n p →
    ∃ k R, !succ.dfn k (!rank.dfn p) ∧ !constructibleTruthRow.dfn R k ∧ k ∈ !isω ∧
      !rankTaggedBelow p k ∧ !rankMarkerCertificateFormula R k ∧
      !InternalSetZFProvable.dfn (!(schematicPredicateStep.dfn constructibleRankTaggedGood) R) ∧
      !InternalSetZFProvable.dfn (!(schematicPredicateStep.dfn constructibleRankTaggedSchemas) R)”

/-- A single sentence of ZF, not a family ranging over external formulas. -/
theorem zf_proves_constructibleNativeFormulaCertificates : 𝗭𝗙 ⊢ constructibleNativeFormulaCertificatesSentence := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  simp [constructibleNativeFormulaCertificatesSentence,models_iff,rankTaggedBelow]
  intro n p hp
  have h := hp.constructibleTruthRow_certificates
  exact ⟨h.1,h.2.2⟩

end LO.FirstOrder.SetTheory
