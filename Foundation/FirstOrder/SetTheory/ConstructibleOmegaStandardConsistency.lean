module

public import Foundation.FirstOrder.SetTheory.ConstructibleBoundedDepthInterpretation
public import Foundation.FirstOrder.SetTheory.InternalSetLogicalDepthRank

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Standardness here is an external hypothesis about the ambient model;
it is not an axiom or a sentence asserted to be provable in ZF. -/
theorem IsInternalSetFormula.hasExternalSetFormulaShape_of_omegaStandard {n : ℕ} {p : V}
    (hp : IsInternalSetFormula (ω : V) (n : V) p)
    (hStd : ∀ k ∈ (ω : V), ∃ d : ℕ, k = (d : V)) : HasExternalSetFormulaShape n p := by
  obtain ⟨d,hd⟩ := hp.exists_standardLogicalDepth_of_omegaStandard omega_subset_cumulativeHierarchy_omega hStd
  exact hd.hasExternalSetFormulaShape hp

/-- Both uniform schema translations hold in any ω-standard model of ZF. -/
theorem models_constructibleSchemaTranslations_of_omegaStandard
    (hStd : ∀ k ∈ (ω : V), ∃ d : ℕ, k = (d : V)) : V ⊧ₘ constructibleSchemaTranslations := by
  apply models_constructibleSchemaTranslations_iff.mpr
  intro q hq
  rcases mem_internalSetZFCAxioms.mp hq with hf | ⟨p,hp,hc⟩ | ⟨p,hp,hc⟩
  · exact hf.provable_constructibleRelativization
  · exact (IsInternalSetFormula.hasExternalSetFormulaShape_of_omegaStandard (n := 1) hp hStd).separation_interpreted hc
  · exact (IsInternalSetFormula.hasExternalSetFormulaShape_of_omegaStandard (n := 2) hp hStd).replacement_interpreted hc

/-- The internal consistency implication holds semantically under the
external ω-standardness hypothesis. -/
theorem models_choiceConsistencyImplication_of_omegaStandard
    (hStd : ∀ k ∈ (ω : V), ∃ d : ℕ, k = (d : V)) :
    V ⊧ₘ (setZFConsistency ➝ setZFCConsistency) := by
  apply Semantics.Imp.models_imply.mpr
  intro hCon
  exact models_setZFCConsistency_iff.mpr ((models_setZFConsistency_iff.mp hCon).of_relativization
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) isConstructibleFormula)
    internalSetZFProvable_constructibleGuard_nonempty (fun p hp _ ↦
      models_constructibleSchemaTranslations_iff.mp (models_constructibleSchemaTranslations_of_omegaStandard hStd) p hp))

/-- One and the same body fails every standard logical-depth bound. Its
set-theoretic rank is a model-natural strictly above every numeral. -/
def HasNonstandardSetFormulaDepth (p : V) : Prop :=
  (∀ d : ℕ, ¬ InternalSetLogicalDepthLE d p) ∧ rank p ∈ (ω : V) ∧
    ∀ d : ℕ, (d : V) ∈ rank p

theorem IsInternalSetFormula.nonstandardDepth_of_noExternalShape {n : ℕ} {p : V}
    (hp : IsInternalSetFormula (ω : V) (n : V) p)
    (hs : ¬ HasExternalSetFormulaShape n p) : HasNonstandardSetFormulaDepth p := by
  have hdeep (d : ℕ) : ¬ InternalSetLogicalDepthLE d p := fun h ↦ hs (h.hasExternalSetFormulaShape hp)
  have hRank := (mem_cumulativeHierarchy_iff_rank_lt IsOrdinal.ω).mp hp.mem_cumulativeHierarchy_omega
  refine ⟨hdeep,hRank,fun d ↦ ?_⟩
  rcases IsOrdinal.ω.trichotomy (d : V) (ofNat_mem_ω d) (rank p) hRank with h | h | h
  · exact h
  · exact (hdeep (d+1) (hp.logicalDepthLE_of_rank_lt (by rw [num_succ_def,← h]; exact mem_succ_self _))).elim
  · exact (hdeep d (hp.logicalDepthLE_of_rank_lt h)).elim

/-- An obstruction would be a particular schema occurrence in the given
proof, not a different body or derivation for each standard bound. -/
theorem exists_nonstandard_depth_schema_on_refutation {d : V}
    (hd : IsInternalSetTaitDerivation (internalSetZFCAxioms : V) d)
    (he : (∅ : V) ∈ range d) (hc : InternalSetTaitConsistent (internalSetZFAxioms : V)) :
    ∃ Γ ∈ range d, ∃ q ∈ Γ,
      (∃ p, IsInternalSetFormula (ω : V) (1 : V) p ∧
        IsInternalSetUnivClosure q (internalSetSeparationMatrix p) ∧ HasNonstandardSetFormulaDepth p) ∨
      (∃ p, IsInternalSetFormula (ω : V) (2 : V) p ∧
        IsInternalSetUnivClosure q (internalSetReplacementMatrix p) ∧ HasNonstandardSetFormulaDepth p) := by
  obtain ⟨Γ,hΓ,q,hq,hs⟩ := exists_nonstandard_shape_schema_on_refutation hd he hc
  refine ⟨Γ,hΓ,q,hq,?_⟩
  rcases hs with ⟨p,hp,hcl,hbad⟩ | ⟨p,hp,hcl,hbad⟩
  · exact .inl ⟨p,hp,hcl,IsInternalSetFormula.nonstandardDepth_of_noExternalShape hp hbad⟩
  · exact .inr ⟨p,hp,hcl,IsInternalSetFormula.nonstandardDepth_of_noExternalShape hp hbad⟩

end LO.FirstOrder.SetTheory
