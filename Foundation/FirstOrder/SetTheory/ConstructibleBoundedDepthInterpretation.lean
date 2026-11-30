module

public import Foundation.FirstOrder.SetTheory.ConstructibleReindexedSchemaProofs
public import Foundation.FirstOrder.SetTheory.InternalSetLogicalDepthSkeleton

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A native schema axiom, with only the depth of its body bounded. In
particular the names, least free bound and length of the universal closure
may be nonstandard even for depth zero. -/
def IsInternalSetDepthBoundedInstance {n : ℕ} (a : InternalSetFormulaTemplate n 0)
    (d : ℕ) (q : V) : Prop :=
  ∃ p, IsInternalSetFormula (ω : V) (n : V) p ∧ InternalSetLogicalDepthLE d p ∧
    IsInternalSetUnivClosure q (a.nativeValue p)

def IsInternalSetDepthBoundedInstance.dfn {n : ℕ} (a : InternalSetFormulaTemplate n 0)
    (d : ℕ) : Semisentence ℒₛₑₜ 1 := f“q.
  ∃ p m, !IsInternalSetFormula.dfn (!isω) (!((SetCodeExpr.nat n).name)) p ∧
    !(InternalSetLogicalDepthLE.dfn d) p ∧ !(a.dfn) m p ∧ !IsInternalSetUnivClosure.dfn q m”

instance IsInternalSetDepthBoundedInstance.defined {n : ℕ} (a : InternalSetFormulaTemplate n 0)
    (d : ℕ) : ℒₛₑₜ-predicate[V] (IsInternalSetDepthBoundedInstance a d)
    via (IsInternalSetDepthBoundedInstance.dfn a d) :=
  ⟨fun v ↦ by simp [IsInternalSetDepthBoundedInstance.dfn,IsInternalSetDepthBoundedInstance]⟩

theorem InternalSetLogicalDepthLE.hasExternalSetFormulaShape {d n : ℕ} {p : V}
    (hd : InternalSetLogicalDepthLE d p) (hp : IsInternalSetFormula (ω : V) (n : V) p) :
    HasExternalSetFormulaShape n p := by
  obtain ⟨c,hc,φ,h⟩ := hd.exists_quoteFormulaWithNames hp
  exact ⟨φ,c,hc,h⟩

/-- A fixed first-order sentence for each standard depth. Both universal
quantifiers range over the full universe of the model, not over Lean codes. -/
def constructibleBoundedDepthSchemaTranslations (d : ℕ) : Sentence ℒₛₑₜ :=
  constructibleAxiomTranslationSentence (IsInternalSetDepthBoundedInstance.dfn separationTemplate d) ⋏
    constructibleAxiomTranslationSentence (IsInternalSetDepthBoundedInstance.dfn replacementTemplate d)

theorem zf_proves_constructibleBoundedDepthSchemaTranslations (d : ℕ) :
    𝗭𝗙 ⊢ constructibleBoundedDepthSchemaTranslations d := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  simp only [constructibleBoundedDepthSchemaTranslations,Semantics.And.models_and,
    models_constructibleAxiomTranslationSentence,Defined.eval_iff,Matrix.cons_val_zero]
  constructor
  · rintro q ⟨p,hp,hd,hq⟩
    exact (hd.hasExternalSetFormulaShape hp).separation_interpreted hq
  · rintro q ⟨p,hp,hd,hq⟩
    exact (hd.hasExternalSetFormulaShape hp).replacement_interpreted hq

/-- All fragments obtained by bounding the logical depth of both schema
bodies, or by further restricting the recognized axioms. -/
def constructibleBoundedDepthFragmentConsistency (d : ℕ) : Sentence ℒₛₑₜ := f“
  ∀ T, (∀ q ∈ T, !IsInternalSetFixedZFCAxiom.dfn q ∨
    !(IsInternalSetDepthBoundedInstance.dfn separationTemplate d) q ∨
    !(IsInternalSetDepthBoundedInstance.dfn replacementTemplate d) q) →
    !setZFConsistency → !InternalSetTaitConsistent.dfn T”

theorem zf_proves_constructibleBoundedDepthFragmentConsistency (d : ℕ) :
    𝗭𝗙 ⊢ constructibleBoundedDepthFragmentConsistency d := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  simp [constructibleBoundedDepthFragmentConsistency,models_iff]
  intro T hT hCon
  replace hCon := (models_setZFConsistency_iff (V := M)).mp hCon
  apply hCon.of_relativization (isInternalSetFormula_quoteSetSemisentence (∅ : M) isConstructibleFormula)
    internalSetZFProvable_constructibleGuard_nonempty
  intro q hq _
  rcases hT q hq with hf | ⟨p,hp,hd,hc⟩ | ⟨p,hp,hd,hc⟩
  · exact hf.provable_constructibleRelativization
  · exact (hd.hasExternalSetFormulaShape hp).separation_interpreted hc
  · exact (hd.hasExternalSetFormulaShape hp).replacement_interpreted hc

end LO.FirstOrder.SetTheory
