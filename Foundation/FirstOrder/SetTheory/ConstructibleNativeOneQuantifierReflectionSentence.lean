module

public import Foundation.FirstOrder.SetTheory.ConstructibleNativeOneQuantifierReflection
public import Foundation.FirstOrder.SetTheory.InternalSetBoundedGrammarDefinitions
public import Foundation.FirstOrder.SetTheory.InternalSetZFProofQuotation
public import Foundation.FirstOrder.SetTheory.LevyConstructibleHierarchy

@[expose] public section
namespace LO.FirstOrder.SetTheory

def internalSetIntrinsicPrepend.dfn : Semisentence ℒₛₑₜ 3 := f“q w v.
  q = !assignmentPrepend.dfn (!insert.dfn w (!range.dfn v)) (!domain.dfn v) w v”

/-- Agreement with truth for a single unbounded existential or universal
over a native bounded body. A and the tag data are object-language variables. -/
def ReflectsNativeBoundedQuantifiers.closedDfn : Semisentence ℒₛₑₜ 3 := f“A v p.
  (v ∈ !internalSetTruthAssignments.dfn A (!isEmpty) (!isEmpty) (!internalSetExs.dfn p) ↔
    ∃ w, !isConstructibleFormula w ∧ !InternalSetBoundedTruth.dfn (!isEmpty) (!isEmpty) (!internalSetIntrinsicPrepend.dfn w v) p) ∧
  (v ∈ !internalSetTruthAssignments.dfn A (!isEmpty) (!isEmpty) (!internalSetAll.dfn p) ↔
    ∀ w, !isConstructibleFormula w → !InternalSetBoundedTruth.dfn (!isEmpty) (!isEmpty) (!internalSetIntrinsicPrepend.dfn w v) p)”

/-- With no free names all parameters are supplied in the native finite
assignment. There is no formula domain bound or restriction to numerals. -/
def constructibleNativeOneQuantifierReflectionSentence : Sentence ℒₛₑₜ := f“
  ∀ β, !IsOrdinal.dfn β → ∃ δ A, !IsOrdinal.dfn δ ∧ δ ≠ !isEmpty ∧ (¬ ∃ γ, !succ.dfn δ γ) ∧
    β ∈ δ ∧ !constructibleHierarchyFormula A δ ∧
    ∀ n ∈ !isω, ∀ v ∈ !function.dfn A n, ∀ p, !IsInternalBoundedFormula.dfn (!isEmpty) (!succ.dfn n) p →
      !ReflectsNativeBoundedQuantifiers.closedDfn A v p”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

instance internalSetIntrinsicPrepend.defined :
    ℒₛₑₜ-function₂[V] internalSetIntrinsicPrepend via internalSetIntrinsicPrepend.dfn :=
  ⟨fun e ↦ by simp [internalSetIntrinsicPrepend.dfn,internalSetIntrinsicPrepend]⟩

private instance constructible.defined :
    ℒₛₑₜ-predicate[V] IsConstructible via isConstructibleFormula :=
  ⟨fun e ↦ eval_isConstructibleFormula e Empty.elim⟩

private instance stageValue.defined :
    Defined (fun e : Fin 2 → V ↦ IsOrdinal (e 1) ∧ e 0 = constructibleHierarchy (e 1))
      constructibleHierarchyFormula :=
  ⟨fun e ↦ eval_constructibleHierarchyFormula e Empty.elim⟩

instance ReflectsNativeBoundedQuantifiers.closedDefined :
    ℒₛₑₜ-relation₃[V] (fun A v p ↦ ReflectsNativeBoundedQuantifiers A ∅ ∅ v p)
      via ReflectsNativeBoundedQuantifiers.closedDfn :=
  ⟨fun e ↦ by simp [ReflectsNativeBoundedQuantifiers.closedDfn,ReflectsNativeBoundedQuantifiers,InternalSetEval]⟩

/-- ZF itself proves the simultaneous reflection sentence. This is not an
external list of assertions for standard formulas of individually fixed depth. -/
theorem zf_proves_constructibleNativeOneQuantifierReflectionSentence :
    𝗭𝗙 ⊢ constructibleNativeOneQuantifierReflectionSentence := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  simp [constructibleNativeOneQuantifierReflectionSentence,models_iff]
  intro β hβ
  obtain ⟨δ,hδ,hβδ,h⟩ := exists_constructibleHierarchy_reflects_all_native_bounded_quantifiers hβ
  refine ⟨δ,hδ.1,⟨β,hβδ⟩,?_,hβδ,hδ.1,?_⟩
  · intro γ hγ
    exact hδ.2.2 ⟨γ,hγ⟩
  · intro n hn v hv p hp
    exact h n v p ⟨hn,hv⟩ hp

theorem nativeZFProvable_constructibleNativeOneQuantifierReflectionSentence :
    InternalSetZFProvable (SetSyntaxQuotation.quoteSetSentence (V := V) constructibleNativeOneQuantifierReflectionSentence) :=
  internalSetZFProvable_of_provable zf_proves_constructibleNativeOneQuantifierReflectionSentence

end LO.FirstOrder.SetTheory
