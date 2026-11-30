module

public import Foundation.FirstOrder.SetTheory.ConstructibleNativeBoundedSchemas
public import Foundation.FirstOrder.SetTheory.InternalSetBoundedGrammarDefinitions
public import Foundation.FirstOrder.SetTheory.LevyConstructibleHierarchy
public import Foundation.FirstOrder.SetTheory.InternalSetZFProofQuotation

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Carrier-independent tuple graphs for the free parameters of the two
schema bodies. They are ordinary graphs in the membership language. -/
def nativeBoundedUnaryTruth.dfn : Semisentence ℒₛₑₜ 3 := f“E x p.
  !InternalSetBoundedTruth.dfn (!isω) E (!singleton.dfn (!kpair.dfn (!isEmpty) x)) p”

def nativeBoundedBinaryTruth.dfn : Semisentence ℒₛₑₜ 4 := f“E x y p.
  !InternalSetBoundedTruth.dfn (!isω) E (!doubleton.dfn (!kpair.dfn (!isEmpty) x)
    (!kpair.dfn (!((SetCodeExpr.nat 1).name)) y)) p”

/-- Uniform Separation and partial functional Replacement for the native
bounded truth predicate in L. These are semantic closure assertions in ZF;
they do not postulate a satisfaction predicate for arbitrary class formulas. -/
def constructibleNativeBoundedSchemaSentence : Sentence ℒₛₑₜ := f“
  ∀ X E, !isConstructibleFormula X → E ∈ !function.dfn (!range.dfn E) (!isω) →
    (∀ z ∈ !range.dfn E, !isConstructibleFormula z) →
    ((∀ p, !IsInternalBoundedFormula.dfn (!isω) (!((SetCodeExpr.nat 1).name)) p →
      ∃ Y, !isConstructibleFormula Y ∧ ∀ z, z ∈ Y ↔ (z ∈ X ∧ !nativeBoundedUnaryTruth.dfn E z p)) ∧
     (∀ p, !IsInternalBoundedFormula.dfn (!isω) (!((SetCodeExpr.nat 2).name)) p →
       (∀ x ∈ X, ∀ y z, !isConstructibleFormula y → !isConstructibleFormula z →
          !nativeBoundedBinaryTruth.dfn E x y p → !nativeBoundedBinaryTruth.dfn E x z p → y = z) →
       ∃ Y, !isConstructibleFormula Y ∧ ∀ y, y ∈ Y ↔ (!isConstructibleFormula y ∧
          ∃ x ∈ X, !nativeBoundedBinaryTruth.dfn E x y p)))”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem native_tuple_one (x : V) :
    quoteNativeTuple ![x] = ({⟨(0 : V),x⟩ₖ} : V) := by
  apply mem_ext
  intro z
  simp [mem_quoteNativeTuple]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem native_tuple_two (x y : V) :
    quoteNativeTuple ![x,y] = doubleton ⟨(0 : V),x⟩ₖ ⟨(1 : V),y⟩ₖ := by
  apply mem_ext
  intro z
  simp [mem_quoteNativeTuple,Fin.exists_fin_succ]

private instance nativeBoundedUnaryTruth.defined :
    ℒₛₑₜ-relation₃[V] (fun E x p ↦ InternalSetBoundedTruth (ω : V) E (quoteNativeTuple ![x]) p)
      via nativeBoundedUnaryTruth.dfn :=
  ⟨fun e ↦ by simp [nativeBoundedUnaryTruth.dfn,native_tuple_one,zero_def]⟩

private instance nativeBoundedBinaryTruth.defined :
    ℒₛₑₜ-relation₄[V] (fun E x y p ↦ InternalSetBoundedTruth (ω : V) E (quoteNativeTuple ![x,y]) p)
      via nativeBoundedBinaryTruth.dfn :=
  ⟨fun e ↦ by simp [nativeBoundedBinaryTruth.dfn,native_tuple_two,zero_def]⟩

private instance constructible.defined :
    ℒₛₑₜ-predicate[V] IsConstructible via isConstructibleFormula :=
  ⟨fun e ↦ eval_isConstructibleFormula e Empty.elim⟩

theorem zf_proves_constructibleNativeBoundedSchemaSentence : 𝗭𝗙 ⊢ constructibleNativeBoundedSchemaSentence := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  simp [constructibleNativeBoundedSchemaSentence,models_iff]
  intro X E hX hE hL
  exact ⟨fun _ hp ↦ exists_constructible_native_bounded_separation hX hE hL hp,
    fun _ hp hU ↦ exists_constructible_native_bounded_range hX hE hL hp hU⟩

theorem nativeZFProvable_constructibleNativeBoundedSchemaSentence :
    InternalSetZFProvable (SetSyntaxQuotation.quoteSetSentence (V := V) constructibleNativeBoundedSchemaSentence) :=
  internalSetZFProvable_of_provable zf_proves_constructibleNativeBoundedSchemaSentence

end LO.FirstOrder.SetTheory
