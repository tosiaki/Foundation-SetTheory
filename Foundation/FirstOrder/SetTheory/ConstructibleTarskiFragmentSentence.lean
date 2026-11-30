module

public import Foundation.FirstOrder.SetTheory.ConstructibleTarskiFragmentClauses
public import Foundation.FirstOrder.SetTheory.ConstructibleTarskiFragmentComparison
public import Foundation.FirstOrder.SetTheory.ConstructibleSchematicReflectionSentences

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {E : ℕ → Type}
local notation "L[" E "]" => Language.setWithRelations E

/-- A single stage compares every well-typed formula in the transitive fragment
with a supplied candidate, on the hypothesis of the local Tarski laws. The
index bound, fragment, free-variable context and free assignment are ordinary
object variables, not names supplied by the metatheory. -/
def expandedConstructibleFragmentComparisonSentence (R : Semisentence L[E] 2) : Sentence L[E] :=
  let tr := expandedPureSetFormula E IsTransitive.dfn
  let ord := expandedPureSetFormula E IsOrdinal.dfn
  let suc := expandedPureSetFormula E succ.dfn
  let stage := expandedPureSetFormula E constructibleHierarchyFormula
  let assign := expandedPureSetFormula E IsInternalAssignment.nativeDfn
  let form := expandedPureSetFormula E IsInternalSetFormula.dfn
  let eval := expandedPureSetFormula E InternalSetEval.dfn
  let laws := expandedNativeFragmentClauses R
  “∀ D X e β, !tr D → !ord β → ∃ δ A, β ∈ δ ∧ (¬ ∃ γ, !suc δ γ) ∧ !stage A δ ∧
    ((∀ n v, !assign A n v → !laws D X e n v) →
      ∀ n p v, p ∈ D → !form X n p → !assign A n v → (!R v p ↔ !eval A X e v p))”

theorem expandedZF_proves_constructibleFragmentComparison (φ : Semisentence L[E] 2) :
    (expandedSetZFAxioms E).toTheory ⊢ expandedConstructibleFragmentComparisonSentence φ := by
  apply expandedSetZF_provable_of_models.{0} E
  intro M _ _ s _ _ _ _ hred
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  letI : Fact (s.lMap (Language.toSetWithRelations E) = standardStructure M) := ⟨hred⟩
  letI : Defined (fun e : Fin 2 → M ↦ IsOrdinal (e 1) ∧ e 0 = constructibleHierarchy (e 1))
      constructibleHierarchyFormula := ⟨fun e ↦ eval_constructibleHierarchyFormula e Empty.elim⟩
  let R (v p : M) := Semiformula.Evalbm M ![v,p] φ
  letI hR : L[E]-relation[M] R via φ :=
    ⟨fun e ↦ (congrArg (fun a ↦ Semiformula.Evalbm M a φ) (show e = ![e 0,e 1] from Matrix.fun_eq_vec_two)).to_iff⟩
  letI := defined_expandedNativeFragmentClauses hred φ R
  simp [expandedConstructibleFragmentComparisonSentence,models_iff]
  intro D X ε β hD hβ
  obtain ⟨δ,hδ,hβδ,h⟩ := expandedSetZF_constructible_fragment_comparison hred R hR.to_definable D hD X ε hβ
  exact ⟨δ,hβδ,fun γ hg ↦ hδ.2.2 ⟨γ,hg⟩,hδ.1,h⟩

/-- Actual native proof generation, allowing arbitrary internal logical depth
in the binary candidate. The proof does not assume that it is a truth class. -/
theorem nativeZFProvable_schematic_constructible_fragment_comparison {V : Type*} [SetStructure V]
    [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] {p : V} (hp : IsInternalSetFormula (∅ : V) (2 : V) p) :
    InternalSetZFProvable ((nativeSetPredicateExpansion hp).value
      (expandedConstructibleFragmentComparisonSentence schematicWitnessRelation : SyntacticFormula _)) :=
  expandedSinglePredicateZF_replay hp (expandedZF_proves_constructibleFragmentComparison _)

/-- ZF itself quantifies over the candidate codes in the preceding schema. -/
theorem zf_proves_schematicConstructibleFragmentComparison :
    𝗭𝗙 ⊢ schematicZFReplaySentence (expandedConstructibleFragmentComparisonSentence schematicWitnessRelation) :=
  zf_proves_schematicZFReplaySentence (expandedZF_proves_constructibleFragmentComparison _)

end LO.FirstOrder.SetTheory
