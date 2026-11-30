module

public import Foundation.FirstOrder.SetTheory.ConstructiblePartialTruthSchemas
public import Foundation.FirstOrder.SetTheory.ConstructibleTarskiFragmentSentence
public import Foundation.FirstOrder.SetTheory.NativeFiniteTupleFormula

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {E : ℕ → Type}
local notation "L[" E "]" => Language.setWithRelations E

def nativeSchemaEnvironmentFormula : Semisentence ℒₛₑₜ 1 :=
  f“e. e ∈ !function.dfn (!range.dfn e) (!isω) ∧ ∀ z ∈ !range.dfn e, !isConstructibleFormula z”

def nativeSchemaBodyFormula (a : ℕ) : Semisentence ℒₛₑₜ 1 :=
  f“p. !IsInternalSetFormula.dfn (!isω) (!((SetCodeExpr.nat a).name)) p”

def nativeSchemaLimitStageFormula : Semisentence ℒₛₑₜ 2 :=
  f“A d. !constructibleHierarchyFormula A d ∧ d ≠ !isEmpty ∧ ¬ ∃ γ, !succ.dfn d γ”

def expandedFragmentSchemaLaws (R : Semisentence L[E] 2) : Semisentence L[E] 2 :=
  let stage := expandedPureSetFormula E nativeSchemaLimitStageFormula
  let tuple := expandedPureSetFormula E IsInternalAssignment.nativeDfn
  let om := expandedPureSetFormula E isω
  let laws := expandedNativeFragmentClauses R
  “D e. ∀ d A, !stage A d → ∀ n v, !tuple A n v → ∀ W, !om W → !laws D W e n v”

def expandedSchemaUnary (R : Semisentence L[E] 2) : Semisentence L[E] 2 :=
  let T := expandedPureSetFormula E (quoteNativeTuple.dfn 1)
  “z p. ∃ v, !T v z ∧ !R v p”

def expandedSchemaBinary (R : Semisentence L[E] 2) : Semisentence L[E] 3 :=
  let T := expandedPureSetFormula E (quoteNativeTuple.dfn 2)
  “x y p. ∃ v, !T v x y ∧ !R v p”

/-- Separation and partial functional Replacement in L for proper-class
candidates. Only formulas in the transitive fragment D are tested. The
omega-assignment need not itself be constructible: only its values must be. -/
def expandedConstructiblePartialTruthSchemaSentence (R : Semisentence L[E] 2) : Sentence L[E] :=
  let tr := expandedPureSetFormula E IsTransitive.dfn
  let C := expandedPureSetFormula E isConstructibleFormula
  let env := expandedPureSetFormula E nativeSchemaEnvironmentFormula
  let body1 := expandedPureSetFormula E (nativeSchemaBodyFormula 1)
  let body2 := expandedPureSetFormula E (nativeSchemaBodyFormula 2)
  let laws := expandedFragmentSchemaLaws R
  let one := expandedSchemaUnary R
  let two := expandedSchemaBinary R
  “∀ D X e, !tr D → !C X → !env e → !laws D e →
    ((∀ p ∈ D, !body1 p → ∃ Y, !C Y ∧ ∀ z, z ∈ Y ↔ (z ∈ X ∧ !one z p)) ∧
     (∀ p ∈ D, !body2 p →
       (∀ x ∈ X, ∀ y z, !C y → !C z → !two x y p → !two x z p → y = z) →
       ∃ Y, !C Y ∧ ∀ y, y ∈ Y ↔ (!C y ∧ ∃ x ∈ X, !two x y p)))”

variable {M : Type*} [SetStructure M] [Nonempty M] [M ⊧ₘ* 𝗭] [M ⊧ₘ* 𝗭𝗙]

private instance schemaConstructibleDefined : ℒₛₑₜ-predicate[M] IsConstructible via isConstructibleFormula :=
  ⟨fun e ↦ eval_isConstructibleFormula e Empty.elim⟩

private instance schemaStageDefined :
    Defined (fun e : Fin 2 → M ↦ IsOrdinal (e 1) ∧ e 0 = constructibleHierarchy (e 1))
      constructibleHierarchyFormula :=
  ⟨fun e ↦ eval_constructibleHierarchyFormula e Empty.elim⟩

instance nativeSchemaEnvironmentFormula.defined :
    ℒₛₑₜ-predicate[M] (fun ε ↦ ε ∈ range ε ^ (ω : M) ∧ ∀ z ∈ range ε, IsConstructible z) via nativeSchemaEnvironmentFormula :=
  ⟨fun e ↦ by simp [nativeSchemaEnvironmentFormula]⟩

instance nativeSchemaBodyFormula.defined (k : ℕ) :
    ℒₛₑₜ-predicate[M] (IsInternalSetFormula (ω : M) (k : M)) via (nativeSchemaBodyFormula k) :=
  ⟨fun e ↦ by simp [nativeSchemaBodyFormula]⟩

instance nativeSchemaLimitStageFormula.defined :
    Defined (fun e : Fin 2 → M ↦ IsLimitOrdinal (e 1) ∧ e 0 = constructibleHierarchy (e 1))
      nativeSchemaLimitStageFormula :=
  ⟨fun e ↦ by simp [nativeSchemaLimitStageFormula,IsLimitOrdinal,zero_def, and_assoc, and_left_comm, and_comm]⟩

section Model
variable [s : Structure L[E] M] [Structure.Eq L[E] M] [Structure.Mem L[E] M]

theorem defined_expandedFragmentSchemaLaws (hred : s.lMap (Language.toSetWithRelations E) = standardStructure M)
    (φ : Semisentence L[E] 2) (R : M → M → Prop) [L[E]-relation[M] R via φ] :
    L[E]-relation[M] (ConstructibleFragmentLaws R) via (expandedFragmentSchemaLaws φ) := by
  letI : Fact (s.lMap (Language.toSetWithRelations E) = standardStructure M) := ⟨hred⟩
  letI := defined_expandedNativeFragmentClauses hred φ R
  refine ⟨fun e ↦ ?_⟩
  simp [expandedFragmentSchemaLaws,ConstructibleFragmentLaws]
end Model

theorem expandedZF_proves_constructiblePartialTruthSchema (φ : Semisentence L[E] 2) :
    (expandedSetZFAxioms E).toTheory ⊢ expandedConstructiblePartialTruthSchemaSentence φ := by
  apply expandedSetZF_provable_of_models.{0} E
  intro M _ _ s _ _ _ _ hred
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  letI : Fact (s.lMap (Language.toSetWithRelations E) = standardStructure M) := ⟨hred⟩
  let R (v p : M) := Semiformula.Evalbm M ![v,p] φ
  letI hR : L[E]-relation[M] R via φ :=
    ⟨fun e ↦ (congrArg (fun a ↦ Semiformula.Evalbm M a φ) (show e = ![e 0,e 1] from Matrix.fun_eq_vec_two)).to_iff⟩
  letI := defined_expandedFragmentSchemaLaws hred φ R
  letI : L[E]-relation[M] (fun x p ↦ R (quoteNativeTuple ![x]) p) via (expandedSchemaUnary φ) :=
    ⟨fun e ↦ by
      have h : (fun _ : Fin 1 ↦ e 0) = ![e 0] := Matrix.fun_eq_vec_one
      simp [expandedSchemaUnary,h]⟩
  letI : L[E]-relation₃[M] (fun x y p ↦ R (quoteNativeTuple ![x,y]) p) via (expandedSchemaBinary φ) :=
    ⟨fun e ↦ by
      have h (v : M) : (fun i : Fin 2 ↦ Semiterm.val s (v :> e) Empty.elim (![ #1, #2 ] i)) = ![e 0,e 1] := by
        exact Matrix.fun_eq_vec_two
      simp [expandedSchemaBinary,h]⟩
  simp [expandedConstructiblePartialTruthSchemaSentence,models_iff]
  intro D X ε hD hX hε hεL hLaws
  exact ⟨fun p hDp hp ↦ expandedSetZF_fragment_separation hred R hR.to_definable D hD hLaws hX hε hεL hp hDp,
    fun p hDp hp hu ↦ expandedSetZF_fragment_range hred R hR.to_definable D hD hLaws hX hε hεL hp hDp hu⟩

theorem nativeZFProvable_schematic_constructible_partial_truth_schemas {p : M}
    (hp : IsInternalSetFormula (∅ : M) (2 : M) p) :
    InternalSetZFProvable ((nativeSetPredicateExpansion hp).value
      (expandedConstructiblePartialTruthSchemaSentence schematicWitnessRelation : SyntacticFormula _)) :=
  expandedSinglePredicateZF_replay hp (expandedZF_proves_constructiblePartialTruthSchema _)

/-- One actual ZF theorem: every well-typed native binary candidate code
has a native proof of the conditional Separation and Replacement assertion. -/
theorem zf_proves_schematicConstructiblePartialTruthSchemas :
    𝗭𝗙 ⊢ schematicZFReplaySentence (expandedConstructiblePartialTruthSchemaSentence schematicWitnessRelation) :=
  zf_proves_schematicZFReplaySentence (expandedZF_proves_constructiblePartialTruthSchema _)

end LO.FirstOrder.SetTheory
