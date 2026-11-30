module

public import Foundation.FirstOrder.SetTheory.ConstructibleRowSchemaScopeComparison
public import Foundation.FirstOrder.SetTheory.ConstructibleRowSchemaLayouts
public import Foundation.FirstOrder.SetTheory.ConstructibleGuardedSchemaAssembly
public import Foundation.FirstOrder.SetTheory.InternalSetRelativizedSchemaTemplates

@[expose] public section
namespace LO.FirstOrder.SetTheory.RankTaggedSchema
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]
local notation "Term" => IsInternalSetTerm (ω : V) (0 : V)
local notation "G" => quoteSetSemisentence (V := V) isConstructibleFormula
local notation "EqIn" => InternalSetSignedEquivalenceIn (internalSetZFAxioms : V)
local notation "Proves" => InternalSetTaitProvable (internalSetZFAxioms : V)

/-- Both signs compare the entire matrix, not just the instantiated formula
parameter. This includes all occurrences in Replacement's functionality
premise as well as those in the Separation and Replacement conclusions. -/
theorem matrixComparison (repl : Bool) {D Γ f a q c ε A p : V}
    (ha : a ∈ (ω : V)) (hr : rank q ∈ a) (hq : IsInternalSetFormula D (arity repl : V) q)
    (free : RowFreeReadbacks D Γ f ε) (hA : Term A) (hp : Term p)
    (hc : internalSetHFDecode c = q) (name : RowHFNameIn Γ p c) :
    EqIn Γ ((nativeSetPredicateExpansion (constructibleTruthRow_typed ha)).ruleInstance
        (quoteNativeTuple ![ε,A,p]) (matrix repl))
      (nativeOpenAction f (internalSetRelativize G (nativeMatrix repl q))) := by
  have hD : D ⊆ (ω : V) := fun i hi ↦ (free.2.2 i hi).1
  have hG := isInternalSetFormula_quoteSetSemisentence (∅ : V) isConstructibleFormula
  cases repl
  · have eq := congrArg₂ (fun x y : V ↦ EqIn Γ
        (internalSetSubst (ω : V) 0 (quoteNativeTuple ![ε,A,p]) internalSetFreeIdentityMap x) (nativeOpenAction f y))
      (separationAt_value (constructibleTruthRow_typed ha))
      (internalSetRelativize_separationMatrix (hq.mono_free hD) hG)
    exact eq.mpr (separationScope ha hr hq free hA hp hc name)
  · have eq := congrArg₂ (fun x y : V ↦ EqIn Γ
        (internalSetSubst (ω : V) 0 (quoteNativeTuple ![ε,A,p]) internalSetFreeIdentityMap x) (nativeOpenAction f y))
      (replacementAt_value (constructibleTruthRow_typed ha))
      (internalSetRelativize_replacementMatrix (hq.mono_free hD) hG)
    exact eq.mpr (replacementScope ha hr hq free hA hp hc name)

/-- Uniform native proofs of both actual relativized schema matrices in
the exact guarded-prefix context. No external standardness assumption on
the formula, its free bound, its rank, or any proof code is needed. -/
theorem guarded_matrix (repl : Bool) {q k : V}
    (hq : IsInternalSetFormula (ω : V) (arity repl : V) q)
    (hk : IsInternalSetLeastFreeBound 0 (nativeMatrix repl q) k) :
    Proves (insert (internalSetRelativize G (nativeMatrix repl q)) (internalSetGuardPrefix G k)) :=
  guarded_matrix_of_comparison repl hq hk fun ha hr hp hA hP free hc name ↦
    matrixComparison repl ha hr hp free hA hP hc name

end LO.FirstOrder.SetTheory.RankTaggedSchema
