module

public import Foundation.FirstOrder.SetTheory.InternalSetSchematicReplaySentence

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation
variable {E : ℕ → Type}
local notation "L" => Language.setWithRelations E

/-- A single parameter z can supply any number of independently computed
predicate bodies; only the outer template is traversed by Lean. -/
def parametricAtomGraph (G : {k : ℕ} → E k → Semisentence ℒₛₑₜ 2)
    {n k : ℕ} (a : (Language.setWithRelations E).Rel k) (v : Fin k → SyntacticSemiterm L n) : Semisentence ℒₛₑₜ 2 :=
  match a with
  | .inl .eq => schematicPrimitiveAtomGraph .eq v
  | .inl .mem => schematicPrimitiveAtomGraph .mem v
  | .inr s => f“q z. ∃ p, !(G s) p z ∧ !internalSetSubst.dfn q (!isω)
      (!((SetCodeExpr.nat n).name)) (!(schematicTupleName v)) (!isEmpty) p”

def parametricExpansionGraph (G : {k : ℕ} → E k → Semisentence ℒₛₑₜ 2) :
    {n : ℕ} → SyntacticSemiformula L n → Semisentence ℒₛₑₜ 2
  | _, .rel a v => parametricAtomGraph G a v
  | _, .nrel a v => unaryCodeGraph internalSetNeg.dfn (parametricAtomGraph G a v)
  | _, .verum => f“q z. !internalSetVerum.dfn q”
  | _, .falsum => f“q z. !internalSetFalsum.dfn q”
  | _, .and a b => binaryCodeGraph internalSetAnd.dfn (parametricExpansionGraph G a) (parametricExpansionGraph G b)
  | _, .or a b => binaryCodeGraph internalSetOr.dfn (parametricExpansionGraph G a) (parametricExpansionGraph G b)
  | _, .all a => unaryCodeGraph internalSetAll.dfn (parametricExpansionGraph G a)
  | _, .exs a => unaryCodeGraph internalSetExs.dfn (parametricExpansionGraph G a)

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]
variable (G : {k : ℕ} → E k → Semisentence ℒₛₑₜ 2) {z : V} (P : {k : ℕ} → E k → V)
    (hP : ∀ {k} (a : E k), IsInternalSetFormula (∅ : V) (k : V) (P a))
    (hG : ∀ {k} (a : E k) (p : V), (V ⊧/![p,z] (G a)) ↔ p = P a)

include hG

theorem eval_parametricAtomGraph {n k : ℕ} (a : (Language.setWithRelations E).Rel k) (v : Fin k → SyntacticSemiterm L n) (q : V) :
    V ⊧/![q,z] (parametricAtomGraph G a v) ↔ q = (nativeSetExpansion P hP).value (.rel a v) := by
  cases a with
  | inl R =>
    cases R <;> rw [nativeSetExpansion_value_rel] <;> simp [parametricAtomGraph,schematicPrimitiveAtomGraph]
  | inr s =>
    simp [parametricAtomGraph,hG,NativeSetRelationAssignment.value,nativeSetExpansion,
      internalSetPredicateCall]
    let b := quoteInternalAssignment (internalSetTerms (ω : V) (n : V))
      (fun j ↦ quoteTerm setFuncCode natCode (setVariableTerm (v j)))
    rw [Semiformula.eval_nestFormulae_of_eq ![q,(ω : V),(n : V),b,(∅ : V),P s]
      (by simp [Fin.forall_fin_succ,b,isEmpty_iff_eq_empty])]
    simp [b]

/-- Extensional assumptions are needed only on the individual slot lookup
graphs at z. The result is equality of syntax codes, not just satisfaction. -/
theorem eval_parametricExpansionGraph {n} (φ : SyntacticSemiformula L n) (q : V) :
    V ⊧/![q,z] (parametricExpansionGraph G φ) ↔ q = (nativeSetExpansion P hP).value φ := by
  induction φ generalizing q with
  | rel a v => exact eval_parametricAtomGraph G P hP hG a v q
  | nrel a v =>
    simp [parametricExpansionGraph,unaryCodeGraph,eval_parametricAtomGraph G P hP hG,
      NativeSetRelationAssignment.value]
  | verum => simp [parametricExpansionGraph,NativeSetRelationAssignment.value]
  | falsum => simp [parametricExpansionGraph,NativeSetRelationAssignment.value]
  | and _ _ ha hb => simp [parametricExpansionGraph,binaryCodeGraph,ha,hb,NativeSetRelationAssignment.value]
  | or _ _ ha hb => simp [parametricExpansionGraph,binaryCodeGraph,ha,hb,NativeSetRelationAssignment.value]
  | all _ ha => simp [parametricExpansionGraph,unaryCodeGraph,ha,NativeSetRelationAssignment.value]
  | exs _ ha => simp [parametricExpansionGraph,unaryCodeGraph,ha,NativeSetRelationAssignment.value]

end LO.FirstOrder.SetTheory
