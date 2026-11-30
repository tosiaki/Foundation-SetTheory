module

public import Foundation.FirstOrder.SetTheory.InternalSetExpandedLanguage
public import Foundation.FirstOrder.SetTheory.InternalAssignmentDefinitions
public import Foundation.FirstOrder.SetTheory.InternalSetFormulaDefinitions
public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionDefinitions
public import Foundation.FirstOrder.SetTheory.SetSentenceNames

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation

/-- A numeral name for a variable term in any relational language. -/
def schematicTermCode {L : Language} [L.Relational] {n : ℕ} (t : SyntacticSemiterm L n) : SetCodeExpr :=
  match t with
  | .bvar i => .pair (.nat 0) (.nat i.val)
  | .fvar i => .pair (.nat 1) (.nat i)
  | .func f _ => isEmptyElim f

def schematicTermCarrier (n : ℕ) : Semisentence ℒₛₑₜ 1 :=
  f“T. !internalSetTerms.dfn T (!isω) (!((SetCodeExpr.nat n).name))”

def schematicTupleName {L : Language} [L.Relational] {n k : ℕ} (v : Fin k → SyntacticSemiterm L n) :
    Semisentence ℒₛₑₜ 1 :=
  quoteInternalAssignment.dfn (schematicTermCarrier n) (fun i ↦ schematicTermCode (v i))

def schematicPrimitiveAtomGraph {L : Language} [L.Relational] {n : ℕ} (R : Language.Set.Rel 2)
    (v : Fin 2 → SyntacticSemiterm L n) : Semisentence ℒₛₑₜ 2 :=
  f“q p. !internalSetRel.dfn q (!((setRelCodeExpr 2 R).name))
    (!((schematicTermCode (v 0)).name)) (!((schematicTermCode (v 1)).name))”

/-- The output is the encoded result of interpreting a positive atom. Only
the external atom and its argument tuple are compiled here; the input
predicate code remains a variable of the object language. -/
def schematicAtomGraph {r k n : ℕ}
    (a : (Language.setWithRelations (Language.SingleSetRelation r)).Rel k)
    (v : Fin k → SyntacticSemiterm (Language.setWithRelations (Language.SingleSetRelation r)) n) :
    Semisentence ℒₛₑₜ 2 :=
  match a with
  | Sum.inl .eq => schematicPrimitiveAtomGraph .eq v
  | Sum.inl .mem => schematicPrimitiveAtomGraph .mem v
  | Sum.inr _ => f“q p. !internalSetSubst.dfn q (!isω) (!((SetCodeExpr.nat n).name))
      (!(schematicTupleName v)) (!isEmpty) p”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

@[simp] theorem value_schematicTermCode {L : Language} [L.Relational] {n : ℕ} (t : SyntacticSemiterm L n) :
    (schematicTermCode t).value (V := V) = quoteTerm setFuncCode natCode (setVariableTerm t) := by
  cases t with
  | bvar i => simp [schematicTermCode,SetCodeExpr.value,setVariableTerm]
  | fvar i => simp [schematicTermCode,SetCodeExpr.value,setVariableTerm,natCode]
  | func f _ => exact isEmptyElim f

instance schematicTermCarrier.defined (n : ℕ) :
    ℒₛₑₜ-function₀[V] (internalSetTerms (ω : V) (n : V)) via schematicTermCarrier n :=
  ⟨fun e ↦ by simp [schematicTermCarrier]⟩

instance schematicTupleName.defined {L : Language} [L.Relational] {n k : ℕ} (v : Fin k → SyntacticSemiterm L n) :
    ℒₛₑₜ-function₀[V] (quoteInternalAssignment (internalSetTerms (ω : V) (n : V))
      (fun i ↦ quoteTerm setFuncCode natCode (setVariableTerm (v i)))) via schematicTupleName v := by
  simpa only [schematicTupleName,value_schematicTermCode] using
    (quoteInternalAssignment.defined (internalSetTerms (ω : V) (n : V))
      (schematicTermCarrier n) (fun i ↦ schematicTermCode (v i)))

variable [V ⊧ₘ* 𝗭𝗙]

theorem eval_schematicAtomGraph {r k n : ℕ} {p : V} (hp : IsInternalSetFormula (∅ : V) (r : V) p)
    (a : (Language.setWithRelations (Language.SingleSetRelation r)).Rel k)
    (v : Fin k → SyntacticSemiterm (Language.setWithRelations (Language.SingleSetRelation r)) n)
    (e : Fin 2 → V) (he : e 1 = p) :
    V ⊧/e (schematicAtomGraph a v) ↔ e 0 = (nativeSetPredicateExpansion hp).value (.rel a v) := by
  rcases a with R | i
  · cases R <;>
      rw [show (nativeSetPredicateExpansion hp).value (.rel (Sum.inl _) v) = _ from
        nativeSetExpansion_value_rel (E := Language.SingleSetRelation r) (fun _ ↦ p)
          (fun i ↦ i.down ▸ hp) _ v] <;> simp [schematicAtomGraph,schematicPrimitiveAtomGraph]
  · change V ⊧/e (f“q p. !internalSetSubst.dfn q (!isω) (!((SetCodeExpr.nat n).name))
        (!(schematicTupleName v)) (!isEmpty) p” : Semisentence ℒₛₑₜ 2) ↔ _
    let b := quoteInternalAssignment (internalSetTerms (ω : V) (n : V))
          (fun j ↦ quoteTerm setFuncCode natCode (setVariableTerm (v j)))
    rw [Semiformula.eval_nestFormulae_of_eq ![e 0,(ω : V),(n : V),b,(∅ : V),p]
      (by simp [Fin.forall_fin_succ,he,b,isEmpty_iff_eq_empty])]
    simp [b,NativeSetRelationAssignment.value,nativeSetPredicateExpansion,nativeSetExpansion,
      internalSetPredicateCall]

end LO.FirstOrder.SetTheory
