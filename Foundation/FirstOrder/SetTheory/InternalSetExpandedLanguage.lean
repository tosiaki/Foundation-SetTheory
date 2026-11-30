module

public import Foundation.FirstOrder.SetTheory.SetLanguageWithRelations
public import Foundation.FirstOrder.SetTheory.InternalSetRelationalInterpretation

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The projection pattern for either of the two primitive binary relations. -/
noncomputable def nativePrimitiveRelationBody {r : ℕ} (R : Language.Set.Rel r) : V :=
  internalSetRel (setRelCode r R) (internalSetBvar (natCode 0)) (internalSetBvar (natCode 1))

theorem nativePrimitiveRelationBody_typed {r : ℕ} (R : Language.Set.Rel r) :
    IsInternalSetFormula (∅ : V) (r : V) (nativePrimitiveRelationBody R) := by
  have ht (i : Fin 2) : IsInternalSetTerm (∅ : V) (2 : V) (internalSetBvar (natCode i.val)) :=
    isInternalSetTerm_bvar_iff.mpr ⟨ofNat_mem_ω 2,(natCode_mem_iff _ 2).mpr i.isLt⟩
  cases R <;> exact isInternalSetFormula_rel_iff.mpr ⟨ofNat_mem_ω 2,by simp [setRelCode],ht 0,ht 1⟩

/-- Instantiating a primitive relation is literally the original native atom. -/
theorem internalSetPredicateCall_primitive {X n : V} (R : Language.Set.Rel 2)
    (v : Fin 2 → V) (hv : ∀ i, IsInternalSetTerm X n (v i)) :
    internalSetPredicateCall X n (nativePrimitiveRelationBody R) v =
      internalSetRel (setRelCode 2 R) (v 0) (v 1) := by
  simp only [internalSetPredicateCall,nativePrimitiveRelationBody,internalSetSubst,
    internalSetSubstAt_rel zero_mem_ω,internalSetSubstBoundAt_zero,internalSetSubstFreeAt_zero,
    internalSetTermSubst_bvar]
  exact congrArg₂ _ (quoteInternalAssignment_value v (fun i ↦ mem_internalSetTerms.mpr (hv i)) 0)
    (quoteInternalAssignment_value v (fun i ↦ mem_internalSetTerms.mpr (hv i)) 1)

/-- The extra relations can be assigned arbitrary typed native formulas.
The two old relation symbols always keep their literal interpretation. -/
noncomputable def nativeSetExpansion {E : ℕ → Type}
    (P : {r : ℕ} → E r → V) (hP : ∀ {r} (e : E r), IsInternalSetFormula (∅ : V) (r : V) (P e)) :
    NativeSetRelationAssignment (Language.setWithRelations E) V where
  body := Sum.elim nativePrimitiveRelationBody P
  typed a := by
    rcases a with R | e
    · exact nativePrimitiveRelationBody_typed R
    · exact hP e

/-- The single-hole special case also accepts nonstandard-depth bodies. -/
noncomputable def nativeSetPredicateExpansion {r : ℕ} {p : V}
    (hp : IsInternalSetFormula (∅ : V) (r : V) p) :
    NativeSetRelationAssignment (Language.setWithRelations (Language.SingleSetRelation r)) V :=
  nativeSetExpansion (fun _ ↦ p) (fun a ↦ a.down ▸ hp)

theorem nativeSetPredicateExpansion_symbol {r : ℕ} {p : V}
    (hp : IsInternalSetFormula (∅ : V) (r : V) p) :
    (nativeSetPredicateExpansion hp).body (Language.singleSetRelationSymbol r) = p := rfl

variable {E : ℕ → Type} (P : {r : ℕ} → E r → V)
    (hP : ∀ {r} (e : E r), IsInternalSetFormula (∅ : V) (r : V) (P e))
local notation "qt" => quoteTerm setFuncCode (natCode (V := V))
local notation "qf" => quoteFormula setFuncCode setRelCode (natCode (V := V))

theorem nativeSetExpansion_value_rel {n : ℕ} (R : Language.Set.Rel 2)
    (v : Fin 2 → SyntacticSemiterm (Language.setWithRelations E) n) :
    (nativeSetExpansion P hP).value (.rel (Sum.inl R) v) =
      internalSetRel (setRelCode 2 R) (qt (setVariableTerm (v 0))) (qt (setVariableTerm (v 1))) :=
  internalSetPredicateCall_primitive R _ (fun i ↦ IsInternalSetTerm.quoteTerm _ ofNat_mem_ω (setVariableTerm (v i)))

private theorem forget_mapped_term {n : ℕ} (t : SyntacticSemiterm ℒₛₑₜ n) :
    setVariableTerm (Semiterm.lMap (Language.toSetWithRelations E) t) = t := by
  cases t with
  | bvar => rfl
  | fvar => rfl
  | func f => exact isEmptyElim f

private theorem expanded_relation {n : ℕ} (R : Language.Set.Rel n) :
    (Language.toSetWithRelations E).rel R = Sum.inl R := rfl

theorem nativeSetExpansion_value_nrel {n : ℕ} (R : Language.Set.Rel 2)
    (v : Fin 2 → SyntacticSemiterm (Language.setWithRelations E) n) :
    (nativeSetExpansion P hP).value (.nrel (Sum.inl R) v) =
      internalSetNRel (setRelCode 2 R) (qt (setVariableTerm (v 0))) (qt (setVariableTerm (v 1))) := by
  change internalSetNeg ((nativeSetExpansion P hP).value (.rel (Sum.inl R) v)) = _
  rw [nativeSetExpansion_value_rel,internalSetNeg_rel]

/-- Interpreting any embedded pure formula gives its usual code, not merely
an equivalent formula. The assigned predicates need not be quotations. -/
theorem nativeSetExpansion_value_lMap {n : ℕ} (φ : SyntacticSemiformula ℒₛₑₜ n) :
    (nativeSetExpansion P hP).value (Semiformula.lMap (Language.toSetWithRelations E) φ) = qf φ := by
  induction φ with
  | @rel n k R v =>
    cases R <;> simp only [Semiformula.lMap_rel,expanded_relation,
      nativeSetExpansion_value_rel,quoteSetFormula_rel,forget_mapped_term]
  | @nrel n k R v =>
    cases R <;> simp only [Semiformula.lMap_nrel,expanded_relation,
      nativeSetExpansion_value_nrel,quoteSetFormula_nrel,forget_mapped_term]
  | verum => rfl
  | falsum => rfl
  | and φ ψ ih jh => exact congrArg₂ internalSetAnd ih jh
  | or φ ψ ih jh => exact congrArg₂ internalSetOr ih jh
  | all φ ih => exact congrArg internalSetAll ih
  | exs φ ih => exact congrArg internalSetExs ih

end LO.FirstOrder.SetTheory
