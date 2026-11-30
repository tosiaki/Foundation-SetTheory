module

public import Foundation.FirstOrder.SetTheory.ConstructibleRowSchemaSyntax
public import Foundation.FirstOrder.SetTheory.InternalSetGuardedTemplateCongruence
public import Foundation.FirstOrder.SetTheory.InternalSetGuardQuotation

@[expose] public section
namespace LO.FirstOrder.SetTheory.RankTaggedSchema
open SetSyntaxQuotation InternalSetFormulaTemplate
local notation "S₄" => Language.setWithRelations (Language.SingleSetRelation 4)
local notation "ι" => Language.toSetWithRelations (Language.SingleSetRelation 4)
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

private theorem guardValue {R : V} (hR : IsInternalSetFormula (∅ : V) (4 : V) R) (k : ℕ) :
    (nativeSetPredicateExpansion hR).value
      (((isConstructibleFormula.lMap ι).subst ![(#0 : ClosedSemiterm S₄ (k+1))]) : SyntacticSemiformula S₄ (k+1)) =
      quoteSetSemisentence isConstructibleFormula := by
  let φ := isConstructibleFormula.subst ![(#0 : ClosedSemiterm ℒₛₑₜ (k+1))]
  have m : φ.lMap ι = (isConstructibleFormula.lMap ι).subst ![(#0 : ClosedSemiterm S₄ (k+1))] := by
    unfold φ
    rw [Semiformula.lMap_subst]
    apply congrArg (fun w ↦ (isConstructibleFormula.lMap ι).subst w)
    exact Matrix.fun_eq_vec_one
  rw [← m]
  exact (nativeSetExpansion_value_pure_closed (fun _ ↦ R) (fun i ↦ i.down ▸ hR) φ).trans
    (quoteSetSemisentence_unaryGuard isConstructibleFormula k)

private theorem allGuardValue {R : V} (hR : IsInternalSetFormula (∅ : V) (4 : V) R) {k : ℕ}
    (q : Semisentence S₄ (k+1)) :
    let I := nativeSetPredicateExpansion hR
    let C := (isConstructibleFormula.lMap ι).subst ![(#0 : ClosedSemiterm S₄ (k+1))]
    I.value ((∀⁰ (C ➝ q) : Semisentence S₄ k) : SyntacticSemiformula S₄ k) =
      internalSetAll (internalSetOr (internalSetNeg (quoteSetSemisentence isConstructibleFormula))
        (I.value (q : SyntacticSemiformula S₄ (k+1)))) := by
  let I := nativeSetPredicateExpansion hR
  let C := (isConstructibleFormula.lMap ι).subst ![(#0 : ClosedSemiterm S₄ (k+1))]
  change I.value (Rew.emb ▹ (∀⁰ (∼C ⋎ q))) = _
  rw [Rewriting.app_all,Rew.q_emb]
  simp only [LogicalConnective.HomClass.map_or,LogicalConnective.HomClass.map_neg]
  exact congrArg internalSetAll (congrArg₂ internalSetOr
    ((I.value_neg _).trans (congrArg internalSetNeg (guardValue hR k))) rfl)

/-- Interpretation commutes with the entire fixed guarded pattern,
without expanding or restricting the depth of the row assigned at holes. -/
theorem outerLayout_value {R : V} (hR : IsInternalSetFormula (∅ : V) (4 : V) R)
    {n m : ℕ} (T : InternalSetFormulaTemplate n m)
    (H : {k : ℕ} → (Fin n → Fin k) → Semisentence S₄ (3+k)) :
    let I := nativeSetPredicateExpansion hR
    I.value (outerLayout H T : SyntacticSemiformula S₄ (3+m)) =
      guardedLayout (quoteSetSemisentence isConstructibleFormula)
        (fun {k} σ ↦ I.value (H σ : SyntacticSemiformula S₄ (3+k))) T := by
  let I := nativeSetPredicateExpansion hR
  induction T with
  | @rel m r i j =>
    let v : Fin 2 → SyntacticSemiterm S₄ (3+m) := fun k ↦ Rew.emb
      ((![#(localSlot i),#(localSlot j)] : Fin 2 → ClosedSemiterm S₄ (3+m)) k)
    exact nativeSetExpansion_value_rel (E := Language.SingleSetRelation 4) (fun _ ↦ R) (fun z ↦ z.down ▸ hR) r v
  | hole _ => rfl
  | neg T ih =>
    change I.value (Rew.emb ▹ ∼ (outerLayout H T)) = internalSetNeg _
    rw [LogicalConnective.HomClass.map_neg,I.value_neg]
    exact congrArg internalSetNeg ih
  | and T U ih jh => exact congrArg₂ internalSetAnd ih jh
  | or T U ih jh => exact congrArg₂ internalSetOr ih jh
  | @all m T ih =>
    exact (allGuardValue (k := 3+m) hR (outerLayout H T)).trans (congrArg internalSetAll (congrArg₂ internalSetOr rfl ih))
  | @exs m T ih =>
    change I.value (Rew.emb ▹ (∃⁰ (((isConstructibleFormula.lMap ι).subst ![(#0 : ClosedSemiterm S₄ (3+m+1))]) ⋏
      outerLayout H T))) = _
    rw [Rewriting.app_exs,Rew.q_emb,LogicalConnective.HomClass.map_and]
    exact congrArg internalSetExs (congrArg₂ internalSetAnd (guardValue hR (3+m)) ih)

/-- The source of the unary schema proof is literally the guarded
Separation template, interpreted with the unary tuple projection. -/
theorem separationAt_value {R : V} (hR : IsInternalSetFormula (∅ : V) (4 : V) R) :
    let I := nativeSetPredicateExpansion hR
    I.value (rankTaggedSeparationAt : SyntacticSemiformula S₄ 3) =
      guardedLayout (quoteSetSemisentence isConstructibleFormula) (unaryHoles I) separationTemplate := by
  rw [separationAt_layout]
  exact outerLayout_value hR separationTemplate (@unaryOccurrence)

/-- The same equality preserves all three occurrences of the binary
predicate in the functionality premise and range conclusion. -/
theorem replacementAt_value {R : V} (hR : IsInternalSetFormula (∅ : V) (4 : V) R) :
    let I := nativeSetPredicateExpansion hR
    I.value (rankTaggedReplacementAt : SyntacticSemiformula S₄ 3) =
      guardedLayout (quoteSetSemisentence isConstructibleFormula) (binaryHoles I) replacementTemplate := by
  rw [replacementAt_layout]
  exact outerLayout_value hR replacementTemplate (@binaryOccurrence)

end LO.FirstOrder.SetTheory.RankTaggedSchema
