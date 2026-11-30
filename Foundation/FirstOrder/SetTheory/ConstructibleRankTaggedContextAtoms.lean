module

public import Foundation.FirstOrder.SetTheory.ConstructibleRankTaggedContext

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation
local notation "S₄" => Language.setWithRelations (Language.SingleSetRelation 4)
local notation "ι" => Language.toSetWithRelations (Language.SingleSetRelation 4)

namespace RankTaggedAtom

/-- ε,a,v,p,t,u,x,y: the marker a dominates the code p, t and u are
the term codes stored in p, and x,y are their values under ε,v. -/
def inputData (negative : Bool) (R : Language.Set.Rel 2) : Semisentence ℒₛₑₜ 8 :=
  let ctor := if negative then internalSetNRel.dfn else internalSetRel.dfn
  let tag := (setRelCodeExpr 2 R).name
  f“ε a v p t u x y. !rankTaggedBelow p a ∧ (∃ z, !tag z ∧ !ctor p z t u) ∧
    !internalSetTermValue.dfn x ε v t ∧ !internalSetTermValue.dfn y ε v u”

def guard (negative : Bool) (R : Language.Set.Rel 2) : Semisentence S₄ 8 :=
  let D := (inputData negative R).lMap ι
  “ε a v p t u x y. !rankTaggedRank ε a ∧ !D ε a v p t u x y”

def source : Semisentence S₄ 8 := “ε a v p t u x y. !rankTaggedTruth ε v p”

def primitive (negative : Bool) (R : Language.Set.Rel 2) : Semisentence S₄ 8 :=
  (if negative then (Semiformula.nrel R ![#6,#7] : Semisentence ℒₛₑₜ 8)
   else .rel R ![#6,#7]).lMap ι

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem eval_inputData (negative : Bool) (R : Language.Set.Rel 2) (e : Fin 8 → V) :
    V ⊧/e (inputData negative R) ↔ rank (e 3) ∈ e 1 ∧
      e 3 = (if negative then internalSetNRel else internalSetRel) (setRelCode 2 R) (e 4) (e 5) ∧
      e 6 = internalSetTermValue (e 0) (e 2) (e 4) ∧ e 7 = internalSetTermValue (e 0) (e 2) (e 5) := by
  have B (f : Fin 2 → V) : V ⊧/f rankTaggedBelow ↔ rank (f 0) ∈ f 1 := by simp [rankTaggedBelow]
  cases negative <;> simp [inputData,B]

def rule (negative : Bool) (R : Language.Set.Rel 2) : Sentence S₄ :=
  ∀⁰* (guard negative R ➝ (source ⭤ primitive negative R))

/-- An object-theoretic atom rule with the actual x=y or x∈y on the
right, rather than just a symbol for an atomic-truth predicate. -/
theorem expandedZF_proves_rule (negative : Bool) (R : Language.Set.Rel 2) :
    (expandedSetZFAxioms (Language.SingleSetRelation 4)).toTheory ⊢ constructibleRankTaggedGood ➝ rule negative R := by
  apply expandedSetZF_provable_of_models.{0} _
  intro M _ _ s _ _ _ _ hr
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  letI := rankTaggedTruth_defined s hr
  letI := rankTaggedRank_defined s hr
  have evalP (e : Fin 8 → M) : Semiformula.Eval s e Empty.elim (primitive negative R) ↔
      (if negative then ¬ (standardStructure M).rel R ![e 6,e 7]
       else (standardStructure M).rel R ![e 6,e 7]) := by
    rw [primitive,Semiformula.eval_lMap,hr]
    cases negative <;> cases R <;> rfl
  simp only [models_iff,LogicalConnective.HomClass.map_imply,eval_constructibleRankTaggedGood s hr,
    rule,Semiformula.eval_allClosure]
  intro good e
  simp [guard,source,Semiformula.eval_substs,Semiformula.eval_lMap,hr,eval_inputData, evalP]
  intro marker below shape htx hty
  have h := ((good (e 0)).2 (e 1) marker).2 (e 2) (e 3) below
  rw [shape] at h
  cases negative <;> cases R <;>
    simpa [setRelCode,shape,htx,hty,standardStructure] using h

/-- On the right side of the compiled rule the open terms from slots
six and seven occur *literally* in the native primitive atom. -/
theorem ruleInstance_primitive {P : V} (hP : IsInternalSetFormula (∅ : V) (4 : V) P)
    (b : V) (negative : Bool) (R : Language.Set.Rel 2) :
    (nativeSetPredicateExpansion hP).ruleInstance b (primitive negative R) =
      (if negative then internalSetNRel else internalSetRel) (setRelCode 2 R)
        (b ‘ (6 : V)) (b ‘ (7 : V)) := by
  let v : Fin 2 → SyntacticSemiterm S₄ 8 := fun i ↦
    Rew.emb ((![#6,#7] : Fin 2 → ClosedSemiterm S₄ 8) i)
  cases negative
  · have h : (nativeSetPredicateExpansion hP).value ((primitive false R : Semisentence S₄ 8) : SyntacticSemiformula S₄ 8) =
        internalSetRel (setRelCode 2 R) (internalSetBvar (6 : V)) (internalSetBvar (7 : V)) :=
      nativeSetExpansion_value_rel (fun _ ↦ P) (fun i ↦ i.down ▸ hP) R v
    unfold NativeSetRelationAssignment.ruleInstance
    rw [h,internalSetSubst,internalSetSubstAt_rel zero_mem_ω]
    simp
  · have h : (nativeSetPredicateExpansion hP).value ((primitive true R : Semisentence S₄ 8) : SyntacticSemiformula S₄ 8) =
        internalSetNRel (setRelCode 2 R) (internalSetBvar (6 : V)) (internalSetBvar (7 : V)) :=
      nativeSetExpansion_value_nrel (fun _ ↦ P) (fun i ↦ i.down ▸ hP) R v
    unfold NativeSetRelationAssignment.ruleInstance
    rw [h,internalSetSubst,internalSetSubstAt_nrel zero_mem_ω]
    simp

/-- Both signed derivations under arbitrary assumptions Γ. The input is
a proof of term lookups and constructor/rank data, not disquotation. -/
theorem signed_equivalence {P b Γ : V} (hP : IsInternalSetFormula (∅ : V) (4 : V) P)
    (negative : Bool) (R : Language.Set.Rel 2)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ ((8 : ℕ) : V))
    (good : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (schematicPredicateStep constructibleRankTaggedGood P) Γ))
    (hg : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert ((nativeSetPredicateExpansion hP).ruleInstance b (guard negative R)) Γ)) :
    InternalSetSignedEquivalenceIn (internalSetZFAxioms : V) Γ
      ((nativeSetPredicateExpansion hP).ruleInstance b source)
      ((if negative then internalSetNRel else internalSetRel) (setRelCode 2 R) (b ‘ (6 : V)) (b ‘ (7 : V))) := by
  rw [← ruleInstance_primitive hP]
  let I := nativeSetPredicateExpansion hP
  have hΓ : IsInternalSetSequent Γ := good.sequent.subset (by intro x hx; simp [hx])
  have h := expandedSinglePredicateZF_replay hP (expandedZF_proves_rule negative R)
  rw [NativeSetRelationAssignment.value_sentence_imp] at h
  have hc := h.weaken (hΓ.insert (isInternalSetSequent_singleton_iff.mp h.sequent)) (by
    intro x hx; exact mem_insert.mpr (.inl (mem_singleton_iff.mp hx)))
  rw [schematicPredicateStep_eq _ hP] at good
  have hRule := hc.modusPonens_context good
  let D := primitive negative R
  let φ := guard negative R ➝ ((source ➝ D) ⋏ (D ➝ source))
  have hMat := I.apply_ruleInstance φ hRule hb
  dsimp only [φ] at hMat
  rw [I.ruleInstance_imp,I.ruleInstance_and,I.ruleInstance_imp,I.ruleInstance_imp] at hMat
  have heq := hMat.modusPonens_context hg
  exact ⟨heq.and_elim_left_context.imp_expand_context (I.ruleInstance_open source hb),
    heq.and_elim_right_context.imp_expand_context (I.ruleInstance_open D hb)⟩

end RankTaggedAtom
end LO.FirstOrder.SetTheory
