module

public import Foundation.FirstOrder.SetTheory.ConstructibleRankTaggedProofs
public import Foundation.FirstOrder.SetTheory.InternalSetSchematicProofIteration
public import Foundation.FirstOrder.SetTheory.InternalSetSatisfactionReplay

@[expose] public section
namespace LO.FirstOrder.SetTheory
local notation "S₄" => Language.setWithRelations (Language.SingleSetRelation 4)
local notation "ι" => Language.toSetWithRelations (Language.SingleSetRelation 4)

namespace SetSatisfactionNode

/-- Uniform layout ε,a,v,p,r,t,u, with a the rank marker, p the parent.
No typing assumptions on unused fields or assignments are needed. -/
def rankTaggedConstructor : SetSatisfactionNode → Semisentence ℒₛₑₜ 7
  | .rel => f“ε a v p r t u. !internalSetRel.dfn p r t u”
  | .nrel => f“ε a v p r t u. !internalSetNRel.dfn p r t u”
  | .verum => f“ε a v p r t u. !internalSetVerum.dfn p”
  | .falsum => f“ε a v p r t u. !internalSetFalsum.dfn p”
  | .and => f“ε a v p r t u. !internalSetAnd.dfn p t u”
  | .or => f“ε a v p r t u. !internalSetOr.dfn p t u”
  | .all => f“ε a v p r t u. !internalSetAll.dfn p u”
  | .exs => f“ε a v p r t u. !internalSetExs.dfn p u”

def rankTaggedGuard (k : SetSatisfactionNode) : Semisentence S₄ 7 :=
  let B := rankTaggedBelow.lMap ι
  let K := k.rankTaggedConstructor.lMap ι
  “ε a v p r t u. !rankTaggedRank ε a ∧ !B p a ∧ !K ε a v p r t u”

def rankTaggedSource : Semisentence S₄ 7 := “ε a v p r t u. !rankTaggedTruth ε v p”

/-- Both quantifier reducts retain the original free environment ε and
use the same candidate on the extended bound assignment. -/
def rankTaggedReduct : SetSatisfactionNode → Semisentence S₄ 7
  | .rel =>
    let AT := InternalSetAtomicTruth.dfn.lMap ι
    “ε a v p r t u. !AT ε v r t u”
  | .nrel =>
    let AT := InternalSetAtomicTruth.dfn.lMap ι
    “ε a v p r t u. ¬ !AT ε v r t u”
  | .verum => ⊤
  | .falsum => ⊥
  | .and => “ε a v p r t u. !rankTaggedTruth ε v t ∧ !rankTaggedTruth ε v u”
  | .or => “ε a v p r t u. !rankTaggedTruth ε v t ∨ !rankTaggedTruth ε v u”
  | .all =>
    let C := isConstructibleFormula.lMap ι
    let P := internalSetIntrinsicPrepend.dfn.lMap ι
    “ε a v p r t u. ∀ w, !C w → ∃ q, !P q w v ∧ !rankTaggedTruth ε q u”
  | .exs =>
    let C := isConstructibleFormula.lMap ι
    let P := internalSetIntrinsicPrepend.dfn.lMap ι
    “ε a v p r t u. ∃ w, !C w ∧ ∃ q, !P q w v ∧ !rankTaggedTruth ε q u”

def rankTaggedClause (k : SetSatisfactionNode) : Sentence S₄ :=
  ∀⁰* (k.rankTaggedGuard ➝ (rankTaggedSource ⭤ k.rankTaggedReduct))

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

private noncomputable def parentCode : SetSatisfactionNode → V → V → V → V
  | .rel,r,t,u => internalSetRel r t u
  | .nrel,r,t,u => internalSetNRel r t u
  | .verum,_,_,_ => internalSetVerum
  | .falsum,_,_,_ => internalSetFalsum
  | .and,_,t,u => internalSetAnd t u
  | .or,_,t,u => internalSetOr t u
  | .all,_,_,u => internalSetAll u
  | .exs,_,_,u => internalSetExs u

private theorem taggedGuard_eval (s : Structure S₄ V) (hr : s.lMap ι = standardStructure V)
    (e : Fin 7 → V) (k : SetSatisfactionNode) :
    Semiformula.Eval s e Empty.elim k.rankTaggedGuard ↔
      s.rel (Language.singleSetRelationSymbol 4) ![1,e 0,e 1,e 1] ∧ rank (e 3) ∈ e 1 ∧
      e 3 = k.parentCode (e 4) (e 5) (e 6) := by
  letI := s
  letI := rankTaggedRank_defined s hr
  have hBelow (f : Fin 2 → V) : Semiformula.Eval (standardStructure V) f Empty.elim rankTaggedBelow ↔
      rank (f 0) ∈ f 1 := by simp [rankTaggedBelow]
  cases k <;> simp [rankTaggedGuard,rankTaggedConstructor,parentCode,Semiformula.eval_substs,Semiformula.eval_lMap,hr,hBelow]

private theorem taggedReduct_eval (s : Structure S₄ V) (hr : s.lMap ι = standardStructure V)
    (e : Fin 7 → V) (k : SetSatisfactionNode) :
    Semiformula.Eval s e Empty.elim k.rankTaggedReduct ↔ nativePartialTruthStep IsConstructible (e 0)
      (fun v p ↦ s.rel (Language.singleSetRelationSymbol 4) ![0,e 0,v,p]) (e 2)
        (k.parentCode (e 4) (e 5) (e 6)) := by
  letI := s
  letI := rankTaggedTruth_defined s hr
  cases k <;> simp [rankTaggedReduct,parentCode,Semiformula.eval_substs,Semiformula.eval_lMap,hr,eval_isConstructibleFormula]

/-- The constructor rules are theorems in the expanded object theory.
They do not use set-carrier satisfaction for class truth. -/
theorem expandedZF_proves_rankTaggedClause (k : SetSatisfactionNode) :
    (expandedSetZFAxioms (Language.SingleSetRelation 4)).toTheory ⊢
      constructibleRankTaggedGood ➝ k.rankTaggedClause := by
  apply expandedSetZF_provable_of_models.{0} _
  intro M _ _ s _ _ _ _ hr
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  letI := rankTaggedTruth_defined s hr
  simp only [models_iff,LogicalConnective.HomClass.map_imply,eval_constructibleRankTaggedGood s hr,
    rankTaggedClause,Semiformula.eval_allClosure]
  intro hG e
  have he : Semiformula.Eval s e Empty.elim rankTaggedSource ↔
      s.rel (Language.singleSetRelationSymbol 4) ![0,e 0,e 2,e 3] := by simp [rankTaggedSource]
  simp only [LogicalConnective.HomClass.map_iff,LogicalConnective.Prop.iff_eq,
    taggedGuard_eval s hr,taggedReduct_eval s hr,he]
  rintro ⟨hm,hb,hp⟩
  have h := ((hG (e 0)).2 (e 1) hm).2 (e 2) (e 3) hb
  rwa [← hp]

/-- Replay against the actual native relation code, with no external
depth bound on that code. -/
theorem nativeZFProvable_rankTaggedClause_imp (k : SetSatisfactionNode) {R : V}
    (hR : IsInternalSetFormula (∅ : V) (4 : V) R) :
    InternalSetZFProvable (internalSetImp (schematicPredicateStep constructibleRankTaggedGood R)
      (schematicPredicateStep k.rankTaggedClause R)) := by
  have h := expandedSinglePredicateZF_replay hR (expandedZF_proves_rankTaggedClause k)
  rw [NativeSetRelationAssignment.value_sentence_imp] at h
  simpa only [schematicPredicateStep_eq _ hR] using h

theorem nativeZFProvable_rankTaggedClause (k : SetSatisfactionNode) {R : V}
    (hR : IsInternalSetFormula (∅ : V) (4 : V) R)
    (good : InternalSetZFProvable (schematicPredicateStep constructibleRankTaggedGood R)) :
    InternalSetZFProvable (schematicPredicateStep k.rankTaggedClause R) :=
  (nativeZFProvable_rankTaggedClause_imp k hR).modusPonens good

theorem zf_proves_rankTaggedClause_replay (k : SetSatisfactionNode) :
    𝗭𝗙 ⊢ schematicZFReplaySentence (constructibleRankTaggedGood ➝ k.rankTaggedClause) :=
  zf_proves_schematicZFReplaySentence (expandedZF_proves_rankTaggedClause k)

end SetSatisfactionNode
end LO.FirstOrder.SetTheory
