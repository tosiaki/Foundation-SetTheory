module

public import Foundation.FirstOrder.SetTheory.InternalSetRealizedSchemaAssignment
public import Foundation.FirstOrder.SetTheory.InternalSetRelativizedBinderTransportStep
public import Foundation.FirstOrder.SetTheory.ConstructibleRowTruth

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation
namespace RankTaggedSchema
local notation "S₄" => Language.setWithRelations (Language.SingleSetRelation 4)
local notation "ι" => Language.toSetWithRelations (Language.SingleSetRelation 4)

/-- In the open matrix the witness v is bound variable zero, before
the terms naming the entries of its object assignment. -/
def tupleSlots {m n : ℕ} (x : Fin m → Fin n) : Fin (m+1) → Fin (n+1) :=
  Fin.cases 0 (fun j ↦ (x j).succ)

def graph {m n : ℕ} (x : Fin m → Fin n) : Semisentence S₄ (n+1) :=
  Rew.subst (fun i ↦ (.bvar (tupleSlots x i) : ClosedSemiterm S₄ (n+1))) ▹ ((quoteNativeTuple.dfn m).lMap ι)

def test {n : ℕ} (ε p : Fin n) : Semisentence S₄ (n+1) :=
  Rew.subst (fun i ↦ (.bvar ((![ε.succ,0,p.succ] : Fin 3 → Fin (n+1)) i) : ClosedSemiterm S₄ (n+1))) ▹ rankTaggedTruth

def schema {m n : ℕ} (ε p : Fin n) (x : Fin m → Fin n) : Semisentence S₄ n :=
  ∃⁰ (graph x ⋏ test ε p)

theorem unary_shape : schema 0 2 (![1] : Fin 1 → Fin 3) = rankTaggedSchemaUnary := by
  have A : (fun i ↦ (.bvar (tupleSlots (![1] : Fin 1 → Fin 3) i) : ClosedSemiterm S₄ 4)) = ![#0,#2] := Matrix.fun_eq_vec_two
  have B : (fun i ↦ (.bvar ((![(0 : Fin 3).succ,0,(2 : Fin 3).succ] : Fin 3 → Fin 4) i) : ClosedSemiterm S₄ 4)) = ![#1,#0,#3] := Matrix.fun_eq_vec_three
  unfold schema graph test
  rw [A,B]
  rfl

theorem binary_shape : schema 0 3 (![1,2] : Fin 2 → Fin 4) = rankTaggedSchemaBinary := by
  have A : (fun i ↦ (.bvar (tupleSlots (![1,2] : Fin 2 → Fin 4) i) : ClosedSemiterm S₄ 5)) = ![#0,#2,#3] := Matrix.fun_eq_vec_three
  have B : (fun i ↦ (.bvar ((![(0 : Fin 4).succ,0,(3 : Fin 4).succ] : Fin 3 → Fin 5) i) : ClosedSemiterm S₄ 5)) = ![#1,#0,#4] := Matrix.fun_eq_vec_three
  unfold schema graph test
  rw [A,B]
  rfl

theorem expandedZF_graph_total {m n : ℕ} (x : Fin m → Fin n) :
    (expandedSetZFAxioms (Language.SingleSetRelation 4)).toTheory ⊢ ∀⁰* (∃⁰ graph x) := by
  apply expandedSetZF_provable_of_models.{0} _
  intro M _ _ s _ _ _ _ hr
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  simp [models_iff,graph,Semiformula.eval_substs,Semiformula.eval_lMap,hr,tupleSlots]

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]
local notation "Term" => IsInternalSetTerm (ω : V) (0 : V)
local notation "sf" => internalSetTermFreeShift
local notation "z" => internalSetFvar (0 : V)

theorem open_graph {m n : ℕ} {R : V} (hR : IsInternalSetFormula (∅ : V) (4 : V) R) (x : Fin m → Fin n)
    (b : Fin n → V) (hb : ∀ j, Term (b j)) :
    internalSetSyntacticFree ((nativeSetPredicateExpansion hR).ruleBinder b (graph x)) =
      nativeRuleInstance (quoteNativeTuple (z :> fun j ↦ sf (b (x j)))) (quoteNativeTuple.dfn m) := by
  let I := nativeSetPredicateExpansion hR
  rw [I.ruleBinder_open b hb,graph,I.ruleInstance_select _ (openedRuleTuple_typed hb)]
  have tuple : (fun i ↦ openedRuleTuple b (tupleSlots x i)) = (z :> fun j ↦ sf (b (x j))) := by
    funext i; exact Fin.cases rfl (fun _ ↦ rfl) i
  rw [tuple]
  exact nativeSetExpansion_ruleInstance_pure _ (fun i ↦ i.down ▸ hR) _ _

theorem open_test {n : ℕ} {a : V} (ha : a ∈ (ω : V)) (ε p : Fin n) (b : Fin n → V) (hb : ∀ j, Term (b j)) :
    internalSetSyntacticFree ((nativeSetPredicateExpansion (constructibleTruthRow_typed ha)).ruleBinder b (test ε p)) =
      constructibleRowTruth a (sf (b ε)) z (sf (b p)) := by
  let I := nativeSetPredicateExpansion (constructibleTruthRow_typed ha)
  rw [I.ruleBinder_open b hb,test]
  exact SetSatisfactionNode.ruleInstance_rowTruth ha (openedRuleTuple b) (openedRuleTuple_typed hb) ε.succ 0 p.succ

/-- Any finite tuple may serve as the new bound assignment without
specifying a name for that tuple. The case proof sees its literal tuple
graph under a fresh witness; the target is shifted once. -/
theorem eliminate_tuple {m n : ℕ} {a Γ Q : V} (ha : a ∈ (ω : V)) (ε p : Fin n) (x : Fin m → Fin n)
    (b : Fin n → V) (hb : ∀ j, Term (b j)) (hΓ : IsInternalSetSequent Γ) (hQ : IsInternalSetOpenFormula Q)
    (ih : let g := nativeRuleInstance (quoteNativeTuple (z :> fun j ↦ sf (b (x j)))) (quoteNativeTuple.dfn m)
      InternalSetSignedEquivalenceIn (internalSetZFAxioms : V) (insert (internalSetNeg g) (internalSetShiftSequent Γ))
        (constructibleRowTruth a (sf (b ε)) z (sf (b p))) (internalSetSyntacticShift Q)) :
    InternalSetSignedEquivalenceIn (internalSetZFAxioms : V) Γ
      ((nativeSetPredicateExpansion (constructibleTruthRow_typed ha)).ruleInstance (quoteNativeTuple b) (schema ε p x)) Q := by
  let hR := constructibleTruthRow_typed ha
  let I := nativeSetPredicateExpansion hR
  have h := expandedSinglePredicateZF_replay hR (expandedZF_graph_total x)
  have hc := h.weaken (hΓ.insert (isInternalSetSequent_singleton_iff.mp h.sequent)) (by
    intro y hy; exact mem_insert.mpr (.inl (mem_singleton_iff.mp hy)))
  have he := I.apply_ruleInstance (∃⁰ graph x) hc (quoteNativeTuple_mem_function b (fun j ↦ mem_internalSetTerms.mpr (hb j)))
  rw [I.ruleInstance_exs] at he
  rw [schema,I.ruleInstance_exs,I.ruleBinder_and]
  apply InternalSetSignedEquivalenceIn.exs_total_graph (I.ruleBinder_typed hb _) (I.ruleBinder_typed hb _) hQ he
  rw [open_graph hR x b hb,open_test ha ε p b hb]
  exact ih

end RankTaggedSchema
end LO.FirstOrder.SetTheory
