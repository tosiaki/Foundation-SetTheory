module

public import Foundation.FirstOrder.SetTheory.ConstructibleRowSchemaGuards
public import Foundation.FirstOrder.SetTheory.ConstructibleRowAtomCertificates

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation
local notation "S₄" => Language.setWithRelations (Language.SingleSetRelation 4)
local notation "ι" => Language.toSetWithRelations (Language.SingleSetRelation 4)

/-- The fixed Separation template, with its hole filled by the unary
row projection. Slots are the free environment, rank marker and body code. -/
def rankTaggedSeparationAt : Semisentence S₄ 3 :=
  let C := isConstructibleFormula.lMap ι
  “ε a p. ∀ X, !C X → ∃ Y, !C Y ∧ ∀ z, !C z →
    (z ∈ Y ↔ (z ∈ X ∧ !rankTaggedSchemaUnary ε z p))”

/-- The premise is global unique existence in L, not functionality just
on X. This is the premise of the project's actual Replacement template. -/
def rankTaggedReplacementAt : Semisentence S₄ 3 :=
  let C := isConstructibleFormula.lMap ι
  let B := rankTaggedSchemaBinary
  let F : Semisentence S₄ 3 := “ε a p. ∀ x, !C x → ∃ y, !C y ∧
    (!B ε x y p ∧ ∀ z, !C z → (!B ε x z p → z = y))”
  let S : Semisentence S₄ 3 := “ε a p. ∀ X, !C X → ∃ Y, !C Y ∧ ∀ y, !C y →
    (y ∈ Y ↔ ∃ x, !C x ∧ (x ∈ X ∧ !B ε x y p))”
  F ➝ S

namespace RankTaggedSchema

def matrix (replacement : Bool) : Semisentence S₄ 3 :=
  if replacement then rankTaggedReplacementAt else rankTaggedSeparationAt

def arity (replacement : Bool) : ℕ := if replacement then 2 else 1

private def M : Semisentence S₄ 3 :=
  Rew.subst (fun i ↦ (.bvar ((![0,1] : Fin 2 → Fin 3) i) : ClosedSemiterm S₄ 3)) ▹ rankTaggedRank
private def E : Semisentence ℒₛₑₜ 3 := projectRuleFormula ![0] nativeSchemaEnvironmentFormula
private def P (n : ℕ) : Semisentence ℒₛₑₜ 3 := projectRuleFormula ![2] (nativeSchemaBodyFormula n)
private def B : Semisentence ℒₛₑₜ 3 := projectRuleFormula ![2,1] rankTaggedBelow

private def rule (repl : Bool) : Semisentence S₄ 3 :=
  M ➝ (E.lMap ι ➝ ((P (arity repl)).lMap ι ➝ (B.lMap ι ➝ matrix repl)))

private theorem rule_provable (repl : Bool) :
    (expandedSetZFAxioms (Language.SingleSetRelation 4)).toTheory ⊢ constructibleRankTaggedSchemas ➝ ∀⁰* (rule repl) := by
  apply expandedSetZF_provable_of_models.{0} _
  intro V _ _ s _ _ _ _ hstd
  letI : V ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (V ⊧ₘ* 𝗭𝗙))
  letI : Fact (s.lMap ι = standardStructure V) := ⟨hstd⟩
  letI := rankTaggedRank_defined s hstd
  letI := rankTaggedTruth_defined s hstd
  let rel := s.rel (Language.singleSetRelationSymbol 4)
  letI : ℒₛₑₜ-predicate[V] IsConstructible via isConstructibleFormula :=
    ⟨fun e ↦ eval_isConstructibleFormula e Empty.elim⟩
  letI : ℒₛₑₜ-relation[V] (fun p a ↦ rank p ∈ a) via rankTaggedBelow := ⟨fun e ↦ by simp [rankTaggedBelow]⟩
  letI : S₄-relation₃[V] (fun ε x p ↦ rel ![0,ε,quoteNativeTuple ![x],p]) via rankTaggedSchemaUnary :=
    ⟨fun e ↦ by
      have h : (fun _ : Fin 1 ↦ e 1) = ![e 1] := Matrix.fun_eq_vec_one
      simp [rankTaggedSchemaUnary,rel,h]⟩
  letI : S₄-relation₄[V] (fun ε x y p ↦ rel ![0,ε,quoteNativeTuple ![x,y],p]) via rankTaggedSchemaBinary :=
    ⟨fun e ↦ by
      have h (v : V) : (fun i : Fin 2 ↦ Semiterm.val s (v :> e) Empty.elim (![ #2, #3 ] i)) = ![e 1,e 2] := Matrix.fun_eq_vec_two
      simp [rankTaggedSchemaBinary,rel,h]⟩
  simp only [models_iff,LogicalConnective.HomClass.map_imply,eval_constructibleRankTaggedSchemas hstd,Semiformula.eval_allClosure]
  intro H e
  cases repl
  · simp [rule,M,E,P,B,projectRuleFormula,arity,matrix,rankTaggedSeparationAt,Semiformula.eval_substs,
      Semiformula.eval_lMap,hstd]
    intro hm he heL hp hr X hX
    obtain ⟨Y,hY,h⟩ := (H _ _ hm he heL X hX).1 _ hp hr
    exact ⟨Y,hY,fun z _ ↦ h z⟩
  · simp [rule,M,E,P,B,projectRuleFormula,arity,matrix,rankTaggedReplacementAt,Semiformula.eval_substs,
      Semiformula.eval_lMap,hstd]
    intro hm he heL hp hr unique X hX
    obtain ⟨Y,hY,h⟩ := (H _ _ hm he heL X hX).2 _ hp hr (fun x hx y z hy hz hxy hxz ↦ by
      obtain ⟨w,_,_,hw⟩ := unique x (hX.mem hx)
      exact (hw y hy hxy).trans (hw z hz hxz).symm)
    refine ⟨Y,hY,fun y hy ↦ ?_⟩
    constructor
    · intro hmem
      obtain ⟨x,hx,hxy⟩ := ((h y).mp hmem).2
      exact ⟨x,hX.mem hx,hx,hxy⟩
    · rintro ⟨x,_,hx,hxy⟩
      exact (h y).mpr ⟨hy,x,hx,hxy⟩

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]
local notation "Term" => IsInternalSetTerm (ω : V) (0 : V)
local notation "Proves" => InternalSetTaitProvable (internalSetZFAxioms : V)

/-- The actual row supplies a derivation of the entire guarded outer schema
matrix at the given environment and body code. Its schema-typing and rank
guards are proved here, not assumed as native provability oracles. -/
theorem matrix_proof (repl : Bool) {a ca c ε A p Γ : V}
    (ha : a ∈ (ω : V)) (hca : internalSetHFDecode ca = a)
    (hp : IsInternalSetFormula (ω : V) (arity repl : V) (internalSetHFDecode c))
    (hRank : rank (internalSetHFDecode c) ∈ a)
    (hε : Term ε) (hA : Term A) (hP : Term p)
    (hNA : RowHFNameIn Γ A ca) (hNP : RowHFNameIn Γ p c)
    (env : Proves (insert (nativeRuleAt ![ε] nativeSchemaEnvironmentFormula) Γ)) :
    Proves (insert ((nativeSetPredicateExpansion (constructibleTruthRow_typed ha)).ruleInstance
      (quoteNativeTuple ![ε,A,p]) (matrix repl)) Γ) := by
  let w : Fin 3 → V := ![ε,A,p]
  have hw : ∀ j, Term (w j) := by
    simpa only [w,Fin.forall_fin_succ,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.forall_fin_zero,and_true]
      using And.intro hε (And.intro hA hP)
  have ht j := mem_internalSetTerms.mpr (hw j)
  have hb := quoteNativeTuple_mem_function w ht
  let hR := constructibleTruthRow_typed ha
  let I := nativeSetPredicateExpansion hR
  have hΓ := hNA.sequent.subset (show Γ ⊆ insert _ Γ by intro u hu; simp [hu])
  have liftProof {D : V} (h : InternalSetTaitProvable (internalSetZFAxioms : V) {D}) : Proves (insert D Γ) :=
    h.weaken (hΓ.insert (isInternalSetSequent_singleton_iff.mp h.sequent))
      (by intro u hu; exact mem_insert.mpr (.inl (mem_singleton_iff.mp hu)))
  have ruleProof := expandedSinglePredicateZF_replay hR (rule_provable repl)
  rw [NativeSetRelationAssignment.value_sentence_imp] at ruleProof
  have schemaProof : InternalSetZFProvable (schematicPredicateStep constructibleRankTaggedSchemas (constructibleTruthRow a)) :=
    (nativeZFProvable_constructibleRankIteration_certificates ha).2
  rw [schematicPredicateStep_eq _ hR] at schemaProof
  have h := I.apply_ruleInstance (rule repl) ((liftProof ruleProof).modusPonens_context (liftProof schemaProof)) hb
  dsimp only [rule] at h
  rw [I.ruleInstance_imp,I.ruleInstance_imp,I.ruleInstance_imp,I.ruleInstance_imp] at h
  have hm := (constructibleTruthRow_exact ha).ruleInstance_context_hf hR ha hca hε hA hNA
  have hm' : I.ruleInstance (quoteNativeTuple w) M = I.ruleInstance (quoteNativeTuple ![ε,A]) rankTaggedRank := by
    apply I.ruleInstance_project (![0,1] : Fin 2 → Fin 3) rankTaggedRank hb (quoteNativeTuple_mem_function _
      (by simpa [Fin.forall_fin_succ] using And.intro (mem_internalSetTerms.mpr hε) (mem_internalSetTerms.mpr hA)))
    intro i
    rw [quoteNativeTuple_value,quoteNativeTuple_value]
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ Fin.elim0 k) j) i
  have pure {k : ℕ} (σ : Fin k → Fin 3) (φ : Semisentence ℒₛₑₜ k) :
      I.ruleInstance (quoteNativeTuple w) ((projectRuleFormula σ φ).lMap ι) = nativeRuleAt (w ∘ σ) φ := by
    have H : I.ruleInstance (quoteNativeTuple w) ((projectRuleFormula σ φ).lMap ι) =
        nativeRuleInstance (quoteNativeTuple w) (projectRuleFormula σ φ) :=
      nativeSetExpansion_ruleInstance_pure (fun _ ↦ constructibleTruthRow a) (fun i ↦ i.down ▸ hR) _ _
    rw [H,quoteNativeTuple_eq_quoteInternalAssignment w ht]
    exact nativeRuleAt_project w hw σ φ
  have E' : w ∘ (![0] : Fin 1 → Fin 3) = ![ε] := Matrix.fun_eq_vec_one
  have P' : w ∘ (![2] : Fin 1 → Fin 3) = ![p] := Matrix.fun_eq_vec_one
  have B' : w ∘ (![2,1] : Fin 2 → Fin 3) = ![p,A] := Matrix.fun_eq_vec_two
  unfold E P B at h
  rw [hm',pure,pure,pure,E',P',B'] at h
  let W : Fin 2 → V := ![p,A]
  have hW : ∀ i, W i ∈ internalSetTerms (ω : V) 0 := by
    simpa [W,Fin.forall_fin_succ] using And.intro (mem_internalSetTerms.mpr hP) (mem_internalSetTerms.mpr hA)
  have z : (quoteInternalAssignment _ W) ‘ (0 : V) = p := quoteInternalAssignment_value W hW 0
  have o : (quoteInternalAssignment _ W) ‘ (1 : V) = A := quoteInternalAssignment_value W hW 1
  have hB := nativeRuleInstance_rankTaggedBelow_of_names ha hRank rfl hca (quoteInternalAssignment_valid W hW).2 hΓ
    (z.symm ▸ hNP) (o.symm ▸ hNA)
  exact (((h.modusPonens_context hm).modusPonens_context env).modusPonens_context
    (rowSchemaBody_of_name (arity repl) hP hp hNP)).modusPonens_context hB

end RankTaggedSchema
end LO.FirstOrder.SetTheory
