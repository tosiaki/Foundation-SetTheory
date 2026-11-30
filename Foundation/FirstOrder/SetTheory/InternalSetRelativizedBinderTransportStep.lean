module

public import Foundation.FirstOrder.SetTheory.InternalSetRelativizedBinderTransportReadback
public import Foundation.FirstOrder.SetTheory.InternalSetRelativizedBinderTransportGraph

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

namespace NativeSetRelationAssignment
variable {L : Language} [L.Relational] (I : NativeSetRelationAssignment L V)

theorem ruleBinder_and {n : ℕ} (b : Fin n → V) (φ ψ : Semisentence L (n+1)) :
    I.ruleBinder b (φ ⋏ ψ) = internalSetAnd (I.ruleBinder b φ) (I.ruleBinder b ψ) := by
  unfold ruleBinder
  change internalSetSubstAt (ω : V) 0 (quoteNativeTuple b) internalSetFreeIdentityMap 1
    (I.value (Rew.emb ▹ (φ ⋏ ψ))) = _
  rw [LogicalConnective.HomClass.map_and]
  exact internalSetSubstAt_and (ofNat_mem_ω 1)

theorem ruleBinder_typed {n : ℕ} {b : Fin n → V} (hb : ∀ i, IsInternalSetTerm (ω : V) 0 (b i))
    (φ : Semisentence L (n+1)) : IsInternalSetFormula (ω : V) (1 : V) (I.ruleBinder b φ) := by
  have h := I.ruleInstance_open (∃⁰ φ) (quoteNativeTuple_mem_function _ (fun i ↦ mem_internalSetTerms.mpr (hb i)))
  rw [I.ruleInstance_exs] at h
  exact (isInternalSetFormula_exs_iff.mp h).2

end NativeSetRelationAssignment

namespace RankTaggedBinder
local notation "S₄" => Language.setWithRelations (Language.SingleSetRelation 4)
local notation "ι" => Language.toSetWithRelations (Language.SingleSetRelation 4)
local notation "G" => quoteSetSemisentence (V := V) isConstructibleFormula

/-- Exactly the outer and inner eigenvariable contexts; prepend itself is
not assumed constructible, and the old side formulas are shifted twice. -/
noncomputable def outerContext (Γ : V) : V :=
  insert (internalSetNeg (internalSetSyntacticFree G)) (internalSetShiftSequent Γ)

noncomputable def graphAt (b : Fin 7 → V) : V :=
  nativeRuleInstance (quoteNativeTuple ![internalSetFvar (0 : V),internalSetTermFreeShift (internalSetFvar (0 : V)),
    internalSetTermFreeShift (internalSetTermFreeShift (b 2))]) internalSetIntrinsicPrepend.dfn

noncomputable def innerContext (Γ : V) (b : Fin 7 → V) : V :=
  insert (internalSetNeg (graphAt b)) (internalSetShiftSequent (outerContext Γ))

noncomputable def childAt (R : V) (b : Fin 7 → V) : V :=
  internalSetPredicateCall ω 0 (schematicPredicateStep rankTaggedTruth R)
    ![internalSetTermFreeShift (internalSetTermFreeShift (b 0)),internalSetFvar (0 : V),
      internalSetTermFreeShift (internalSetTermFreeShift (b 6))]

private theorem graph_total :
    (expandedSetZFAxioms (Language.SingleSetRelation 4)).toTheory ⊢ ∀⁰* (∃⁰ graph) := by
  apply expandedSetZF_provable_of_models.{0} _
  intro M _ _ s _ _ _ _ hr
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  simp [models_iff,graph,Semiformula.eval_lMap,hr,Semiformula.eval_substs]

theorem test_open {R : V} (hR : IsInternalSetFormula (∅ : V) (4 : V) R)
    (b : Fin 7 → V) (hb : ∀ i, IsInternalSetTerm (ω : V) 0 (b i)) :
    (nativeSetPredicateExpansion hR).ruleInstance (quoteNativeTuple (openedRuleTuple b)) test =
      internalSetSyntacticFree G := by
  let I := nativeSetPredicateExpansion hR
  let W := openedRuleTuple b
  let σ : Fin 1 → Fin 8 := ![0]
  have A : (fun i ↦ (.bvar (σ i) : ClosedSemiterm S₄ 8)) = ![#0] := Matrix.fun_eq_vec_one
  have B : (fun i ↦ W (σ i)) = ![internalSetFvar (0 : V)] := Matrix.fun_eq_vec_one
  have h := I.ruleInstance_select W (openedRuleTuple_typed hb) σ (isConstructibleFormula.lMap ι)
  rw [A,B] at h
  apply h.trans
  rw [show I.ruleInstance (quoteNativeTuple ![internalSetFvar (0 : V)]) (isConstructibleFormula.lMap ι) =
    nativeRuleInstance (quoteNativeTuple ![internalSetFvar (0 : V)]) isConstructibleFormula from
    nativeSetExpansion_ruleInstance_pure _ (fun i ↦ i.down ▸ hR) _ _]
  have ht : IsInternalSetTerm (ω : V) 0 (internalSetFvar (0 : V)) := isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩
  have hG := isInternalSetFormula_quoteSetSemisentence (∅ : V) isConstructibleFormula
  apply internalSetSubst_eq_of_agree hG zero_mem_ω zero_mem_ω
    (quoteNativeTuple_mem_function ![internalSetFvar (0 : V)] (fun i ↦ by simp [mem_internalSetTerms.mpr ht]))
    (internalSetBoundSingletonMap_mem_function ht) internalSetFreeIdentityMap_mem_function internalSetFreeShiftMap_mem_function
    (empty_subset _) (empty_subset _) _ (fun _ e ↦ (not_mem_empty e).elim)
  intro i hi
  have hi' : i = (0 : V) := by simpa only [cast_one_def,one_def,mem_singleton_iff,zero_def] using hi
  subst i
  rw [internalSetBoundSingletonMap_value]
  exact quoteNativeTuple_value ![internalSetFvar (0 : V)] 0

/-- Once the fresh assignment is introduced, the actual child rule is the
recursive premise. Eliminating that witness works in the outer guarded
context and leaves the caller's native side sequent intact. -/
theorem witnesses_transport {R Γ q : V} (hR : IsInternalSetFormula (∅ : V) (4 : V) R)
    (b : Fin 7 → V) (hb : ∀ i, IsInternalSetTerm (ω : V) 0 (b i)) (hΓ : IsInternalSetSequent Γ)
    (hq : IsInternalSetOpenFormula q)
    (ih : InternalSetSignedEquivalenceIn (internalSetZFAxioms : V) (innerContext Γ b) (childAt R b) (internalSetSyntacticShift q)) :
    InternalSetSignedEquivalenceIn (internalSetZFAxioms : V) (outerContext Γ)
      (internalSetExs ((nativeSetPredicateExpansion hR).ruleBinder (openedRuleTuple b) (graph ⋏ child))) q := by
  let I := nativeSetPredicateExpansion hR
  let W := openedRuleTuple b
  have hW := openedRuleTuple_typed hb
  have hO : IsInternalSetSequent (outerContext Γ) :=
    hΓ.shift.insert ((isInternalSetFormula_quoteSetSemisentence (ω : V) isConstructibleFormula).syntacticFree.neg)
  have h := expandedSinglePredicateZF_replay hR graph_total
  have hc := h.weaken (hO.insert (isInternalSetSequent_singleton_iff.mp h.sequent)) (by
    intro x hx; exact mem_insert.mpr (.inl (mem_singleton_iff.mp hx)))
  have he := I.apply_ruleInstance (∃⁰ graph) hc (quoteNativeTuple_mem_function W (fun i ↦ mem_internalSetTerms.mpr (hW i)))
  rw [I.ruleInstance_exs] at he
  rw [I.ruleBinder_and]
  apply InternalSetSignedEquivalenceIn.exs_total_graph (I.ruleBinder_typed hW graph) (I.ruleBinder_typed hW child) hq he
  have hRead := open_witness hR b hb
  change internalSetSyntacticFree (I.ruleBinder W (graph ⋏ child)) = internalSetAnd (graphAt b) (childAt R b) at hRead
  rw [I.ruleBinder_and] at hRead
  have hF (x y : V) : internalSetSyntacticFree (internalSetAnd x y) = internalSetAnd (internalSetSyntacticFree x) (internalSetSyntacticFree y) :=
    internalSetSubstAt_and zero_mem_ω
  rw [hF] at hRead
  have eqs := kpair_iff.mp (kpair_iff.mp hRead).2
  rw [eqs.1,eqs.2]
  exact ih

/-- Boolean flags only choose the already existing dual quantifier
constructors; the entire witness-handling argument is shared. -/
inductive Kind | all | exs

def Kind.node : Kind → SetSatisfactionNode | .all => .all | .exs => .exs

noncomputable def Kind.quant (k : Kind) (p : V) : V :=
  match k with | .all => internalSetAll p | .exs => internalSetExs p

/-- Native signed disquotation for either quantified *reduct*. The only
recursive comparison is the actual child call, below two fresh binders.
The right side is literal substitution in the original L-relativized code. -/
theorem reduct_transport (k : Kind) {R Γ X n p d f : V}
    (hR : IsInternalSetFormula (∅ : V) (4 : V) R)
    (b : Fin 7 → V) (hb : ∀ i, IsInternalSetTerm (ω : V) 0 (b i)) (hΓ : IsInternalSetSequent Γ)
    (hp : IsInternalSetFormula X (succ n) p)
    (hd : d ∈ internalSetTerms (ω : V) (0 : V) ^ n) (hf : f ∈ internalSetTerms (ω : V) (0 : V) ^ X)
    (ih : InternalSetSignedEquivalenceIn (internalSetZFAxioms : V) (innerContext Γ b) (childAt R b)
      (internalSetSyntacticShift (internalSetSubst (ω : V) 0 (internalSetOpenedBoundMap d) (internalSetOpenedFreeMap f)
        (internalSetRelativize G p)))) :
    InternalSetSignedEquivalenceIn (internalSetZFAxioms : V) Γ
      ((nativeSetPredicateExpansion hR).ruleInstance (quoteNativeTuple b) k.node.rankTaggedReduct)
      (internalSetSubst (ω : V) 0 d f (internalSetRelativize G (k.quant p))) := by
  let I := nativeSetPredicateExpansion hR
  let W := openedRuleTuple b
  have g := isInternalSetFormula_quoteSetSemisentence (∅ : V) isConstructibleFormula
  have go := isInternalSetFormula_quoteSetSemisentence (ω : V) isConstructibleFormula
  have hm := internalSetRelativizedBinderBody_formula g hp hd hf
  have hOpen := internalSetRelativizedBinderBody_open g hp hd hf
  rw [← hOpen] at ih
  have hw := witnesses_transport hR b hb hΓ hm.syntacticFree ih
  have ht := test_open hR b hb
  cases k with
  | all =>
    change InternalSetSignedEquivalenceIn _ _ (I.ruleInstance _ SetSatisfactionNode.all.rankTaggedReduct) (internalSetSubst _ _ _ _ (internalSetRelativize _ (internalSetAll p)))
    rw [all_shape,I.ruleInstance_all,internalSetRelativized_all_subst g hp hd]
    apply InternalSetSignedEquivalenceIn.all (I.ruleBinder_typed hb _) (isInternalSetFormula_or_iff.mpr ⟨go.neg,hm⟩) hΓ
    rw [open_all hR b hb,ht]
    have hF (x y : V) : internalSetSyntacticFree (internalSetOr x y) = internalSetOr (internalSetSyntacticFree x) (internalSetSyntacticFree y) :=
      internalSetSubstAt_or zero_mem_ω
    rw [hF,internalSetSyntacticFree_neg go]
    exact hw.disj_guard go.syntacticFree
  | exs =>
    change InternalSetSignedEquivalenceIn _ _ (I.ruleInstance _ SetSatisfactionNode.exs.rankTaggedReduct) (internalSetSubst _ _ _ _ (internalSetRelativize _ (internalSetExs p)))
    rw [exs_shape,I.ruleInstance_exs,internalSetRelativized_exs_subst g hp hd]
    apply InternalSetSignedEquivalenceIn.exs (I.ruleBinder_typed hb _) (isInternalSetFormula_and_iff.mpr ⟨go,hm⟩) hΓ
    rw [open_exs hR b hb,ht]
    have hF (x y : V) : internalSetSyntacticFree (internalSetAnd x y) = internalSetAnd (internalSetSyntacticFree x) (internalSetSyntacticFree y) :=
      internalSetSubstAt_and zero_mem_ω
    rw [hF]
    exact hw.conj_guard go.syntacticFree

end RankTaggedBinder
end LO.FirstOrder.SetTheory
