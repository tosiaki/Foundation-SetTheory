module

public import Foundation.FirstOrder.SetTheory.ConstructibleRankTaggedContext
public import Foundation.FirstOrder.SetTheory.InternalSetRankGuardReplay

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation
local notation "S₄" => Language.setWithRelations (Language.SingleSetRelation 4)
local notation "ι" => Language.toSetWithRelations (Language.SingleSetRelation 4)
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Project an expanded rule before or after specializing its relation slots,
even when the relation bodies and open terms are nonstandard. -/
theorem NativeSetRelationAssignment.ruleInstance_project {L : Language} [L.Relational]
    (I : NativeSetRelationAssignment L V) {n m : ℕ} (σ : Fin n → Fin m)
    (φ : Semisentence L n) {b a : V}
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (m : V))
    (ha : a ∈ internalSetTerms (ω : V) (0 : V) ^ (n : V))
    (hRead : ∀ i : Fin n, b ‘ ((σ i).val : V) = a ‘ (i.val : V)) :
    I.ruleInstance b (Rew.subst (fun i ↦ (.bvar (σ i) : ClosedSemiterm L m)) ▹ φ) =
      I.ruleInstance a φ := by
  unfold NativeSetRelationAssignment.ruleInstance
  rw [Semiformula.coe_subst_eq_subst_coe]
  change internalSetSubst _ _ _ _ (I.value (Rew.subst (fun i ↦ #(σ i)) ▹ (φ : SyntacticSemiformula L n))) = _
  rw [I.value_boundRename]
  exact internalSetSubst_boundRename_project σ (I.value_formula _) hb ha hRead

/-- A pure set-language rule may be supplied directly in a native
expanded derivation: its underlying formula is literally unchanged. -/
theorem nativeSetExpansion_ruleInstance_pure {E : ℕ → Type}
    (P : {r : ℕ} → E r → V) (hP : ∀ {r} (z : E r), IsInternalSetFormula (∅ : V) (r : V) (P z))
    {n : ℕ} (b : V) (φ : Semisentence ℒₛₑₜ n) :
    (nativeSetExpansion P hP).ruleInstance b (φ.lMap (Language.toSetWithRelations E)) =
      nativeRuleInstance b φ := by
  unfold NativeSetRelationAssignment.ruleInstance nativeRuleInstance
  apply congrArg (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap)
  change (nativeSetExpansion P hP).value (Rewriting.emb (φ.lMap _)) = _
  rw [← Semiformula.lMap_emb,nativeSetExpansion_value_lMap]
  induction n with
  | zero => exact quoteFormula_coe_sentence φ
  | succ n ih =>
    have h := ih (∀⁰ φ)
    change quoteFormula setFuncCode setRelCode (natCode (V := V)) (Rew.emb ▹ (∀⁰ φ)) =
      internalSetAll (quoteSetSemisentence φ) at h
    rw [Rewriting.app_all,Rew.q_emb] at h
    exact (kpair_iff.mp h).2

namespace SetSatisfactionNode

/-- Constructor arguments in the tagged layout ε,a,v,p,r,t,u. -/
def rankTaggedCtorSlots : (k : SetSatisfactionNode) → Fin k.constructorArity → Fin 7
  | .rel | .nrel => ![3,4,5,6]
  | .verum | .falsum => ![3]
  | .and | .or => ![3,5,6]
  | .all | .exs => ![3,6]

def rankTaggedParentField (k : SetSatisfactionNode) : Fin k.constructorArity :=
  ⟨0, by cases k <;> decide⟩

theorem rankTaggedParentField_slot (k : SetSatisfactionNode) :
    k.rankTaggedCtorSlots k.rankTaggedParentField = 3 := by cases k <;> rfl

def rankTaggedMarker7 : Semisentence S₄ 7 :=
  Rew.subst (fun i ↦ (.bvar ((![0,1] : Fin 2 → Fin 7) i) : ClosedSemiterm S₄ 7)) ▹ rankTaggedRank

def rankTaggedBelow7 : Semisentence ℒₛₑₜ 7 :=
  Rew.subst (fun i ↦ (.bvar ((![3,1] : Fin 2 → Fin 7) i) : ClosedSemiterm ℒₛₑₜ 7)) ▹ rankTaggedBelow

def rankTaggedBoundedConstructor (k : SetSatisfactionNode) : Semisentence ℒₛₑₜ 7 :=
  Rew.subst (fun i ↦ (.bvar (k.rankTaggedCtorSlots i) : ClosedSemiterm ℒₛₑₜ 7)) ▹ k.constructorMatrix

private theorem expandedZF_taggedGuard (k : SetSatisfactionNode) :
    (expandedSetZFAxioms (Language.SingleSetRelation 4)).toTheory ⊢ ∀⁰* (rankTaggedMarker7 ➝
      (rankTaggedBelow7.lMap ι ➝ (k.rankTaggedBoundedConstructor.lMap ι ➝ k.rankTaggedGuard))) := by
  apply expandedSetZF_provable_of_models.{0} _
  intro M _ _ s _ _ _ _ hr
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  letI := rankTaggedRank_defined s hr
  have hBelow (f : Fin 2 → M) : Semiformula.Eval (standardStructure M) f Empty.elim rankTaggedBelow ↔
      rank (f 0) ∈ f 1 := by simp [rankTaggedBelow]
  cases k <;> simp [models_iff,rankTaggedGuard,rankTaggedConstructor,rankTaggedMarker7,rankTaggedBelow7,
    rankTaggedBoundedConstructor,rankTaggedCtorSlots,constructorMatrix,Semiformula.eval_substs,
    Semiformula.eval_lMap,hr,hBelow]
  all_goals exact fun _ hm hb hk ↦ ⟨hm,hb,hk⟩

/-- All guards are discharged by actual derivations. Only the constructor's
own fields and the finite rank marker need names; ε and v are unrestricted. -/
theorem rankTagged_guard_of_constructor_names (k : SetSatisfactionNode) {R b Γ a ca : V}
    (hR : IsInternalSetFormula (∅ : V) (4 : V) R)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ ((7 : ℕ) : V))
    (marker : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert ((nativeSetPredicateExpansion hR).ruleInstance (quoteNativeTuple ![b ‘ (0 : V),b ‘ (1 : V)]) rankTaggedRank) Γ))
    (ha : a ∈ (ω : V)) (hca : internalSetHFDecode ca = a)
    (hA : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSyntacticSubst (b ‘ (1 : V)) (internalSetHFName ca)) Γ))
    (c : Fin k.constructorArity → V)
    (hrank : rank (internalSetHFDecode (c k.rankTaggedParentField)) ∈ a)
    (he : V ⊧/(fun i ↦ internalSetHFDecode (c i)) k.constructorMatrix)
    (hNames : ∀ i, InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSyntacticSubst (b ‘ ((k.rankTaggedCtorSlots i).val : V)) (internalSetHFName (c i))) Γ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert ((nativeSetPredicateExpansion hR).ruleInstance b k.rankTaggedGuard) Γ) := by
  let I := nativeSetPredicateExpansion hR
  have hΓ : IsInternalSetSequent Γ := marker.sequent.subset (by intro x hx; simp [hx])
  have hfield (i : Fin 7) : b ‘ (i.val : V) ∈ internalSetTerms (ω : V) (0 : V) :=
    range_subset_of_mem_function hb _ (value_mem_range hb ((mem_natCast_iff_exists_fin 7 _).mpr ⟨i,rfl⟩))
  let M : Fin 2 → V := ![b ‘ (0 : V), b ‘ (1 : V)]
  let B : Fin 2 → V := ![b ‘ (3 : V), b ‘ (1 : V)]
  have hm : ∀ i, M i ∈ internalSetTerms (ω : V) (0 : V) :=
    Fin.cases (hfield 0) (fun j ↦ Fin.cases (hfield 1) (fun k ↦ Fin.elim0 k) j)
  have hb' : ∀ i, B i ∈ internalSetTerms (ω : V) (0 : V) :=
    Fin.cases (hfield 3) (fun j ↦ Fin.cases (hfield 1) (fun k ↦ Fin.elim0 k) j)
  have hm7 : I.ruleInstance b rankTaggedMarker7 = I.ruleInstance (quoteNativeTuple M) rankTaggedRank := by
    apply I.ruleInstance_project _ _ hb (quoteNativeTuple_mem_function M hm)
    intro i
    rw [quoteNativeTuple_value]
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ Fin.elim0 k) j) i
  have hb7 : nativeRuleInstance b rankTaggedBelow7 = nativeRuleInstance (quoteNativeTuple B) rankTaggedBelow := by
    apply nativeRuleInstance_project _ _ hb (quoteNativeTuple_mem_function B hb')
    intro i
    rw [quoteNativeTuple_value]
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ Fin.elim0 k) j) i
  have hp := hNames k.rankTaggedParentField
  rw [k.rankTaggedParentField_slot] at hp
  have hp' : (quoteNativeTuple B) ‘ (0 : V) = b ‘ (3 : V) := quoteNativeTuple_value B 0
  have ha' : (quoteNativeTuple B) ‘ (1 : V) = b ‘ (1 : V) := quoteNativeTuple_value B 1
  have hB := nativeRuleInstance_rankTaggedBelow_of_names ha hrank rfl hca (quoteNativeTuple_mem_function B hb')
    hΓ (hp'.symm ▸ hp) (ha'.symm ▸ hA)
  have hK := nativeRuleInstance_bounded_from_selected_names k.rankTaggedCtorSlots
    k.constructorMatrix_bounded hΓ hb c he hNames
  have h := expandedSinglePredicateZF_replay hR (expandedZF_taggedGuard k)
  have hc := h.weaken (hΓ.insert (isInternalSetSequent_singleton_iff.mp h.sequent)) (by
    intro x hx; exact mem_insert.mpr (.inl (mem_singleton_iff.mp hx)))
  let φ := rankTaggedMarker7 ➝ (rankTaggedBelow7.lMap ι ➝ (k.rankTaggedBoundedConstructor.lMap ι ➝ k.rankTaggedGuard))
  have hg := I.apply_ruleInstance φ hc hb
  dsimp only [φ] at hg
  rw [I.ruleInstance_imp,I.ruleInstance_imp,I.ruleInstance_imp,hm7] at hg
  have pure (ψ : Semisentence ℒₛₑₜ 7) : I.ruleInstance b (ψ.lMap ι) = nativeRuleInstance b ψ :=
    nativeSetExpansion_ruleInstance_pure (fun _ ↦ R) (fun i ↦ i.down ▸ hR) b ψ
  rw [pure,pure,hb7] at hg
  exact ((hg.modusPonens_context marker).modusPonens_context hB).modusPonens_context hK

/-- Signed constructor reduction for arbitrary native open terms, with
no residual constructor/rank-bound proof obligation. -/
theorem rankTagged_signed_of_constructor_names (k : SetSatisfactionNode) {R b Γ a ca : V}
    (hR : IsInternalSetFormula (∅ : V) (4 : V) R)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ ((7 : ℕ) : V))
    (good : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (schematicPredicateStep constructibleRankTaggedGood R) Γ))
    (marker : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert ((nativeSetPredicateExpansion hR).ruleInstance (quoteNativeTuple ![b ‘ (0 : V),b ‘ (1 : V)]) rankTaggedRank) Γ))
    (ha : a ∈ (ω : V)) (hca : internalSetHFDecode ca = a)
    (hA : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSyntacticSubst (b ‘ (1 : V)) (internalSetHFName ca)) Γ))
    (c : Fin k.constructorArity → V)
    (hrank : rank (internalSetHFDecode (c k.rankTaggedParentField)) ∈ a)
    (he : V ⊧/(fun i ↦ internalSetHFDecode (c i)) k.constructorMatrix)
    (hNames : ∀ i, InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSyntacticSubst (b ‘ ((k.rankTaggedCtorSlots i).val : V)) (internalSetHFName (c i))) Γ)) :
    InternalSetSignedEquivalenceIn (internalSetZFAxioms : V) Γ
      ((nativeSetPredicateExpansion hR).ruleInstance b rankTaggedSource)
      ((nativeSetPredicateExpansion hR).ruleInstance b k.rankTaggedReduct) :=
  k.rankTagged_signed_equiv hR hb good (k.rankTagged_guard_of_constructor_names hR hb marker ha hca hA c hrank he hNames)

end SetSatisfactionNode
end LO.FirstOrder.SetTheory
