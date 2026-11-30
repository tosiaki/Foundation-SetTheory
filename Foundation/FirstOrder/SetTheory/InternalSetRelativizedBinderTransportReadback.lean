module

public import Foundation.FirstOrder.SetTheory.ConstructibleNativeRowDisquotation
public import Foundation.FirstOrder.SetTheory.InternalSetRelativizedBinderTransport

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Extend an external list of arbitrary native terms by a fresh variable.
The free indices of the old terms are shifted, not their bound indices. -/
noncomputable def openedRuleTuple {m : ℕ} (b : Fin m → V) : Fin (m+1) → V :=
  internalSetFvar (0 : V) :> fun j ↦ internalSetTermFreeShift (b j)

omit [V ⊧ₘ* 𝗭𝗙] in
theorem openedRuleTuple_typed {m : ℕ} {b : Fin m → V} (hb : ∀ i, IsInternalSetTerm (ω : V) 0 (b i)) :
    ∀ i, IsInternalSetTerm (ω : V) 0 (openedRuleTuple b i) :=
  Fin.cases (isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩) fun j ↦ (hb j).termFreeShift

namespace NativeSetRelationAssignment
variable {L : Language} [L.Relational] (I : NativeSetRelationAssignment L V)

noncomputable def ruleBinder {m : ℕ} (b : Fin m → V) (φ : Semisentence L (m+1)) : V :=
  internalSetSubstAt (ω : V) 0 (quoteNativeTuple b) internalSetFreeIdentityMap 1 (I.value (φ : SyntacticSemiformula L (m+1)))

theorem ruleInstance_all {m : ℕ} (b : Fin m → V) (φ : Semisentence L (m+1)) :
    I.ruleInstance (quoteNativeTuple b) (∀⁰ φ) = internalSetAll (I.ruleBinder b φ) := by
  unfold ruleInstance internalSetSubst
  change internalSetSubstAt (ω : V) 0 (quoteNativeTuple b) internalSetFreeIdentityMap 0 (I.value (Rew.emb ▹ (∀⁰ φ))) = _
  rw [Rewriting.app_all,Rew.q_emb]
  exact internalSetSubstAt_all zero_mem_ω

theorem ruleInstance_exs {m : ℕ} (b : Fin m → V) (φ : Semisentence L (m+1)) :
    I.ruleInstance (quoteNativeTuple b) (∃⁰ φ) = internalSetExs (I.ruleBinder b φ) := by
  unfold ruleInstance internalSetSubst
  change internalSetSubstAt (ω : V) 0 (quoteNativeTuple b) internalSetFreeIdentityMap 0 (I.value (Rew.emb ▹ (∃⁰ φ))) = _
  rw [Rewriting.app_exs,Rew.q_emb]
  exact internalSetSubstAt_exs zero_mem_ω

theorem ruleBinder_open {m : ℕ} (b : Fin m → V) (hb : ∀ i, IsInternalSetTerm (ω : V) 0 (b i))
    (φ : Semisentence L (m+1)) :
    internalSetSyntacticFree (I.ruleBinder b φ) = I.ruleInstance (quoteNativeTuple (openedRuleTuple b)) φ := by
  have hb' := quoteNativeTuple_mem_function b (fun i ↦ mem_internalSetTerms.mpr (hb i))
  have hp := I.value_formula (φ : SyntacticSemiformula L (m+1))
  rw [num_succ_def] at hp
  rw [ruleBinder,internalSetSyntacticFree_substBody_on hp hb' internalSetFreeIdentityMap_mem_function]
  have hB := internalSetOpenedBoundMap_mem_function (ofNat_mem_ω m) hb'
  rw [← num_succ_def] at hB
  have hE := quoteNativeTuple_mem_function _ (fun i ↦ mem_internalSetTerms.mpr (openedRuleTuple_typed hb i))
  apply internalSetSubst_eq_of_agree (I.value_semisentence_formula φ) zero_mem_ω zero_mem_ω
    hB hE (internalSetOpenedFreeMap_mem_function internalSetFreeIdentityMap_mem_function)
    internalSetFreeIdentityMap_mem_function (empty_subset _) (empty_subset _) _ (fun _ h ↦ (not_mem_empty h).elim)
  intro i hi
  obtain ⟨j,rfl⟩ := (mem_natCast_iff_exists_fin (m+1) i).mp hi
  rw [quoteNativeTuple_value]
  induction j using Fin.cases with
  | zero => exact internalSetOpenedBoundMap_zero (ofNat_mem_ω m) hb'
  | succ j =>
    change (internalSetOpenedBoundMap (quoteNativeTuple b)) ‘ (((j.val+1 : ℕ)) : V) = _
    rw [num_succ_def,internalSetOpenedBoundMap_succ (ofNat_mem_ω m) hb'
      ((mem_natCast_iff_exists_fin m _).mpr ⟨j,rfl⟩),quoteNativeTuple_value]
    rfl

/-- Refer to any selected tuple of slots in a (possibly nonstandard)
schematic predicate at once. -/
theorem ruleInstance_select {m n : ℕ} (b : Fin m → V) (hb : ∀ i, IsInternalSetTerm (ω : V) 0 (b i))
    (σ : Fin n → Fin m) (φ : Semisentence L n) :
    I.ruleInstance (quoteNativeTuple b) (Rew.subst (fun i ↦ (.bvar (σ i) : ClosedSemiterm L m)) ▹ φ) =
      I.ruleInstance (quoteNativeTuple (fun i ↦ b (σ i))) φ := by
  apply I.ruleInstance_project σ φ (quoteNativeTuple_mem_function _ (fun i ↦ mem_internalSetTerms.mpr (hb i)))
    (quoteNativeTuple_mem_function _ (fun i ↦ mem_internalSetTerms.mpr (hb (σ i))))
  intro i; rw [quoteNativeTuple_value,quoteNativeTuple_value]

end NativeSetRelationAssignment

namespace RankTaggedBinder
local notation "S₄" => Language.setWithRelations (Language.SingleSetRelation 4)
local notation "ι" => Language.toSetWithRelations (Language.SingleSetRelation 4)

/-- Slot order q,w,ε,a,v,p,r,t,u after the two native openings. -/
def graph : Semisentence S₄ 9 :=
  let P := internalSetIntrinsicPrepend.dfn.lMap ι
  “q w ε a v p r t u. !P q w v”

def child : Semisentence S₄ 9 := “q w ε a v p r t u. !rankTaggedTruth ε q u”

def test : Semisentence S₄ 8 :=
  let C := isConstructibleFormula.lMap ι
  “w ε a v p r t u. !C w”

def witnesses : Semisentence S₄ 8 := ∃⁰ (graph ⋏ child)

theorem all_shape : SetSatisfactionNode.all.rankTaggedReduct = ∀⁰ (test ➝ witnesses) := rfl
theorem exs_shape : SetSatisfactionNode.exs.rankTaggedReduct = ∃⁰ (test ⋏ witnesses) := rfl

/-- After opening w, both clauses see the same witness body; only the
connective with the constructibility test differs. -/
theorem open_all {R : V} (hR : IsInternalSetFormula (∅ : V) (4 : V) R)
    (b : Fin 7 → V) (hb : ∀ i, IsInternalSetTerm (ω : V) 0 (b i)) :
    let I := nativeSetPredicateExpansion hR
    let W := openedRuleTuple b
    internalSetSyntacticFree (I.ruleBinder b (test ➝ witnesses)) =
      internalSetImp (I.ruleInstance (quoteNativeTuple W) test) (internalSetExs (I.ruleBinder W (graph ⋏ child))) := by
  dsimp only
  rw [NativeSetRelationAssignment.ruleBinder_open _ b hb,NativeSetRelationAssignment.ruleInstance_imp,
    witnesses,NativeSetRelationAssignment.ruleInstance_exs]

theorem open_exs {R : V} (hR : IsInternalSetFormula (∅ : V) (4 : V) R)
    (b : Fin 7 → V) (hb : ∀ i, IsInternalSetTerm (ω : V) 0 (b i)) :
    let I := nativeSetPredicateExpansion hR
    let W := openedRuleTuple b
    internalSetSyntacticFree (I.ruleBinder b (test ⋏ witnesses)) =
      internalSetAnd (I.ruleInstance (quoteNativeTuple W) test) (internalSetExs (I.ruleBinder W (graph ⋏ child))) := by
  dsimp only
  rw [NativeSetRelationAssignment.ruleBinder_open _ b hb,NativeSetRelationAssignment.ruleInstance_and,
    witnesses,NativeSetRelationAssignment.ruleInstance_exs]

/-- Read the actual twice-opened body, not just its interpretation:
the old ε and child code are shifted twice, fresh zero is the extended
assignment, and the outer witness is now free variable one. -/
theorem open_witness {R : V} (hR : IsInternalSetFormula (∅ : V) (4 : V) R)
    (b : Fin 7 → V) (hb : ∀ i, IsInternalSetTerm (ω : V) 0 (b i)) :
    let I := nativeSetPredicateExpansion hR
    let S := fun x : V ↦ internalSetTermFreeShift (internalSetTermFreeShift x)
    internalSetSyntacticFree (I.ruleBinder (openedRuleTuple b) (graph ⋏ child)) =
      internalSetAnd
        (nativeRuleInstance (quoteNativeTuple ![internalSetFvar (0 : V),internalSetTermFreeShift (internalSetFvar (0 : V)),S (b 2)])
          internalSetIntrinsicPrepend.dfn)
        (internalSetPredicateCall ω 0 (schematicPredicateStep rankTaggedTruth R)
          ![S (b 0),internalSetFvar (0 : V),S (b 6)]) := by
  let I := nativeSetPredicateExpansion hR
  let D := openedRuleTuple (openedRuleTuple b)
  have hD := openedRuleTuple_typed (openedRuleTuple_typed hb)
  have g := I.ruleInstance_select D hD (![0,1,4] : Fin 3 → Fin 9) (internalSetIntrinsicPrepend.dfn.lMap ι)
  have ch := I.ruleInstance_select D hD (![2,0,8] : Fin 3 → Fin 9) rankTaggedTruth
  have A (j : Fin 3 → Fin 9) : (fun i ↦ (.bvar (j i) : ClosedSemiterm S₄ 9)) =
      ![#(j 0),#(j 1),#(j 2)] := Matrix.fun_eq_vec_three
  have B (j : Fin 3 → Fin 9) : (fun i ↦ D (j i)) = ![D (j 0),D (j 1),D (j 2)] := Matrix.fun_eq_vec_three
  rw [A,B] at g ch
  have g' : I.ruleInstance (quoteNativeTuple D) graph =
      I.ruleInstance (quoteNativeTuple ![D 0,D 1,D 4]) (internalSetIntrinsicPrepend.dfn.lMap ι) := by
    exact g
  have ch' : I.ruleInstance (quoteNativeTuple D) child = I.ruleInstance (quoteNativeTuple ![D 2,D 0,D 8]) rankTaggedTruth := by
    exact ch
  have h3 : ∀ i : Fin 3, IsInternalSetTerm (ω : V) 0 ((![D 2,D 0,D 8] : Fin 3 → V) i) := by
    simpa [Fin.forall_fin_succ] using And.intro (hD 2) (And.intro (hD 0) (hD 8))
  dsimp only
  rw [I.ruleBinder_open _ (openedRuleTuple_typed hb),I.ruleInstance_and,g',ch',I.ruleInstance_quoteNativeTuple _ _ h3,
    schematicPredicateStep_eq _ hR]
  exact congrArg₂ internalSetAnd (nativeSetExpansion_ruleInstance_pure _ (fun i ↦ i.down ▸ hR) _ _) rfl

end RankTaggedBinder
end LO.FirstOrder.SetTheory
