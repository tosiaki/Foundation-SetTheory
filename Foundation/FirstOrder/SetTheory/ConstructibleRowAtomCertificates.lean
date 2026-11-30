module

public import Foundation.FirstOrder.SetTheory.ConstructibleRankTaggedContextAtoms
public import Foundation.FirstOrder.SetTheory.ConstructibleRowTruth
public import Foundation.FirstOrder.SetTheory.InternalSetNamedTermReplay

@[expose] public section
namespace LO.FirstOrder.SetTheory
open SetSyntaxQuotation
local notation "S₄" => Language.setWithRelations (Language.SingleSetRelation 4)
local notation "ι" => Language.toSetWithRelations (Language.SingleSetRelation 4)

namespace RankTaggedAtom

def symbolNumber : Language.Set.Rel 2 → ℕ | .eq => 0 | .mem => 1

/-- A finite certificate for a signed atom. Only the parent and its two
terms are parameters: the equality/membership symbol is witnessed locally. -/
def shapeBody (neg : Bool) (R : Language.Set.Rel 2) : Semisentence ℒₛₑₜ 4 :=
  boundedNumeralGraph (symbolNumber R) #0 ⋏
    (if neg then boundedInternalSetNRelGraph else boundedInternalSetRelGraph) #1 #0 #2 #3

private theorem shapeBody_bounded (neg : Bool) (R : Language.Set.Rel 2) :
    IsMembershipBounded (shapeBody neg R) := by
  cases neg
  · exact .and (boundedNumeralGraph_membershipBounded _ _) (boundedInternalSetRelGraph_membershipBounded _ _ _ _)
  · exact .and (boundedNumeralGraph_membershipBounded _ _) (boundedInternalSetNRelGraph_membershipBounded _ _ _ _)

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem eval_shapeBody (neg : Bool) (R : Language.Set.Rel 2) (e : Fin 4 → V) :
    V ⊧/e (shapeBody neg R) ↔ e 0 = setRelCode 2 R ∧
      e 1 = (if neg then internalSetNRel else internalSetRel) (e 0) (e 2) (e 3) := by
  cases neg <;> cases R <;> simp [shapeBody,symbolNumber,setRelCode,
    eval_boundedInternalSetRelGraph_iff,eval_boundedInternalSetNRelGraph_iff,eval_boundedNumeralGraph_iff]

def shape (neg : Bool) (R : Language.Set.Rel 2) : Semisentence ℒₛₑₜ 3 := ∃⁰ (shapeBody neg R)

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem eval_shape (neg : Bool) (R : Language.Set.Rel 2) (e : Fin 3 → V) :
    V ⊧/e (shape neg R) ↔ e 0 = (if neg then internalSetNRel else internalSetRel)
      (setRelCode 2 R) (e 1) (e 2) := by
  change (∃ z : V, V ⊧/(z :> e) (shapeBody neg R)) ↔ _
  simp [eval_shapeBody]

theorem shape_witnessed (neg : Bool) (R : Language.Set.Rel 2) (e : Fin 3 → V)
    (h : e 0 = (if neg then internalSetNRel else internalSetRel) (setRelCode 2 R) (e 1) (e 2)) :
    HFWitnessedInstance V (shape neg R) e := by
  have hHF : setRelCode 2 R ∈ cumulativeHierarchy (ω : V) := by
    apply mem_cumulativeHierarchy_omega_of_mem_omega
    cases R <;> simp [setRelCode]
  exact .exs hHF (.bounded (shapeBody_bounded neg R) ((eval_shapeBody neg R _).mpr ⟨rfl,h⟩))

def markerSlots : Fin 2 → Fin 8 := ![0,1]
def boundSlots : Fin 2 → Fin 8 := ![3,1]
def shapeSlots : Fin 3 → Fin 8 := ![3,4,5]
def leftSlots : Fin 4 → Fin 8 := ![6,0,2,4]
def rightSlots : Fin 4 → Fin 8 := ![7,0,2,5]

private def marker : Semisentence S₄ 8 :=
  Rew.subst (fun i ↦ (.bvar (markerSlots i) : ClosedSemiterm S₄ 8)) ▹ rankTaggedRank

private def guardRule (neg : Bool) (R : Language.Set.Rel 2) : Semisentence S₄ 8 :=
  marker ➝ ((projectRuleFormula boundSlots rankTaggedBelow).lMap ι ➝
    ((projectRuleFormula shapeSlots (shape neg R)).lMap ι ➝
    ((projectRuleFormula leftSlots internalSetTermValue.dfn).lMap ι ➝
    ((projectRuleFormula rightSlots internalSetTermValue.dfn).lMap ι ➝ guard neg R))))

private theorem guardRule_provable (neg : Bool) (R : Language.Set.Rel 2) :
    (expandedSetZFAxioms (Language.SingleSetRelation 4)).toTheory ⊢ ∀⁰* (guardRule neg R) := by
  apply expandedSetZF_provable_of_models.{0} _
  intro M _ _ s _ _ _ _ hr
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  letI := rankTaggedRank_defined s hr
  have hB (f : Fin 2 → M) : M ⊧/f rankTaggedBelow ↔ rank (f 0) ∈ f 1 := by simp [rankTaggedBelow]
  simp [models_iff,guardRule,guard,marker,projectRuleFormula,
    Semiformula.eval_substs,Semiformula.eval_lMap,hr,eval_shape,eval_inputData,hB,
    leftSlots,rightSlots,shapeSlots,boundSlots,markerSlots]
  exact fun _ hm hb hs hx hy ↦ ⟨hm,hb,hs,hx,hy⟩

/-- Reducible projections of pure rule premises agree with direct instances
even when the terms in the assignment are nonstandard. -/
private theorem pure_project {a : V} (ha : a ∈ (ω : V)) {n m : ℕ}
    (w : Fin m → V) (hw : ∀ i, IsInternalSetTerm (ω : V) 0 (w i))
    (σ : Fin n → Fin m) (φ : Semisentence ℒₛₑₜ n) :
    (nativeSetPredicateExpansion (constructibleTruthRow_typed ha)).ruleInstance (quoteNativeTuple w)
      ((projectRuleFormula σ φ).lMap ι) = nativeRuleAt (w ∘ σ) φ := by
  have pure : (nativeSetPredicateExpansion (constructibleTruthRow_typed ha)).ruleInstance (quoteNativeTuple w)
      ((projectRuleFormula σ φ).lMap ι) = nativeRuleInstance (quoteNativeTuple w) (projectRuleFormula σ φ) :=
    nativeSetExpansion_ruleInstance_pure (fun _ ↦ constructibleTruthRow a)
      (fun i ↦ i.down ▸ constructibleTruthRow_typed ha) _ _
  rw [pure,quoteNativeTuple_eq_quoteInternalAssignment w (fun i ↦ mem_internalSetTerms.mpr (hw i))]
  exact nativeRuleAt_project w hw σ φ

/-- Atomic disquotation at the actual row. Only the syntax and the rank
have names. Neither assignment, nor either value read from one, needs an
HF name. Both directions are derivations in the original side sequent. -/
theorem constructibleRow_signed (neg : Bool) (R : Language.Set.Rel 2) {a ca Γ : V}
    (ha : a ∈ (ω : V)) (hca : internalSetHFDecode ca = a)
    (w : Fin 8 → V) (hw : ∀ i, IsInternalSetTerm (ω : V) 0 (w i))
    (hA : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSyntacticSubst (w 1) (internalSetHFName ca)) Γ))
    (c : Fin 3 → V) (hc : rank (internalSetHFDecode (c 0)) ∈ a)
    (hs : internalSetHFDecode (c 0) = (if neg then internalSetNRel else internalSetRel)
      (setRelCode 2 R) (internalSetHFDecode (c 1)) (internalSetHFDecode (c 2)))
    (hn : ∀ i, InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSyntacticSubst (w (shapeSlots i)) (internalSetHFName (c i))) Γ))
    (hl : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (nativeRuleAt (w ∘ leftSlots) internalSetTermValue.dfn) Γ))
    (hr : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (nativeRuleAt (w ∘ rightSlots) internalSetTermValue.dfn) Γ)) :
    InternalSetSignedEquivalenceIn (internalSetZFAxioms : V) Γ (constructibleRowTruth a (w 0) (w 2) (w 3))
      ((if neg then internalSetNRel else internalSetRel) (setRelCode 2 R) (w 6) (w 7)) := by
  let hR := constructibleTruthRow_typed ha
  let I := nativeSetPredicateExpansion hR
  have hΓ := hA.sequent.subset (show Γ ⊆ insert _ Γ by intro x hx; simp [hx])
  have hb := quoteNativeTuple_mem_function w (fun i ↦ mem_internalSetTerms.mpr (hw i))
  let S := w ∘ shapeSlots
  have hS := fun i ↦ mem_internalSetTerms.mpr (hw (shapeSlots i))
  have readS (i : Fin 3) : (quoteInternalAssignment (internalSetTerms (ω : V) 0) S) ‘ (i.val : V) =
      w (shapeSlots i) := quoteInternalAssignment_value S hS i
  have hs' := (shape_witnessed neg R (fun i ↦ internalSetHFDecode (c i)) hs).nativeRule c
    (fun _ ↦ rfl) (quoteInternalAssignment_valid S hS).2 hΓ (fun i ↦ by
      rw [readS i]; exact hn i)
  let B := w ∘ boundSlots
  have hB := fun i ↦ mem_internalSetTerms.mpr (hw (boundSlots i))
  have b0 : (quoteInternalAssignment (internalSetTerms (ω : V) 0) B) ‘ (0 : V) = w 3 :=
    quoteInternalAssignment_value B hB 0
  have b1 : (quoteInternalAssignment (internalSetTerms (ω : V) 0) B) ‘ (1 : V) = w 1 :=
    quoteInternalAssignment_value B hB 1
  have hb' := nativeRuleInstance_rankTaggedBelow_of_names ha hc rfl hca
    (quoteInternalAssignment_valid B hB).2 hΓ
    (b0.symm ▸ hn 0) (b1.symm ▸ hA)
  have hM := (constructibleTruthRow_exact ha).ruleInstance_context_hf hR ha hca (hw 0) (hw 1) hA
  have hm : I.ruleInstance (quoteNativeTuple w) marker =
      I.ruleInstance (quoteNativeTuple ![w 0,w 1]) rankTaggedRank := by
    apply I.ruleInstance_project markerSlots rankTaggedRank hb (quoteNativeTuple_mem_function _
      (by simpa [Fin.forall_fin_succ] using And.intro (mem_internalSetTerms.mpr (hw 0)) (mem_internalSetTerms.mpr (hw 1))))
    intro i
    rw [quoteNativeTuple_value,quoteNativeTuple_value]
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ Fin.elim0 k) j) i
  have liftProof {D : V} (h : InternalSetTaitProvable (internalSetZFAxioms : V) {D}) :
      InternalSetTaitProvable (internalSetZFAxioms : V) (insert D Γ) :=
    h.weaken (hΓ.insert (isInternalSetSequent_singleton_iff.mp h.sequent))
      (by intro x hx; exact mem_insert.mpr (.inl (mem_singleton_iff.mp hx)))
  have hG := I.apply_ruleInstance (guardRule neg R)
    (liftProof (expandedSinglePredicateZF_replay hR (guardRule_provable neg R))) hb
  dsimp only [guardRule] at hG
  rw [I.ruleInstance_imp,I.ruleInstance_imp,I.ruleInstance_imp,I.ruleInstance_imp,I.ruleInstance_imp,hm] at hG
  rw [pure_project ha w hw,pure_project ha w hw,pure_project ha w hw,pure_project ha w hw] at hG
  have g := ((((hG.modusPonens_context hM).modusPonens_context hb').modusPonens_context hs').modusPonens_context hl).modusPonens_context hr
  have h := signed_equivalence hR neg R hb (liftProof (nativeZFProvable_constructibleRankIteration_certificates ha).1) g
  have src : I.ruleInstance (quoteNativeTuple w) source = constructibleRowTruth a (w 0) (w 2) (w 3) := by
    let idx : Fin 3 → Fin 8 := ![0,2,3]
    have proj : (fun m ↦ (.bvar (idx m) : ClosedSemiterm S₄ 8)) = ![#0,#2,#3] := Matrix.fun_eq_vec_three
    have H := SetSatisfactionNode.ruleInstance_rowTruth ha w hw 0 2 3
    change I.ruleInstance _ (Rew.subst (fun m ↦ (.bvar (idx m) : ClosedSemiterm S₄ 8)) ▹ _) = _ at H
    rw [proj] at H
    exact H
  rw [← src]
  simpa only [show (6 : V) = ((6 : Fin 8).val : V) from rfl,
    show (7 : V) = ((7 : Fin 8).val : V) from rfl,quoteNativeTuple_value] using h

end RankTaggedAtom
end LO.FirstOrder.SetTheory
