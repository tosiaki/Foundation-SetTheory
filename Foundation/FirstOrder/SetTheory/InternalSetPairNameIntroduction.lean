module

public import Foundation.FirstOrder.SetTheory.InternalSetNameConstructors
public import Foundation.FirstOrder.SetTheory.InternalSetTaitClosedGraphCall
public import Foundation.FirstOrder.SetTheory.InternalSetExistentialTupleOpening
public import Foundation.FirstOrder.SetTheory.InternalSetZFProofQuotation
public import Foundation.FirstOrder.SetTheory.InternalSetTaitPatternInstantiation
public import Foundation.FirstOrder.SetTheory.BoundedSetConstructions

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Simultaneously substitute native free names into a fixed closed
pattern. Their indices may be nonstandard or repeated. -/
theorem internalSetSubst_quoteSetSemisentence_fvars {ξ : Type*} {n : ℕ}
    (c : ξ → V) (hc : ∀ i, c i ∈ (ω : V)) (u : Fin n → ξ)
    (φ : Semisentence ℒₛₑₜ n) :
    internalSetSubst (ω : V) 0
      (quoteInternalAssignment (internalSetTerms (ω : V) 0)
        (fun i ↦ internalSetFvar (c (u i))))
      internalSetFreeIdentityMap (SetSyntaxQuotation.quoteSetSemisentence φ) =
    SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode c
      (Rew.embSubsts (fun i ↦ (Semiterm.fvar (u i) : Semiterm ℒₛₑₜ ξ 0)) ▹ φ) := by
  let v : Fin n → Semiterm ℒₛₑₜ ξ 0 := fun i ↦ .fvar (u i)
  have hφ := isInternalSetFormula_quoteSetSemisentence (∅ : V) φ
  have hv := quoteInternalBoundSubstitution_mem_function c hc v
  change internalSetSubst (ω : V) 0
    (quoteInternalBoundSubstitution c (ω : V) v) internalSetFreeIdentityMap
    (SetSyntaxQuotation.quoteSetSemisentence φ) = _
  rw [internalSetSubst_eq_of_agree hφ zero_mem_ω zero_mem_ω hv hv
    internalSetFreeIdentityMap_mem_function
    (IsInternalAssignment.empty (internalSetTerms (ω : V) (0 : V))).2
    (empty_subset _) (empty_subset _) (fun _ _ ↦ rfl)
    (fun _ h ↦ (not_mem_empty h).elim)]
  simpa only [cast_zero_def] using
    internalSetSubst_quoteSetSemisentence_embSubsts c hc v φ

/-- The literal wrapped ordered-pair graph inside PairName. The
replacement tuple is y,x,z, following its two child binders. -/
noncomputable def internalSetPairGraph (z x y : V) : V :=
  internalSetSubst (ω : V) 0
    (quoteInternalAssignment (internalSetTerms (ω : V) 0) ![y,x,z])
    internalSetFreeIdentityMap
    (internalSetClosedGraphCall (n := 3) (m := 3) ![2,1,0]
      (SetSyntaxQuotation.quoteSetSemisentence kpair.dfn))

theorem internalSetPairGraph_formula {z x y : V}
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x)
    (hy : IsInternalSetTerm (ω : V) (0 : V) y) :
    IsInternalSetOpenFormula (internalSetPairGraph z x y) := by
  have hp := ((isInternalSetFormula_quoteSetSemisentence (∅ : V) kpair.dfn).closedGraphCall
    (m := 3) ![2,1,0]).mono_free (empty_subset (ω : V))
  apply hp.subst zero_mem_ω _ internalSetFreeIdentityMap_mem_function
  exact (quoteInternalAssignment_valid ![y,x,z]
    (by simp [Fin.forall_fin_succ,mem_internalSetTerms,hz,hx,hy])).2

theorem internalSetSyntacticShift_pairGraph {z x y : V}
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x)
    (hy : IsInternalSetTerm (ω : V) (0 : V) y) :
    internalSetSyntacticShift (internalSetPairGraph z x y) =
      internalSetPairGraph (internalSetTermFreeShift z)
        (internalSetTermFreeShift x) (internalSetTermFreeShift y) := by
  have hBody := (isInternalSetFormula_quoteSetSemisentence (∅ : V) kpair.dfn).closedGraphCall
    (m := 3) ![2,1,0]
  have hTerms : ∀ i : Fin 3, IsInternalSetTerm (ω : V) (0 : V) (![y,x,z] i) := by
    intro i
    exact Fin.cases hy (fun j ↦ Fin.cases hx
      (fun k ↦ Fin.cases hz (fun l ↦ Fin.elim0 l) k) j) i
  have hTuple : (fun i : Fin 3 ↦ internalSetTermFreeShift (![y,x,z] i)) =
      ![internalSetTermFreeShift y,internalSetTermFreeShift x,internalSetTermFreeShift z] := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl
      (fun k ↦ Fin.cases rfl (fun l ↦ Fin.elim0 l) k) j) i
  unfold internalSetPairGraph
  rw [internalSetSyntacticShift_subst_quote ![y,x,z] hBody hTerms,hTuple]

/-- Build the exact PairName instance from actual native child and graph
proofs, preserving their common context. No child syntax is quoted. -/
theorem InternalSetTaitProvable.pairName_intro {T Γ a b z x y : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x)
    (hy : IsInternalSetTerm (ω : V) (0 : V) y)
    (hA : InternalSetTaitProvable T (insert (internalSetSyntacticSubst x a) Γ))
    (hB : InternalSetTaitProvable T (insert (internalSetSyntacticSubst y b) Γ))
    (hGraph : InternalSetTaitProvable T (insert (internalSetPairGraph z x y) Γ))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst z (internalSetPairName a b)) Γ) := by
  let β : V := quoteInternalAssignment (internalSetTerms (ω : V) 0) ![y,x,z]
  let C : V := internalSetAnd (internalSetClosedGraphCall (m := 3) ![1] a)
    (internalSetAnd (internalSetClosedGraphCall (m := 3) ![0] b)
      (internalSetClosedGraphCall (n := 3) (m := 3) ![2,1,0]
        (SetSyntaxQuotation.quoteSetSemisentence (V := V) kpair.dfn)))
  have hEntries : ∀ i : Fin 3, (![y,x,z] i) ∈ internalSetTerms (ω : V) 0 := by
    simp [Fin.forall_fin_succ,mem_internalSetTerms,hz,hx,hy]
  have hβ : β ∈ internalSetTerms (ω : V) 0 ^ (3 : V) :=
    (quoteInternalAssignment_valid _ hEntries).2
  have hC : IsInternalSetFormula (ω : V) (3 : V) C :=
    (isInternalSetFormula_and_iff.mpr ⟨ha.closedGraphCall ![1],
      isInternalSetFormula_and_iff.mpr ⟨hb.closedGraphCall ![0],
        (isInternalSetFormula_quoteSetSemisentence (∅ : V) kpair.dfn).closedGraphCall
          ![2,1,0]⟩⟩).mono_free (empty_subset _)
  have hΓ : IsInternalSetSequent Γ := hA.sequent.subset (by intro p hp; simp [hp])
  have hAc : InternalSetTaitProvable T
      (insert (internalSetSubst (ω : V) 0 β internalSetFreeIdentityMap
        (internalSetClosedGraphCall (m := 3) ![1] a)) Γ) := by
    apply InternalSetTaitProvable.closedGraphCall_intro ![1] _ ha hβ hRefl hSymm hRel
    change InternalSetTaitProvable T (insert (internalSetSyntacticSubst (β ‘ (1 : V)) a) Γ)
    rw [show β ‘ (1 : V) = x from quoteInternalAssignment_value _ hEntries (1 : Fin 3)]
    exact hA
  have hBc : InternalSetTaitProvable T
      (insert (internalSetSubst (ω : V) 0 β internalSetFreeIdentityMap
        (internalSetClosedGraphCall (m := 3) ![0] b)) Γ) := by
    apply InternalSetTaitProvable.closedGraphCall_intro ![0] _ hb hβ hRefl hSymm hRel
    change InternalSetTaitProvable T (insert (internalSetSyntacticSubst (β ‘ (0 : V)) b) Γ)
    rw [show β ‘ (0 : V) = y from quoteInternalAssignment_value _ hEntries (0 : Fin 3)]
    exact hB
  have hBody : InternalSetTaitProvable T
      (insert (internalSetSubst (ω : V) 0 β internalSetFreeIdentityMap C) Γ) := by
    simpa only [C,internalSetSubst,internalSetSubstAt_and zero_mem_ω] using
      hAc.and_intro_context (hBc.and_intro_context hGraph)
  have hY := InternalSetTaitProvable.exs_intro_subst_quote (n := 2) (b := ![x,z])
    hC (by simp [Fin.forall_fin_succ,hx,hz]) hy hΓ hBody
  have hX := InternalSetTaitProvable.exs_intro_subst_quote (n := 1) (b := ![z])
    (isInternalSetFormula_exs_iff.mpr ⟨ofNat_mem_ω 2,hC⟩)
    (by simpa using hz) hx hΓ hY
  rw [internalSetSyntacticSubst_eq_quoteAssignment hz]
  exact hX

def setPairGraphPattern : Semisentence ℒₛₑₜ 3 :=
  f“y x z. !kpair.dfn z x y”

/-- Fixed external compatibility with the exact graph-call wrapper.
The old unbounded kpair graph itself is not declared bounded. -/
def setBoundedPairCompatibilityMatrix : Semisentence ℒₛₑₜ 3 :=
  boundedKPair ➝
    Rew.subst ![(#2 : Semiterm ℒₛₑₜ Empty 3),#1,#0] ▹ setPairGraphPattern

def setBoundedPairCompatibilitySentence : Sentence ℒₛₑₜ :=
  ∀⁰* setBoundedPairCompatibilityMatrix

theorem zf_provable_boundedPairCompatibility :
    𝗭𝗙 ⊢ setBoundedPairCompatibilitySentence := by
  apply provable_of_models.{0} 𝗭𝗙 setBoundedPairCompatibilitySentence
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  simp [setBoundedPairCompatibilitySentence,setBoundedPairCompatibilityMatrix,
    setPairGraphPattern,models_iff]

theorem internalSetZFProvable_boundedPairCompatibility :
    InternalSetZFProvable
      (SetSyntaxQuotation.quoteSetSentence (V := V) setBoundedPairCompatibilitySentence) :=
  internalSetZFProvable_of_provable zf_provable_boundedPairCompatibility

end LO.FirstOrder.SetTheory
