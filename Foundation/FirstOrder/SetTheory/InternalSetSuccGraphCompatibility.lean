module

public import Foundation.FirstOrder.SetTheory.InternalSetSuccNameProofs
public import Foundation.FirstOrder.SetTheory.BoundedSetConstructions

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- A genuinely membership-bounded successor graph, output first. -/
def boundedSuccessor : Semisentence ℒₛₑₜ 2 := boundedInsertGraph #0 #1 #1

theorem boundedSuccessor_membershipBounded : IsMembershipBounded boundedSuccessor :=
  boundedInsertGraph_membershipBounded _ _ _

/-- Fixed compatibility with the literal graph call, in child,output order. -/
def setSuccessorCompatibilityMatrix : Semisentence ℒₛₑₜ 2 :=
  boundedInsertGraph #1 #0 #0 ➝ (f“x z. !isSucc z x” : Semisentence ℒₛₑₜ 2)

def setSuccessorCompatibilitySentence : Sentence ℒₛₑₜ :=
  ∀⁰* setSuccessorCompatibilityMatrix

theorem zf_provable_successorCompatibilitySentence :
    𝗭𝗙 ⊢ setSuccessorCompatibilitySentence := by
  apply provable_of_models.{0} 𝗭𝗙 setSuccessorCompatibilitySentence
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  simp [setSuccessorCompatibilitySentence,setSuccessorCompatibilityMatrix,
    models_iff,eval_boundedInsertGraph_iff,SetTheory.succ]

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The direct bounded graph instance uses output,child order. It is not
identified definitionally with the unbounded literal graph-call code. -/
noncomputable def internalSetBoundedSuccGraph (z x : V) : V :=
  internalSetSubst (ω : V) 0
    (quoteInternalAssignment (internalSetTerms (ω : V) 0) ![z,x])
    internalSetFreeIdentityMap (SetSyntaxQuotation.quoteSetSemisentence boundedSuccessor)

theorem internalSetBoundedSuccGraph_formula {z x : V}
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x) :
    IsInternalSetOpenFormula (internalSetBoundedSuccGraph z x) := by
  apply ((isInternalSetFormula_quoteSetSemisentence (∅ : V) boundedSuccessor).mono_free
    (empty_subset (ω : V))).subst zero_mem_ω _ internalSetFreeIdentityMap_mem_function
  exact (quoteInternalAssignment_valid ![z,x]
    (by simp [Fin.forall_fin_succ,mem_internalSetTerms,hz,hx])).2

theorem internalSetZFProvable_successorCompatibilitySentence :
    InternalSetZFProvable
      (SetSyntaxQuotation.quoteSetSentence (V := V) setSuccessorCompatibilitySentence) :=
  internalSetZFProvable_of_provable zf_provable_successorCompatibilitySentence

private def freeIsSucc : Semiformula ℒₛₑₜ (Fin 2) 2 := Rewriting.emb isSucc

private theorem boundedSuccGraph_quote {ξ : Type*} (c : ξ → V)
    (hc : ∀ i, c i ∈ (ω : V)) (z x : ξ) :
    internalSetBoundedSuccGraph (internalSetFvar (c z)) (internalSetFvar (c x)) =
      SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c
        (Rew.embSubsts ![(Semiterm.fvar z : Semiterm ℒₛₑₜ ξ 0),Semiterm.fvar x] ▹ boundedSuccessor) := by
  let u : Fin 2 → Semiterm ℒₛₑₜ ξ 0 := ![Semiterm.fvar z,Semiterm.fvar x]
  have hφ := isInternalSetFormula_quoteSetSemisentence (∅ : V) boundedSuccessor
  have hu := quoteInternalBoundSubstitution_mem_function c hc u
  unfold internalSetBoundedSuccGraph
  change internalSetSubst (ω : V) 0
    (quoteInternalBoundSubstitution c (ω : V) u) internalSetFreeIdentityMap
    (SetSyntaxQuotation.quoteSetSemisentence boundedSuccessor) = _
  rw [internalSetSubst_eq_of_agree hφ zero_mem_ω zero_mem_ω hu hu
    internalSetFreeIdentityMap_mem_function
    (IsInternalAssignment.empty (internalSetTerms (ω : V) (0 : V))).2
    (empty_subset _) (empty_subset _) (fun _ _ ↦ rfl)
    (fun _ h ↦ (not_mem_empty h).elim)]
  simpa only [cast_zero_def] using
    internalSetSubst_quoteSetSemisentence_embSubsts c hc u boundedSuccessor

/-- The actual fixed theorem is instantiated at arbitrary native terms.
The two free labels may coincide; no injectivity or standardness is used. -/
theorem internalSetTaitProvable_boundedSuccGraph_to_succGraph {T z x : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setSuccessorCompatibilitySentence} : V))
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x) :
    InternalSetTaitProvable T
      ({internalSetImp (internalSetBoundedSuccGraph z x) (internalSetSuccGraph z x)} : V) := by
  obtain ⟨zi,hzi,rfl⟩ := hz.exists_fvar_of_zero
  obtain ⟨xi,hxi,rfl⟩ := hx.exists_fvar_of_zero
  let c : Fin 2 → V := ![zi,xi]
  have hc : ∀ i, c i ∈ (ω : V) := by
    simp [c,Fin.forall_fin_succ,hzi,hxi]
  let φ : Semiformula ℒₛₑₜ (Fin 2) 2 :=
    boundedInsertGraph #1 #0 #0 ➝ (f“x z. !freeIsSucc z x” : Semiformula ℒₛₑₜ (Fin 2) 2)
  have hSeed' : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c (∀⁰* φ)} : V) := hSeed
  have hInst := InternalSetTaitProvable.allClosure_elim_quote c hc φ
    ![(&1 : Semiterm ℒₛₑₜ (Fin 2) 0),&0] hSeed'
  have hCode : SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode c
      (φ ⇜ ![(&1 : Semiterm ℒₛₑₜ (Fin 2) 0),&0]) =
      internalSetImp
        (internalSetBoundedSuccGraph (internalSetFvar zi) (internalSetFvar xi))
        (internalSetSuccGraph (internalSetFvar zi) (internalSetFvar xi)) := by
    change SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode c
      ((Rew.embSubsts ![(&0 : Semiterm ℒₛₑₜ (Fin 2) 0),&1] ▹ boundedSuccessor) ➝
        (Rew.embSubsts ![(&1 : Semiterm ℒₛₑₜ (Fin 2) 0),&0] ▹
          (f“x z. !isSucc z x” : Semisentence ℒₛₑₜ 2))) = _
    rw [← internalSetImp_quoteFormula,
      ← boundedSuccGraph_quote c hc (0 : Fin 2) 1,
      ← internalSetSuccGraph_quote c hc (0 : Fin 2) 1]
    rfl
  exact hCode ▸ hInst

/-- Contextual modus ponens retains every supplied side formula while
changing only the bounded graph proof to the literal successor graph. -/
theorem InternalSetTaitProvable.succGraph_of_bounded {T Γ z x : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setSuccessorCompatibilitySentence} : V))
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x)
    (hB : InternalSetTaitProvable T (insert (internalSetBoundedSuccGraph z x) Γ)) :
    InternalSetTaitProvable T (insert (internalSetSuccGraph z x) Γ) := by
  have hΓ : IsInternalSetSequent Γ := hB.sequent.subset (by intro p hp; simp [hp])
  have h := internalSetTaitProvable_boundedSuccGraph_to_succGraph hSeed hz hx
  have h' := h.weaken (hΓ.insert (isInternalSetSequent_singleton_iff.mp h.sequent)) (by simp)
  exact h'.modusPonens_context hB

theorem internalSetZFTaitProvable_succGraph_of_bounded {Γ z x : V}
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x)
    (hB : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetBoundedSuccGraph z x) Γ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSuccGraph z x) Γ) :=
  .succGraph_of_bounded internalSetZFProvable_successorCompatibilitySentence hz hx hB

end LO.FirstOrder.SetTheory
