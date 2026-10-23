module

public import Foundation.FirstOrder.SetTheory.InternalSetNameUniquenessSeeds
public import Foundation.FirstOrder.SetTheory.InternalSetBoundSubstitutionQuotation

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Six-variable matrix with direct equality atoms and literal insertion calls. -/
def setInsertCongruenceMatrix : Semisentence ℒₛₑₜ 6 :=
  “#3 = #2 → #1 = #0 →
    !!(f“v y u x w z. !isInsert z x y” : Semisentence ℒₛₑₜ 6) →
    !!(f“v y u x w z. !isInsert w u v” : Semisentence ℒₛₑₜ 6) → #5 = #4”

/-- Fixed insertion congruence, with direct equality atoms and the exact
graph-call wrappers used by the native insertion-name constructor. -/
def setInsertCongruenceSentence : Sentence ℒₛₑₜ := ∀⁰* setInsertCongruenceMatrix

theorem zf_provable_insertCongruenceSentence :
    𝗭𝗙 ⊢ setInsertCongruenceSentence := by
  apply provable_of_models.{0} 𝗭𝗙 setInsertCongruenceSentence
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  simp [setInsertCongruenceSentence,setInsertCongruenceMatrix,models_iff]
  intro e hX hY hI hJ
  rw [hI,hJ,hX,hY]

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The exact insertion graph conjunct after replacing its three bound terms.
The order of the replacement tuple is y,x,z, as in InsertName. -/
noncomputable def internalSetInsertGraph (z x y : V) : V :=
  internalSetSubst (ω : V) 0
    (quoteInternalAssignment (internalSetTerms (ω : V) 0) ![y,x,z])
    internalSetFreeIdentityMap
    (internalSetClosedGraphCall (n := 3) (m := 3) ![2,1,0]
      (SetSyntaxQuotation.quoteSetSemisentence isInsert))

/-- Grammar of the literal graph after substituting any three native terms. -/
theorem internalSetInsertGraph_formula {z x y : V}
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x)
    (hy : IsInternalSetTerm (ω : V) (0 : V) y) :
    IsInternalSetOpenFormula (internalSetInsertGraph z x y) := by
  have hp := ((isInternalSetFormula_quoteSetSemisentence (∅ : V) isInsert).closedGraphCall
    (m := 3) ![2,1,0]).mono_free (empty_subset (ω : V))
  apply hp.subst zero_mem_ω _ internalSetFreeIdentityMap_mem_function
  exact (quoteInternalAssignment_valid ![y,x,z]
    (by simp [Fin.forall_fin_succ,mem_internalSetTerms,hz,hx,hy])).2

/-- An actual native proof of the fixed congruence seed. -/
theorem internalSetZFProvable_insertCongruenceSentence :
    InternalSetZFProvable
      (SetSyntaxQuotation.quoteSetSentence (V := V) setInsertCongruenceSentence) :=
  internalSetZFProvable_of_provable zf_provable_insertCongruenceSentence

private def insertGraphPattern : Semisentence ℒₛₑₜ 3 :=
  f“y x z. !isInsert z x y”

private def freeIsInsert : Semiformula ℒₛₑₜ (Fin 6) 3 := Rewriting.emb isInsert

private theorem insertGraph_quote {ξ : Type*} (c : ξ → V)
    (hc : ∀ i, c i ∈ (ω : V)) (z x y : ξ) :
    internalSetInsertGraph (internalSetFvar (c z))
      (internalSetFvar (c x)) (internalSetFvar (c y)) =
      SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c
        (Rew.embSubsts ![(Semiterm.fvar y : Semiterm ℒₛₑₜ ξ 0),
          Semiterm.fvar x,Semiterm.fvar z] ▹ insertGraphPattern) := by
  let u : Fin 3 → Semiterm ℒₛₑₜ ξ 0 :=
    ![Semiterm.fvar y,Semiterm.fvar x,Semiterm.fvar z]
  have hθ := isInternalSetFormula_quoteSetSemisentence (∅ : V) insertGraphPattern
  have hu := quoteInternalBoundSubstitution_mem_function c hc u
  unfold internalSetInsertGraph
  rw [internalSetClosedGraphCall_quote]
  change internalSetSubst (ω : V) 0
    (quoteInternalBoundSubstitution c (ω : V) u) internalSetFreeIdentityMap
    (SetSyntaxQuotation.quoteSetSemisentence insertGraphPattern) = _
  rw [internalSetSubst_eq_of_agree hθ zero_mem_ω zero_mem_ω hu hu
    internalSetFreeIdentityMap_mem_function
    (IsInternalAssignment.empty (internalSetTerms (ω : V) (0 : V))).2
    (empty_subset _) (empty_subset _) (fun _ _ ↦ rfl)
    (fun _ h ↦ (not_mem_empty h).elim)]
  simpa only [cast_zero_def] using
    internalSetSubst_quoteSetSemisentence_embSubsts c hc u insertGraphPattern

/-- Instantiate the fixed congruence seed at arbitrary valid native terms.
Only the six-term external pattern is quoted, never any native child name. -/
theorem internalSetTaitProvable_insert_congr_instance {T z w x u y v : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setInsertCongruenceSentence} : V))
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hw : IsInternalSetTerm (ω : V) (0 : V) w)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x)
    (hu : IsInternalSetTerm (ω : V) (0 : V) u)
    (hy : IsInternalSetTerm (ω : V) (0 : V) y)
    (hv : IsInternalSetTerm (ω : V) (0 : V) v) :
    InternalSetTaitProvable T ({internalSetImp (internalSetRel (0 : V) x u)
      (internalSetImp (internalSetRel (0 : V) y v)
        (internalSetImp (internalSetInsertGraph z x y)
          (internalSetImp (internalSetInsertGraph w u v)
            (internalSetRel (0 : V) z w))))} : V) := by
  obtain ⟨zi,hzi,rfl⟩ := hz.exists_fvar_of_zero
  obtain ⟨wi,hwi,rfl⟩ := hw.exists_fvar_of_zero
  obtain ⟨xi,hxi,rfl⟩ := hx.exists_fvar_of_zero
  obtain ⟨ui,hui,rfl⟩ := hu.exists_fvar_of_zero
  obtain ⟨yi,hyi,rfl⟩ := hy.exists_fvar_of_zero
  obtain ⟨vi,hvi,rfl⟩ := hv.exists_fvar_of_zero
  let c : Fin 6 → V := ![zi,wi,xi,ui,yi,vi]
  have hc : ∀ i, c i ∈ (ω : V) := by
    simp [c,Fin.forall_fin_succ,hzi,hwi,hxi,hui,hyi,hvi]
  let φ : Semiformula ℒₛₑₜ (Fin 6) 6 :=
    “#3 = #2 → #1 = #0 →
      !!(f“v y u x w z. !freeIsInsert z x y” : Semiformula ℒₛₑₜ (Fin 6) 6) →
      !!(f“v y u x w z. !freeIsInsert w u v” : Semiformula ℒₛₑₜ (Fin 6) 6) → #5 = #4”
  have hSeed' : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c (∀⁰* φ)} : V) := hSeed
  have hInst := InternalSetTaitProvable.allClosure_elim_quote c hc φ
    (![(&5 : Semiterm ℒₛₑₜ (Fin 6) 0),&4,&3,&2,&1,&0]) hSeed'
  have hCode : SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode c
      (φ ⇜ ![(&5 : Semiterm ℒₛₑₜ (Fin 6) 0),&4,&3,&2,&1,&0]) =
      internalSetImp (internalSetRel (0 : V) (internalSetFvar xi) (internalSetFvar ui))
        (internalSetImp (internalSetRel (0 : V) (internalSetFvar yi) (internalSetFvar vi))
          (internalSetImp (internalSetInsertGraph (internalSetFvar zi)
            (internalSetFvar xi) (internalSetFvar yi))
            (internalSetImp (internalSetInsertGraph (internalSetFvar wi)
              (internalSetFvar ui) (internalSetFvar vi))
              (internalSetRel (0 : V) (internalSetFvar zi) (internalSetFvar wi))))) := by
    change SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode c
      ((“&2 = &3” : Semiformula ℒₛₑₜ (Fin 6) 0) ➝
        ((“&4 = &5” : Semiformula ℒₛₑₜ (Fin 6) 0) ➝
          ((Rew.embSubsts ![(&4 : Semiterm ℒₛₑₜ (Fin 6) 0),&2,&0] ▹ insertGraphPattern) ➝
            ((Rew.embSubsts ![(&5 : Semiterm ℒₛₑₜ (Fin 6) 0),&3,&1] ▹ insertGraphPattern) ➝
              (“&0 = &1” : Semiformula ℒₛₑₜ (Fin 6) 0))))) = _
    rw [← internalSetImp_quoteFormula,← internalSetImp_quoteFormula,
      ← internalSetImp_quoteFormula,← internalSetImp_quoteFormula,
      ← insertGraph_quote c hc (0 : Fin 6) 2 4,
      ← insertGraph_quote c hc (1 : Fin 6) 3 5]
    rfl
  exact hCode ▸ hInst

/-- Insertion congruence combines actual contextual equality and graph proofs. -/
theorem InternalSetTaitProvable.insert_congr_context {T Γ z w x u y v : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setInsertCongruenceSentence} : V))
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hw : IsInternalSetTerm (ω : V) (0 : V) w)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x)
    (hu : IsInternalSetTerm (ω : V) (0 : V) u)
    (hy : IsInternalSetTerm (ω : V) (0 : V) y)
    (hv : IsInternalSetTerm (ω : V) (0 : V) v)
    (hX : InternalSetTaitProvable T (insert (internalSetRel (0 : V) x u) Γ))
    (hY : InternalSetTaitProvable T (insert (internalSetRel (0 : V) y v) Γ))
    (hI : InternalSetTaitProvable T (insert (internalSetInsertGraph z x y) Γ))
    (hJ : InternalSetTaitProvable T (insert (internalSetInsertGraph w u v) Γ)) :
    InternalSetTaitProvable T (insert (internalSetRel (0 : V) z w) Γ) := by
  have hΓ : IsInternalSetSequent Γ := hX.sequent.subset (by intro p hp; simp [hp])
  have hInst := internalSetTaitProvable_insert_congr_instance hSeed hz hw hx hu hy hv
  have hInstΓ := hInst.weaken
    (hΓ.insert (isInternalSetSequent_singleton_iff.mp hInst.sequent)) (by simp)
  exact (((hInstΓ.modusPonens_context hX).modusPonens_context hY).modusPonens_context hI).modusPonens_context hJ

end LO.FirstOrder.SetTheory
