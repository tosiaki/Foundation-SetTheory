module

public import Foundation.FirstOrder.SetTheory.InternalSetInsertFunctionality

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Four-variable matrix: the insertion call keeps its literal wrappers,
while equality and membership outside the call are direct atoms. -/
def setInsertMembershipMatrix : Semisentence ℒₛₑₜ 4 :=
  “!!(f“y x z w. !isInsert z x y” : Semisentence ℒₛₑₜ 4) →
    (#3 ∈ #2 ↔ (#3 = #1 ∨ #3 ∈ #0))”

def setInsertMembershipSentence : Sentence ℒₛₑₜ := ∀⁰* setInsertMembershipMatrix

/-- Only this fixed external insertion theorem is established by ordinary
ZF model completeness. No arbitrary native formula is reflected. -/
theorem zf_provable_insertMembershipSentence : 𝗭𝗙 ⊢ setInsertMembershipSentence := by
  apply provable_of_models.{0} 𝗭𝗙 setInsertMembershipSentence
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  simp [setInsertMembershipSentence,setInsertMembershipMatrix,models_iff]
  intro e hI
  rw [hI]
  simp

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A concrete native ZF derivation of the fixed membership seed. -/
theorem internalSetZFProvable_insertMembershipSentence :
    InternalSetZFProvable
      (SetSyntaxQuotation.quoteSetSentence (V := V) setInsertMembershipSentence) :=
  internalSetZFProvable_of_provable zf_provable_insertMembershipSentence

private def insertGraphPattern : Semisentence ℒₛₑₜ 3 :=
  f“y x z. !isInsert z x y”

private def freeIsInsert : Semiformula ℒₛₑₜ (Fin 4) 3 := Rewriting.emb isInsert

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

/-- Instantiate the single fixed seed at arbitrary valid native terms,
including native free labels with no external natural-number decoder. -/
theorem internalSetTaitProvable_insert_membership_instance {T w z x y : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setInsertMembershipSentence} : V))
    (hw : IsInternalSetTerm (ω : V) (0 : V) w)
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x)
    (hy : IsInternalSetTerm (ω : V) (0 : V) y) :
    InternalSetTaitProvable T ({internalSetImp (internalSetInsertGraph z x y)
      (internalSetAnd
        (internalSetImp (internalSetRel (1 : V) w z)
          (internalSetOr (internalSetRel (0 : V) w x) (internalSetRel (1 : V) w y)))
        (internalSetImp
          (internalSetOr (internalSetRel (0 : V) w x) (internalSetRel (1 : V) w y))
          (internalSetRel (1 : V) w z)))} : V) := by
  obtain ⟨wi,hwi,rfl⟩ := hw.exists_fvar_of_zero
  obtain ⟨zi,hzi,rfl⟩ := hz.exists_fvar_of_zero
  obtain ⟨xi,hxi,rfl⟩ := hx.exists_fvar_of_zero
  obtain ⟨yi,hyi,rfl⟩ := hy.exists_fvar_of_zero
  let c : Fin 4 → V := ![wi,zi,xi,yi]
  have hc : ∀ i, c i ∈ (ω : V) := by
    simp [c,Fin.forall_fin_succ,hwi,hzi,hxi,hyi]
  let φ : Semiformula ℒₛₑₜ (Fin 4) 4 :=
    “!!(f“y x z w. !freeIsInsert z x y” : Semiformula ℒₛₑₜ (Fin 4) 4) →
      (#3 ∈ #2 ↔ (#3 = #1 ∨ #3 ∈ #0))”
  have hSeed' : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c (∀⁰* φ)} : V) := hSeed
  have hInst := InternalSetTaitProvable.allClosure_elim_quote c hc φ
    (![(&3 : Semiterm ℒₛₑₜ (Fin 4) 0),&2,&1,&0]) hSeed'
  have hCode : SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode c
      (φ ⇜ ![(&3 : Semiterm ℒₛₑₜ (Fin 4) 0),&2,&1,&0]) =
      internalSetImp
        (internalSetInsertGraph (internalSetFvar zi) (internalSetFvar xi) (internalSetFvar yi))
        (internalSetAnd
          (internalSetImp (internalSetRel (1 : V) (internalSetFvar wi) (internalSetFvar zi))
            (internalSetOr
              (internalSetRel (0 : V) (internalSetFvar wi) (internalSetFvar xi))
              (internalSetRel (1 : V) (internalSetFvar wi) (internalSetFvar yi))))
          (internalSetImp
            (internalSetOr
              (internalSetRel (0 : V) (internalSetFvar wi) (internalSetFvar xi))
              (internalSetRel (1 : V) (internalSetFvar wi) (internalSetFvar yi)))
            (internalSetRel (1 : V) (internalSetFvar wi) (internalSetFvar zi)))) := by
    change SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode c
      ((Rew.embSubsts ![(&3 : Semiterm ℒₛₑₜ (Fin 4) 0),&2,&1] ▹ insertGraphPattern) ➝
        (“&0 ∈ &1 ↔ (&0 = &2 ∨ &0 ∈ &3)” : Semiformula ℒₛₑₜ (Fin 4) 0)) = _
    rw [← internalSetImp_quoteFormula,← insertGraph_quote c hc (1 : Fin 4) 2 3]
    change internalSetImp
      (internalSetInsertGraph (internalSetFvar zi) (internalSetFvar xi) (internalSetFvar yi))
      (internalSetAnd
        (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode SetSyntaxQuotation.setRelCode c
          ((“&0 ∈ &1” : Semiformula ℒₛₑₜ (Fin 4) 0) ➝ “&0 = &2 ∨ &0 ∈ &3”))
        (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode SetSyntaxQuotation.setRelCode c
          ((“&0 = &2 ∨ &0 ∈ &3” : Semiformula ℒₛₑₜ (Fin 4) 0) ➝ “&0 ∈ &1”))) = _
    rw [← internalSetImp_quoteFormula,← internalSetImp_quoteFormula]
    rfl
  exact hCode ▸ hInst

private theorem insert_membership_context {T Γ w z x y : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setInsertMembershipSentence} : V))
    (hw : IsInternalSetTerm (ω : V) (0 : V) w)
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x)
    (hy : IsInternalSetTerm (ω : V) (0 : V) y)
    (hI : InternalSetTaitProvable T (insert (internalSetInsertGraph z x y) Γ)) :
    InternalSetTaitProvable T (insert
      (internalSetAnd
        (internalSetImp (internalSetRel (1 : V) w z)
          (internalSetOr (internalSetRel (0 : V) w x) (internalSetRel (1 : V) w y)))
        (internalSetImp
          (internalSetOr (internalSetRel (0 : V) w x) (internalSetRel (1 : V) w y))
          (internalSetRel (1 : V) w z))) Γ) := by
  have hΓ : IsInternalSetSequent Γ := hI.sequent.subset (by intro p hp; simp [hp])
  have hInst := internalSetTaitProvable_insert_membership_instance hSeed hw hz hx hy
  have hInstΓ := hInst.weaken
    (hΓ.insert (isInternalSetSequent_singleton_iff.mp hInst.sequent)) (by simp)
  exact hInstΓ.modusPonens_context hI

/-- Equality to the inserted point gives membership in the insertion,
by actual native contextual rules and the fixed membership seed. -/
theorem InternalSetTaitProvable.insert_mem_of_eq {T Γ w z x y : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setInsertMembershipSentence} : V))
    (hw : IsInternalSetTerm (ω : V) (0 : V) w)
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x)
    (hy : IsInternalSetTerm (ω : V) (0 : V) y)
    (hI : InternalSetTaitProvable T (insert (internalSetInsertGraph z x y) Γ))
    (hEq : InternalSetTaitProvable T (insert (internalSetRel (0 : V) w x) Γ)) :
    InternalSetTaitProvable T (insert (internalSetRel (1 : V) w z) Γ) := by
  have hBack := (insert_membership_context hSeed hw hz hx hy hI).and_elim_right_context
  have hMem : IsInternalSetOpenFormula (internalSetRel (1 : V) w y) :=
    isInternalSetFormula_rel_iff.mpr ⟨zero_mem_ω,by simp,hw,hy⟩
  exact hBack.modusPonens_context (hEq.or_intro_left_context hMem)

/-- Membership in the old set gives membership after insertion. -/
theorem InternalSetTaitProvable.insert_mem_of_mem {T Γ w z x y : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setInsertMembershipSentence} : V))
    (hw : IsInternalSetTerm (ω : V) (0 : V) w)
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x)
    (hy : IsInternalSetTerm (ω : V) (0 : V) y)
    (hI : InternalSetTaitProvable T (insert (internalSetInsertGraph z x y) Γ))
    (hMem : InternalSetTaitProvable T (insert (internalSetRel (1 : V) w y) Γ)) :
    InternalSetTaitProvable T (insert (internalSetRel (1 : V) w z) Γ) := by
  have hBack := (insert_membership_context hSeed hw hz hx hy hI).and_elim_right_context
  have hEq : IsInternalSetOpenFormula (internalSetRel (0 : V) w x) :=
    isInternalSetFormula_rel_iff.mpr ⟨zero_mem_ω,by simp,hw,hx⟩
  exact hBack.modusPonens_context (hMem.or_intro_right_context hEq)

/-- Disequality from the inserted point and nonmembership in the old
set give nonmembership in the insertion. All three premises are actual
native proofs with the same arbitrary native side context. -/
theorem InternalSetTaitProvable.insert_not_mem {T Γ w z x y : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setInsertMembershipSentence} : V))
    (hw : IsInternalSetTerm (ω : V) (0 : V) w)
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x)
    (hy : IsInternalSetTerm (ω : V) (0 : V) y)
    (hI : InternalSetTaitProvable T (insert (internalSetInsertGraph z x y) Γ))
    (hNEq : InternalSetTaitProvable T (insert (internalSetNRel (0 : V) w x) Γ))
    (hNMem : InternalSetTaitProvable T (insert (internalSetNRel (1 : V) w y) Γ)) :
    InternalSetTaitProvable T (insert (internalSetNRel (1 : V) w z) Γ) := by
  have hΓ : IsInternalSetSequent Γ := hI.sequent.subset (by intro p hp; simp [hp])
  have hMem : IsInternalSetOpenFormula (internalSetRel (1 : V) w z) :=
    isInternalSetFormula_rel_iff.mpr ⟨zero_mem_ω,by simp,hw,hz⟩
  have hEq : IsInternalSetOpenFormula (internalSetRel (0 : V) w x) :=
    isInternalSetFormula_rel_iff.mpr ⟨zero_mem_ω,by simp,hw,hx⟩
  have hOld : IsInternalSetOpenFormula (internalSetRel (1 : V) w y) :=
    isInternalSetFormula_rel_iff.mpr ⟨zero_mem_ω,by simp,hw,hy⟩
  have hOr := isInternalSetFormula_or_iff.mpr ⟨hEq,hOld⟩
  have hForw := (insert_membership_context hSeed hw hz hx hy hI).and_elim_left_context
  have hExpanded := hForw.imp_expand_context hMem
  have hPositive : InternalSetTaitProvable T (insert
      (internalSetOr (internalSetRel (0 : V) w x) (internalSetRel (1 : V) w y))
      (insert (internalSetNeg (internalSetRel (1 : V) w z)) Γ)) := by
    have hSwap : ∀ p q : V, insert p (insert q Γ) = insert q (insert p Γ) := by
      intro p q
      ext u
      simp [or_left_comm]
    exact hSwap _ _ ▸ hExpanded
  have hNegative : InternalSetTaitProvable T (insert
      (internalSetNeg (internalSetOr (internalSetRel (0 : V) w x) (internalSetRel (1 : V) w y)))
      (insert (internalSetNeg (internalSetRel (1 : V) w z)) Γ)) := by
    have hNeg : InternalSetTaitProvable T (insert
        (internalSetNeg (internalSetOr (internalSetRel (0 : V) w x) (internalSetRel (1 : V) w y))) Γ) := by
      simpa only [internalSetNeg_or,internalSetNeg_rel] using hNEq.and_intro_context hNMem
    exact hNeg.weaken ((hΓ.insert hMem.neg).insert hOr.neg) (by
      intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · simp
      · simp [hp])
  simpa only [internalSetNeg_rel] using hPositive.cut hNegative (hΓ.insert hMem.neg) hOr

end LO.FirstOrder.SetTheory

