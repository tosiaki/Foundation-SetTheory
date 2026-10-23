module

public import Foundation.FirstOrder.SetTheory.InternalSetNameExistenceSeeds
public import Foundation.FirstOrder.SetTheory.InternalSetTaitClosedGraphCall
public import Foundation.FirstOrder.SetTheory.InternalSetBoundSubstitutionQuotation
public import Foundation.FirstOrder.SetTheory.InternalSetExistentialTupleSubstitution

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem fvar_term (n : ℕ) :
    IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar (n : V)) :=
  isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, ofNat_mem_ω n⟩

private def syntacticIsInsert : SyntacticSemiformula ℒₛₑₜ 3 := isInsert

private theorem insertGraph_instance :
    internalSetSubst (ω : V) 0
      (quoteInternalAssignment (internalSetTerms (ω : V) 0)
        ![internalSetFvar (1 : V), internalSetFvar (2 : V), internalSetFvar (0 : V)])
      internalSetFreeIdentityMap
      (internalSetClosedGraphCall (n := 3) (m := 3) ![2,1,0]
        (SetSyntaxQuotation.quoteSetSemisentence (V := V) isInsert)) =
    SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode (fun i : ℕ ↦ (i : V))
        (f“z y x | !syntacticIsInsert z x y” : SyntacticFormula ℒₛₑₜ) := by
  let u : Fin 3 → SyntacticTerm ℒₛₑₜ := ![&1,&2,&0]
  let θ : Semisentence ℒₛₑₜ 3 := f“y x z. !isInsert z x y”
  have hb := quoteInternalBoundSubstitution_mem_function
    (V := V) (fun i : ℕ ↦ (i : V)) (Y := (ω : V)) ofNat_mem_ω u
  have hθ := isInternalSetFormula_quoteSetSemisentence (∅ : V) θ
  rw [internalSetClosedGraphCall_quote]
  change internalSetSubst (ω : V) 0
      (quoteInternalBoundSubstitution (fun i : ℕ ↦ (i : V)) (ω : V) u)
      internalSetFreeIdentityMap (SetSyntaxQuotation.quoteSetSemisentence θ) = _
  rw [internalSetSubst_eq_of_agree hθ zero_mem_ω zero_mem_ω hb hb
    internalSetFreeIdentityMap_mem_function
    (IsInternalAssignment.empty (internalSetTerms (ω : V) (0 : V))).2
    (empty_subset _) (empty_subset _) (fun _ _ ↦ rfl)
    (fun _ h ↦ (not_mem_empty h).elim)]
  simpa only [cast_zero_def] using
    internalSetSubst_quoteSetSemisentence_embSubsts _ ofNat_mem_ω u θ

private theorem adjunction_instance {T : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setAdjunctionExistenceSentence} : V)) :
    InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode (fun i : ℕ ↦ (i : V))
          (f“y x | ∃ z, !syntacticIsInsert z x y” : SyntacticFormula ℒₛₑₜ)} : V) := by
  let c : ℕ → V := fun i ↦ (i : V)
  let φ : SyntacticSemiformula ℒₛₑₜ 2 := f“y x. ∃ z, !syntacticIsInsert z x y”
  have hSeed' : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c (∀⁰* φ)} : V) := hSeed
  exact InternalSetTaitProvable.allClosure_elim_quote c ofNat_mem_ω φ ![&0,&1] hSeed'

private def adjunctionBody : SyntacticSemiformula ℒₛₑₜ 1 :=
  ⤫formula(faf)[ z | y x | !syntacticIsInsert z x y ]

private theorem shift_subst_fvar {p : V}
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p) (n : ℕ) :
    internalSetSyntacticShift (internalSetSyntacticSubst (internalSetFvar (n : V)) p) =
      internalSetSyntacticSubst (internalSetFvar ((n + 1 : ℕ) : V)) p := by
  simpa only [internalSetTermFreeShift_fvar (ofNat_mem_ω n),num_succ_def,cast_zero_def] using
    internalSetSyntacticShift_subst_of_closed hp (fvar_term (V := V) n)

/-- Two actual native child-name existence proofs yield a native proof
of insertion-name existence. Only the fixed adjunction pattern and fixed
equality axioms are quoted; the native child syntax and proofs are arbitrary. -/
theorem internalSetTaitProvable_insertName_exists {T a b : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hA : InternalSetTaitProvable T ({internalSetExs a} : V))
    (hB : InternalSetTaitProvable T ({internalSetExs b} : V))
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setAdjunctionExistenceSentence} : V))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T ({internalSetExs (internalSetInsertName a b)} : V) := by
  let G : V := internalSetExs (internalSetInsertName a b)
  let A : ℕ → V := fun n ↦ internalSetSyntacticSubst (internalSetFvar (n : V)) a
  let B : ℕ → V := fun n ↦ internalSetSyntacticSubst (internalSetFvar (n : V)) b
  let j : V := SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
    SetSyntaxQuotation.setRelCode (fun i : ℕ ↦ (i : V)) adjunctionBody
  let I : V := internalSetSyntacticFree j
  let β : V := quoteInternalAssignment (internalSetTerms (ω : V) 0)
    ![internalSetFvar (1 : V),internalSetFvar (2 : V),internalSetFvar (0 : V)]
  have ha' := ha.mono_free (empty_subset (ω : V))
  have hb' := hb.mono_free (empty_subset (ω : V))
  have hAform (n : ℕ) : IsInternalSetOpenFormula (A n) := ha'.syntacticSubst (fvar_term n)
  have hBform (n : ℕ) : IsInternalSetOpenFormula (B n) := hb'.syntacticSubst (fvar_term n)
  have hG : IsInternalSetSentence G :=
    isInternalSetFormula_exs_iff.mpr ⟨zero_mem_ω, by
      simpa only [num_succ_def,cast_zero_def] using ha.insertName hb⟩
  have hG' := hG.mono_free (empty_subset (ω : V))
  have hGshift : internalSetSyntacticShift G = G :=
    internalSetSyntacticShift_eq_self_of_sentence hG
  have hj : IsInternalSetFormula (ω : V) (1 : V) j :=
    IsInternalSetFormula.quoteFormula _ ofNat_mem_ω adjunctionBody
  have hI : IsInternalSetOpenFormula I := hj.syntacticFree
  have hβentries : ∀ i : Fin 3,
      (![internalSetFvar (1 : V),internalSetFvar (2 : V),internalSetFvar (0 : V)] i) ∈
        internalSetTerms (ω : V) 0 := by
    simp [Fin.forall_fin_succ]
  have hβ : β ∈ internalSetTerms (ω : V) 0 ^ (3 : V) :=
    (quoteInternalAssignment_valid _ hβentries).2
  have hIeq : internalSetSubst (ω : V) 0 β internalSetFreeIdentityMap
      (internalSetClosedGraphCall (n := 3) (m := 3) ![2,1,0]
        (SetSyntaxQuotation.quoteSetSemisentence (V := V) isInsert)) = I := by
    rw [insertGraph_instance]
    exact (internalSetSyntacticFree_quoteFormula adjunctionBody).symm
  let ΓA : V := insert (internalSetNeg (A 0)) ({G} : V)
  let ΓB : V := insert (internalSetNeg (B 0))
    (insert (internalSetNeg (A 1)) ({G} : V))
  let ΓZ : V := insert (internalSetNeg I)
    (insert (internalSetNeg (B 1)) (insert (internalSetNeg (A 2)) ({G} : V)))
  have hΓA : IsInternalSetSequent ΓA :=
    (isInternalSetSequent_singleton_iff.mpr hG').insert (hAform 0).neg
  have hΓB : IsInternalSetSequent ΓB :=
    ((isInternalSetSequent_singleton_iff.mpr hG').insert (hAform 1).neg).insert (hBform 0).neg
  have hΓZ : IsInternalSetSequent ΓZ :=
    (((isInternalSetSequent_singleton_iff.mpr hG').insert (hAform 2).neg).insert
      (hBform 1).neg).insert hI.neg
  have hPosA : InternalSetTaitProvable T (insert (A 2) ΓZ) :=
    internalSetTaitProvable_closed (p := A 2) (hΓZ.insert (hAform 2))
      (by simp [ΓZ]) (by simp [ΓZ])
  have hPosB : InternalSetTaitProvable T (insert (B 1) ΓZ) :=
    internalSetTaitProvable_closed (p := B 1) (hΓZ.insert (hBform 1))
      (by simp [ΓZ]) (by simp [ΓZ])
  have hPosI : InternalSetTaitProvable T (insert I ΓZ) :=
    internalSetTaitProvable_closed (p := I) (hΓZ.insert hI)
      (by simp [ΓZ]) (by simp [ΓZ])
  have hPosA' : InternalSetTaitProvable T
      (insert (internalSetSubst (ω : V) 0 β internalSetFreeIdentityMap
        (internalSetClosedGraphCall (m := 3) ![1] a)) ΓZ) := by
    apply InternalSetTaitProvable.closedGraphCall_intro ![1] (b := β) _ ha hβ hRefl hSymm hRel
    change InternalSetTaitProvable T (insert (internalSetSyntacticSubst (β ‘ (1 : V)) a) ΓZ)
    have hLookup : β ‘ (1 : V) = internalSetFvar (2 : V) :=
      quoteInternalAssignment_value_fin _ hβentries (1 : Fin 3)
    rw [hLookup]
    exact hPosA
  have hPosB' : InternalSetTaitProvable T
      (insert (internalSetSubst (ω : V) 0 β internalSetFreeIdentityMap
        (internalSetClosedGraphCall (m := 3) ![0] b)) ΓZ) := by
    apply InternalSetTaitProvable.closedGraphCall_intro ![0] (b := β) _ hb hβ hRefl hSymm hRel
    change InternalSetTaitProvable T (insert (internalSetSyntacticSubst (β ‘ (0 : V)) b) ΓZ)
    have hLookup : β ‘ (0 : V) = internalSetFvar (1 : V) :=
      quoteInternalAssignment_value_fin _ hβentries (0 : Fin 3)
    rw [hLookup]
    exact hPosB
  have hPosI' := hIeq.symm ▸ hPosI
  let body : V := internalSetAnd (internalSetClosedGraphCall (m := 3) ![1] a)
    (internalSetAnd (internalSetClosedGraphCall (m := 3) ![0] b)
      (internalSetClosedGraphCall (n := 3) (m := 3) ![2,1,0]
        (SetSyntaxQuotation.quoteSetSemisentence (V := V) isInsert)))
  have hbody : IsInternalSetFormula (ω : V) (3 : V) body :=
    isInternalSetFormula_and_iff.mpr ⟨(ha.closedGraphCall ![1]).mono_free (empty_subset _),
      isInternalSetFormula_and_iff.mpr ⟨(hb.closedGraphCall ![0]).mono_free (empty_subset _),
        ((isInternalSetFormula_quoteSetSemisentence (∅ : V) isInsert).closedGraphCall
          ![2,1,0]).mono_free (empty_subset _)⟩⟩
  have hbodyProof : InternalSetTaitProvable T
      (insert (internalSetSubst (ω : V) 0 β internalSetFreeIdentityMap body) ΓZ) := by
    simpa only [body,internalSetSubst,internalSetSubstAt_and zero_mem_ω] using
      hPosA'.and_intro_context (hPosB'.and_intro_context hPosI')
  have hy := InternalSetTaitProvable.exs_intro_subst_quote (n := 2) (b :=
    ![internalSetFvar (2 : V),internalSetFvar (0 : V)]) hbody
    (by simp [Fin.forall_fin_succ]) (fvar_term 1) hΓZ hbodyProof
  have hx := InternalSetTaitProvable.exs_intro_subst_quote (n := 1) (b :=
    ![internalSetFvar (0 : V)])
    (isInternalSetFormula_exs_iff.mpr ⟨ofNat_mem_ω 2,hbody⟩)
    (by simp) (fvar_term 2) hΓZ hy
  have hz := InternalSetTaitProvable.exs_intro_subst_quote (n := 0) (b := ![])
    (isInternalSetFormula_exs_iff.mpr ⟨ofNat_mem_ω 1,
      isInternalSetFormula_exs_iff.mpr ⟨ofNat_mem_ω 2,hbody⟩⟩)
    (fun i ↦ Fin.elim0 i) (fvar_term 0) hΓZ hx
  have hGid : internalSetSubst (ω : V) 0
      (quoteInternalAssignment (internalSetTerms (ω : V) 0) (![] : Fin 0 → V))
      internalSetFreeIdentityMap G = G := by
    apply internalSetSubst_eq_self hG
    refine ⟨zero_mem_ω,?_,internalSetFreeIdentityMap_mem_function,empty_subset _,?_,?_⟩
    · exact (quoteInternalAssignment_valid ![] (fun i ↦ Fin.elim0 i)).2
    · intro i hi
      simp only [zero_def,not_mem_empty] at hi
    · intro x hx
      exact (not_mem_empty hx).elim
  have hCaseZ : InternalSetTaitProvable T ΓZ := by
    rw [show internalSetExs (internalSetExs (internalSetExs body)) = G from rfl,hGid] at hz
    exact hz.weaken hΓZ (by simp [ΓZ])
  have hCaseB : InternalSetTaitProvable T ΓB := by
    have hJ := adjunction_instance hSeed
    have hJ' : InternalSetTaitProvable T (insert (internalSetExs j) ΓB) :=
      hJ.weaken (hΓB.insert (isInternalSetFormula_exs_iff.mpr
        ⟨zero_mem_ω,by simpa only [num_succ_def,cast_zero_def] using hj⟩)) (by simp [j,adjunctionBody])
    apply hJ'.exs_elim hj hΓB
    simpa only [ΓB,ΓZ,I,internalSetShiftSequent_insert,
      internalSetSyntacticShift_neg (hBform 0),internalSetSyntacticShift_neg (hAform 1),
      shift_subst_fvar hb 0,shift_subst_fvar ha 1,A,B,
      internalSetShiftSequent_eq_self_of_sentences (Γ := ({G} : V))
        (by intro p hp; exact (mem_singleton_iff.mp hp) ▸ hG)] using hCaseZ
  have hCaseA : InternalSetTaitProvable T ΓA := by
    have hB' := hB.weaken (hΓA.insert
      (isInternalSetSequent_singleton_iff.mp hB.sequent)) (by simp)
    apply hB'.exs_elim hb' hΓA
    rw [internalSetSyntacticFree_eq_subst_of_closed hb]
    simpa only [ΓA,ΓB,internalSetShiftSequent_insert,
      internalSetSyntacticShift_neg (hAform 0),shift_subst_fvar ha 0,A,B,
      internalSetShiftSequent_eq_self_of_sentences (Γ := ({G} : V))
        (by intro p hp; exact (mem_singleton_iff.mp hp) ▸ hG)] using hCaseB
  have hA' := hA.weaken ((isInternalSetSequent_singleton_iff.mpr hG').insert
    (isInternalSetSequent_singleton_iff.mp hA.sequent)) (by simp)
  apply hA'.exs_elim ha' (isInternalSetSequent_singleton_iff.mpr hG')
  rw [internalSetSyntacticFree_eq_subst_of_closed ha,
    internalSetShiftSequent_eq_self_of_sentences (Γ := ({G} : V))
      (by intro p hp; exact (mem_singleton_iff.mp hp) ▸ hG)]
  exact hCaseA

/-- Concrete native ZF insertion-name existence, with no standardness
assumption on either child formula or either supplied proof. -/
theorem internalSetZFProvable_insertName_exists {a b : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hA : InternalSetZFProvable (internalSetExs a))
    (hB : InternalSetZFProvable (internalSetExs b)) :
    InternalSetZFProvable (internalSetExs (internalSetInsertName a b)) := by
  exact internalSetTaitProvable_insertName_exists ha hb hA hB
    (by rw [quote_setAdjunctionExistenceSentence]; exact internalSetZFProvable_adjunction_exists)
    (quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.refl))
    (quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.symm))
    (fun r ↦ quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ (Theory.eqAxiom.relExt (L := ℒₛₑₜ) r)))

end LO.FirstOrder.SetTheory
