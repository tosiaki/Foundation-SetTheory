module

public import Foundation.FirstOrder.SetTheory.InternalSetPairNameIntroduction

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- One fixed external ordered-pair existence seed, retaining the
formula-call wrapper that occurs in the native PairName constructor. -/
def setPairingExistenceSentence : Sentence ℒₛₑₜ :=
  f“∀ x y, ∃ z, !kpair.dfn z x y”

theorem zf_provable_pairingExistenceSentence : 𝗭𝗙 ⊢ setPairingExistenceSentence := by
  apply provable_of_models.{0} 𝗭𝗙 setPairingExistenceSentence
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  simp [setPairingExistenceSentence,models_iff]

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem internalSetZFProvable_pairingExistenceSentence :
    InternalSetZFProvable
      (SetSyntaxQuotation.quoteSetSentence (V := V) setPairingExistenceSentence) :=
  internalSetZFProvable_of_provable zf_provable_pairingExistenceSentence

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem fresh_term (n : ℕ) :
    IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar (n : V)) :=
  isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,ofNat_mem_ω n⟩

private def syntacticKPair : SyntacticSemiformula ℒₛₑₜ 3 := kpair.dfn

private def pairingBody : SyntacticSemiformula ℒₛₑₜ 1 :=
  ⤫formula(faf)[ z | y x | !syntacticKPair z x y ]

private theorem pairing_instance {T : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setPairingExistenceSentence} : V)) :
    InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode (fun i : ℕ ↦ (i : V))
          (f“y x | ∃ z, !syntacticKPair z x y” : SyntacticFormula ℒₛₑₜ)} : V) := by
  let c : ℕ → V := fun i ↦ (i : V)
  let φ : SyntacticSemiformula ℒₛₑₜ 2 := f“y x. ∃ z, !syntacticKPair z x y”
  have hSeed' : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c (∀⁰* φ)} : V) := hSeed
  exact InternalSetTaitProvable.allClosure_elim_quote c ofNat_mem_ω φ ![&0,&1] hSeed'

private theorem pairGraph_fresh :
    internalSetPairGraph (internalSetFvar (0 : V))
      (internalSetFvar (2 : V)) (internalSetFvar (1 : V)) =
      internalSetSyntacticFree
        (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
          SetSyntaxQuotation.setRelCode (fun i : ℕ ↦ (i : V)) pairingBody) := by
  let θ : Semisentence ℒₛₑₜ 3 := f“y x z. !kpair.dfn z x y”
  unfold internalSetPairGraph
  rw [internalSetClosedGraphCall_quote]
  change internalSetSubst (ω : V) 0
    (quoteInternalAssignment (internalSetTerms (ω : V) 0)
      (fun i : Fin 3 ↦ internalSetFvar (((![1,2,0] : Fin 3 → ℕ) i : ℕ) : V)))
    internalSetFreeIdentityMap (SetSyntaxQuotation.quoteSetSemisentence θ) = _
  rw [internalSetSubst_quoteSetSemisentence_fvars (fun i : ℕ ↦ (i : V))
    ofNat_mem_ω (![1,2,0] : Fin 3 → ℕ) θ]
  exact (internalSetSyntacticFree_quoteFormula pairingBody).symm

private theorem shift_instance {p : V}
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p) (n : ℕ) :
    internalSetSyntacticShift (internalSetSyntacticSubst (internalSetFvar (n : V)) p) =
      internalSetSyntacticSubst (internalSetFvar ((n + 1 : ℕ) : V)) p := by
  simpa only [internalSetTermFreeShift_fvar (ofNat_mem_ω n),num_succ_def,cast_zero_def] using
    internalSetSyntacticShift_subst_of_closed hp (fresh_term (V := V) n)

/-- Actual native PairName existence from arbitrary native child
existence proofs. Only a fixed external pairing theorem is quoted.
The three witness eliminations shift every pre-existing assumption. -/
theorem internalSetTaitProvable_pairName_exists {T a b : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hA : InternalSetTaitProvable T ({internalSetExs a} : V))
    (hB : InternalSetTaitProvable T ({internalSetExs b} : V))
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setPairingExistenceSentence} : V))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T ({internalSetExs (internalSetPairName a b)} : V) := by
  let G : V := internalSetExs (internalSetPairName a b)
  let A : ℕ → V := fun n ↦ internalSetSyntacticSubst (internalSetFvar (n : V)) a
  let B : ℕ → V := fun n ↦ internalSetSyntacticSubst (internalSetFvar (n : V)) b
  let j : V := SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
    SetSyntaxQuotation.setRelCode (fun i : ℕ ↦ (i : V)) pairingBody
  let I : V := internalSetSyntacticFree j
  have ha' := ha.mono_free (empty_subset (ω : V))
  have hb' := hb.mono_free (empty_subset (ω : V))
  have hAform (n : ℕ) : IsInternalSetOpenFormula (A n) := ha'.syntacticSubst (fresh_term n)
  have hBform (n : ℕ) : IsInternalSetOpenFormula (B n) := hb'.syntacticSubst (fresh_term n)
  have hG : IsInternalSetSentence G :=
    isInternalSetFormula_exs_iff.mpr ⟨zero_mem_ω,by
      simpa only [num_succ_def,cast_zero_def] using ha.pairName hb⟩
  have hG' := hG.mono_free (empty_subset (ω : V))
  have hj : IsInternalSetFormula (ω : V) (1 : V) j :=
    IsInternalSetFormula.quoteFormula _ ofNat_mem_ω pairingBody
  have hI : IsInternalSetOpenFormula I := hj.syntacticFree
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
  have hCaseZ : InternalSetTaitProvable T ΓZ := by
    have hGraph : InternalSetTaitProvable T (insert
        (internalSetPairGraph (internalSetFvar (0 : V))
          (internalSetFvar (2 : V)) (internalSetFvar (1 : V))) ΓZ) := by
      rw [pairGraph_fresh]
      exact hPosI
    have hPair := InternalSetTaitProvable.pairName_intro ha hb
      (fresh_term 0) (fresh_term 2) (fresh_term 1) hPosA hPosB hGraph hRefl hSymm hRel
    have hEx := InternalSetTaitProvable.exs_intro_context
      ((ha.pairName hb).mono_free (empty_subset _)) (fresh_term 0) hΓZ hPair
    exact hEx.weaken hΓZ (by simp [ΓZ,G])
  have hCaseB : InternalSetTaitProvable T ΓB := by
    have hJ := pairing_instance hSeed
    have hJ' : InternalSetTaitProvable T (insert (internalSetExs j) ΓB) :=
      hJ.weaken (hΓB.insert (isInternalSetFormula_exs_iff.mpr
        ⟨zero_mem_ω,by simpa only [num_succ_def,cast_zero_def] using hj⟩))
        (by simp [j,pairingBody])
    apply hJ'.exs_elim hj hΓB
    simpa only [ΓB,ΓZ,I,internalSetShiftSequent_insert,
      internalSetSyntacticShift_neg (hBform 0),internalSetSyntacticShift_neg (hAform 1),
      shift_instance hb 0,shift_instance ha 1,A,B,
      internalSetShiftSequent_eq_self_of_sentences (Γ := ({G} : V))
        (by intro p hp; exact (mem_singleton_iff.mp hp) ▸ hG)] using hCaseZ
  have hCaseA : InternalSetTaitProvable T ΓA := by
    have hB' := hB.weaken
      (hΓA.insert (isInternalSetSequent_singleton_iff.mp hB.sequent)) (by simp)
    apply hB'.exs_elim hb' hΓA
    rw [internalSetSyntacticFree_eq_subst_of_closed hb]
    simpa only [ΓA,ΓB,internalSetShiftSequent_insert,
      internalSetSyntacticShift_neg (hAform 0),shift_instance ha 0,A,B,
      internalSetShiftSequent_eq_self_of_sentences (Γ := ({G} : V))
        (by intro p hp; exact (mem_singleton_iff.mp hp) ▸ hG)] using hCaseB
  have hA' := hA.weaken ((isInternalSetSequent_singleton_iff.mpr hG').insert
    (isInternalSetSequent_singleton_iff.mp hA.sequent)) (by simp)
  apply hA'.exs_elim ha' (isInternalSetSequent_singleton_iff.mpr hG')
  rw [internalSetSyntacticFree_eq_subst_of_closed ha,
    internalSetShiftSequent_eq_self_of_sentences (Γ := ({G} : V))
      (by intro p hp; exact (mem_singleton_iff.mp hp) ▸ hG)]
  exact hCaseA

/-- ZF PairName existence uses actual native proofs for both children. -/
theorem internalSetZFProvable_pairName_exists {a b : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hA : InternalSetZFProvable (internalSetExs a))
    (hB : InternalSetZFProvable (internalSetExs b)) :
    InternalSetZFProvable (internalSetExs (internalSetPairName a b)) :=
  internalSetTaitProvable_pairName_exists ha hb hA hB
    internalSetZFProvable_pairingExistenceSentence
    (quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.refl))
    (quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.symm))
    (fun r ↦ quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ (Theory.eqAxiom.relExt (L := ℒₛₑₜ) r)))

end LO.FirstOrder.SetTheory
