module

public import Foundation.FirstOrder.SetTheory.InternalSetNameConstructors
public import Foundation.FirstOrder.SetTheory.InternalSetNameExistenceSeeds
public import Foundation.FirstOrder.SetTheory.InternalSetTaitClosedGraphCall
public import Foundation.FirstOrder.SetTheory.InternalSetExistentialTupleOpening

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- One fixed successor-existence theorem with exactly the literal graph
call used by the successor-name constructor. -/
def setSuccessorExistenceSentence : Sentence ℒₛₑₜ :=
  f“∀ x, ∃ z, !isSucc z x”

theorem zf_provable_successorExistenceSentence :
    𝗭𝗙 ⊢ setSuccessorExistenceSentence := by
  apply provable_of_models.{0} 𝗭𝗙 setSuccessorExistenceSentence
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  simp [setSuccessorExistenceSentence,models_iff]

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The literal binary successor-graph instance, with substitution tuple
child,output in the context of the constructor's existential body. -/
noncomputable def internalSetSuccGraph (z x : V) : V :=
  internalSetSubst (ω : V) 0
    (quoteInternalAssignment (internalSetTerms (ω : V) 0) ![x,z])
    internalSetFreeIdentityMap
    (internalSetClosedGraphCall (n := 2) (m := 2) ![1,0]
      (SetSyntaxQuotation.quoteSetSemisentence isSucc))

theorem internalSetSuccGraph_formula {z x : V}
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x) :
    IsInternalSetOpenFormula (internalSetSuccGraph z x) := by
  have hp := ((isInternalSetFormula_quoteSetSemisentence (∅ : V) isSucc).closedGraphCall
    (m := 2) ![1,0]).mono_free (empty_subset (ω : V))
  apply hp.subst zero_mem_ω _ internalSetFreeIdentityMap_mem_function
  exact (quoteInternalAssignment_valid ![x,z]
    (by simp [Fin.forall_fin_succ,mem_internalSetTerms,hz,hx])).2

theorem internalSetSyntacticShift_succGraph {z x : V}
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x) :
    internalSetSyntacticShift (internalSetSuccGraph z x) =
      internalSetSuccGraph (internalSetTermFreeShift z) (internalSetTermFreeShift x) := by
  have hp := (isInternalSetFormula_quoteSetSemisentence (∅ : V) isSucc).closedGraphCall
    (m := 2) ![1,0]
  have hTerms : ∀ i : Fin 2, IsInternalSetTerm (ω : V) (0 : V) (![x,z] i) := by
    intro i
    exact Fin.cases hx (fun j ↦ Fin.cases hz (fun k ↦ Fin.elim0 k) j) i
  have hTuple : (fun i : Fin 2 ↦ internalSetTermFreeShift (![x,z] i)) =
      ![internalSetTermFreeShift x,internalSetTermFreeShift z] := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ Fin.elim0 k) j) i
  unfold internalSetSuccGraph
  rw [internalSetSyntacticShift_subst_quote ![x,z] hp hTerms,hTuple]

private noncomputable def succBody (a : V) : V :=
  internalSetAnd (internalSetClosedGraphCall (m := 2) ![0] a)
    (internalSetClosedGraphCall (n := 2) (m := 2) ![1,0]
      (SetSyntaxQuotation.quoteSetSemisentence isSucc))

private theorem succBody_formula {a : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a) :
    IsInternalSetFormula (∅ : V) (2 : V) (succBody a) :=
  isInternalSetFormula_and_iff.mpr ⟨ha.closedGraphCall ![0],
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) isSucc).closedGraphCall ![1,0]⟩

/-- Introduce the exact successor-name syntax from actual child and
literal successor-graph derivations in the same arbitrary side context. -/
theorem InternalSetTaitProvable.succName_intro {T Γ a x z : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x)
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hA : InternalSetTaitProvable T (insert (internalSetSyntacticSubst x a) Γ))
    (hGraph : InternalSetTaitProvable T (insert (internalSetSuccGraph z x) Γ))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst z (internalSetSuccName a)) Γ) := by
  let β : V := quoteInternalAssignment (internalSetTerms (ω : V) 0) ![x,z]
  have hEntries : ∀ i : Fin 2, (![x,z] i) ∈ internalSetTerms (ω : V) 0 := by
    simp [Fin.forall_fin_succ,mem_internalSetTerms,hx,hz]
  have hβ : β ∈ internalSetTerms (ω : V) 0 ^ (2 : V) :=
    (quoteInternalAssignment_valid _ hEntries).2
  have hA' : InternalSetTaitProvable T (insert
      (internalSetSubst (ω : V) 0 β internalSetFreeIdentityMap
        (internalSetClosedGraphCall (m := 2) ![0] a)) Γ) := by
    apply InternalSetTaitProvable.closedGraphCall_intro ![0] (b := β) _ ha hβ hRefl hSymm hRel
    change InternalSetTaitProvable T (insert (internalSetSyntacticSubst (β ‘ (0 : V)) a) Γ)
    rw [show β ‘ (0 : V) = x from quoteInternalAssignment_value_fin _ hEntries (0 : Fin 2)]
    exact hA
  have hBody : InternalSetTaitProvable T (insert
      (internalSetSubst (ω : V) 0 β internalSetFreeIdentityMap (succBody a)) Γ) := by
    simpa only [succBody,internalSetSubst,internalSetSubstAt_and zero_mem_ω] using
      hA'.and_intro_context hGraph
  have hΓ : IsInternalSetSequent Γ := hA.sequent.subset (by intro u hu; simp [hu])
  have hOut := InternalSetTaitProvable.exs_intro_subst_quote (n := 1) (b := ![z])
    ((succBody_formula ha).mono_free (empty_subset _)) (by simpa using hz) hx hΓ hBody
  rw [← internalSetSyntacticSubst_eq_quoteAssignment hz] at hOut
  exact hOut

/-- Concrete native ZF uses actual equality axiom codes for the child
graph wrapper; neither name nor native term is externally quoted. -/
theorem internalSetZFTaitProvable_succName_intro {Γ a x z : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x)
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hA : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSyntacticSubst x a) Γ))
    (hGraph : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSuccGraph z x) Γ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSyntacticSubst z (internalSetSuccName a)) Γ) :=
  .succName_intro ha hx hz hA hGraph
    (quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.refl))
    (quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.symm))
    (fun r ↦ quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ (Theory.eqAxiom.relExt (L := ℒₛₑₜ) r)))

/-- Actual native proof quotation of the one fixed successor seed. -/
theorem internalSetZFProvable_successorExistenceSentence :
    InternalSetZFProvable
      (SetSyntaxQuotation.quoteSetSentence (V := V) setSuccessorExistenceSentence) :=
  internalSetZFProvable_of_provable zf_provable_successorExistenceSentence


omit [V ⊧ₘ* 𝗭𝗙] in
private theorem fvar_term (n : ℕ) :
    IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar (n : V)) :=
  isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,ofNat_mem_ω n⟩

private theorem identity_of_neg_mem {T Γ p : V} (hΓ : IsInternalSetSequent Γ)
    (hp : IsInternalSetOpenFormula p) (hn : internalSetNeg p ∈ Γ) :
    InternalSetTaitProvable T (insert p Γ) :=
  internalSetTaitProvable_closed (p := p) (hΓ.insert hp) (by simp) (by simp [hn])

private theorem cut_two {T Γ p q : V}
    (hP : InternalSetTaitProvable T (insert p Γ))
    (hQ : InternalSetTaitProvable T (insert q Γ))
    (hCase : InternalSetTaitProvable T
      (insert (internalSetNeg p) (insert (internalSetNeg q) Γ))) :
    InternalSetTaitProvable T Γ := by
  have hΓ : IsInternalSetSequent Γ := hP.sequent.subset (by intro u hu; simp [hu])
  have hp := hP.sequent.2 p (by simp)
  have hq := hQ.sequent.2 q (by simp)
  have hP' : InternalSetTaitProvable T (insert p (insert (internalSetNeg q) Γ)) :=
    hP.weaken ((hΓ.insert hq.neg).insert hp) (by
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · simp
      · simp [hu])
  have hNegQ := hP'.cut hCase (hΓ.insert hq.neg) hp
  exact hQ.cut hNegQ hΓ hq

/-- Actual one-witness elimination. The child instance and literal graph
use the fresh variable, while every old term and side formula is shifted. -/
theorem InternalSetTaitProvable.succName_elim {T Γ a s : V}
    (h : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst s (internalSetSuccName a)) Γ))
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hCase : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (0 : V)) a))
        (insert (internalSetNeg (internalSetSuccGraph (internalSetTermFreeShift s)
          (internalSetFvar (0 : V)))) (internalSetShiftSequent Γ)))) :
    InternalSetTaitProvable T Γ := by
  let Q : V := internalSetSubstAt (ω : V) 0
    (quoteInternalAssignment (internalSetTerms (ω : V) 0) ![s])
    internalSetFreeIdentityMap (1 : V) (succBody a)
  let β : V := quoteInternalAssignment (internalSetTerms (ω : V) 0)
    ![internalSetFvar (0 : V),internalSetTermFreeShift s]
  have hC := succBody_formula ha
  have hMain : internalSetSyntacticSubst s (internalSetSuccName a) = internalSetExs Q := by
    rw [internalSetSyntacticSubst_eq_quoteAssignment hs]
    exact internalSetSubst_exs _ _ _ _ _
  have hOpen : internalSetSyntacticFree Q =
      internalSetSubst (ω : V) 0 β internalSetFreeIdentityMap (succBody a) := by
    rw [internalSetSyntacticFree_substBody_quote ![s] hC (by simpa using hs)]
    rfl
  have hΓ : IsInternalSetSequent Γ := h.sequent.subset (by intro p hp; simp [hp])
  have hSource := h.sequent.2
    (internalSetSyntacticSubst s (internalSetSuccName a)) (by simp)
  rw [hMain] at hSource
  have hQ : IsInternalSetFormula (ω : V) (1 : V) Q := by
    simpa only [num_succ_def,cast_zero_def] using (isInternalSetFormula_exs_iff.mp hSource).2
  let Δ : V := insert (internalSetNeg (internalSetSyntacticFree Q)) (internalSetShiftSequent Γ)
  have hΔ : IsInternalSetSequent Δ := hΓ.shift.insert hQ.syntacticFree.neg
  have hId := identity_of_neg_mem (T := T) hΔ hQ.syntacticFree (by simp [Δ])
  rw [hOpen] at hId
  have hId' : InternalSetTaitProvable T
      (insert (internalSetAnd
        (internalSetSubst (ω : V) 0 β internalSetFreeIdentityMap
          (internalSetClosedGraphCall (m := 2) ![0] a))
        (internalSetSuccGraph (internalSetTermFreeShift s) (internalSetFvar (0 : V)))) Δ) := by
    simpa only [succBody,internalSetSubst,internalSetSubstAt_and zero_mem_ω] using hId
  have hEntries : ∀ i : Fin 2,
      (![internalSetFvar (0 : V),internalSetTermFreeShift s] i) ∈
        internalSetTerms (ω : V) 0 := by
    simp only [Fin.forall_fin_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
      Fin.forall_fin_zero,and_true]
    exact ⟨mem_internalSetTerms.mpr (fvar_term 0),mem_internalSetTerms.mpr hs.termFreeShift⟩
  have hβ : β ∈ internalSetTerms (ω : V) 0 ^ (2 : V) :=
    (quoteInternalAssignment_valid _ hEntries).2
  have hA : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst (internalSetFvar (0 : V)) a) Δ) := by
    have hA' := hId'.and_elim_left_context.closedGraphCall_elim (m := 2) ![0] ha hβ hRefl
    change InternalSetTaitProvable T (insert (internalSetSyntacticSubst (β ‘ (0 : V)) a) Δ) at hA'
    rw [show β ‘ (0 : V) = internalSetFvar (0 : V) from
      quoteInternalAssignment_value_fin _ hEntries (0 : Fin 2)] at hA'
    exact hA'
  have hGraph := hId'.and_elim_right_context
  have hCaseΔ : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (0 : V)) a))
        (insert (internalSetNeg (internalSetSuccGraph (internalSetTermFreeShift s)
          (internalSetFvar (0 : V)))) Δ)) := by
    apply hCase.weaken
      ((hΔ.insert (internalSetSuccGraph_formula hs.termFreeShift (fvar_term 0)).neg).insert
        (((ha.mono_free (empty_subset _)).syntacticSubst (fvar_term 0)).neg))
    intro p hp
    simp only [mem_insert] at hp ⊢
    rcases hp with hp | hp | hp
    · exact .inl hp
    · exact .inr (.inl hp)
    · exact .inr (.inr (mem_insert.mpr (.inr hp)))
  have hBranch : InternalSetTaitProvable T Δ := cut_two hA hGraph hCaseΔ
  rw [hMain] at h
  exact h.exs_elim hQ hΓ hBranch

private theorem subst_closed_quote {ξ : Type*} {n : ℕ} (c : ξ → V)
    (hc : ∀ i, c i ∈ (ω : V)) (u : Fin n → Semiterm ℒₛₑₜ ξ 0)
    (φ : Semisentence ℒₛₑₜ n) :
    internalSetSubst (ω : V) 0 (quoteInternalBoundSubstitution c (ω : V) u)
      internalSetFreeIdentityMap (SetSyntaxQuotation.quoteSetSemisentence φ) =
      SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c (Rew.embSubsts u ▹ φ) := by
  have hφ := isInternalSetFormula_quoteSetSemisentence (∅ : V) φ
  have hu := quoteInternalBoundSubstitution_mem_function c hc u
  rw [internalSetSubst_eq_of_agree hφ zero_mem_ω zero_mem_ω hu hu
    internalSetFreeIdentityMap_mem_function
    (IsInternalAssignment.empty (internalSetTerms (ω : V) (0 : V))).2
    (empty_subset _) (empty_subset _) (fun _ _ ↦ rfl)
    (fun _ h ↦ (not_mem_empty h).elim)]
  simpa only [cast_zero_def] using
    internalSetSubst_quoteSetSemisentence_embSubsts c hc u φ

private def succGraphPattern : Semisentence ℒₛₑₜ 2 :=
  f“x z. !isSucc z x”

/-- Exact quotation compatibility permits arbitrary, noninjective native
free-name labels; no raw native formula is being externally decoded. -/
theorem internalSetSuccGraph_quote {ξ : Type*} (c : ξ → V)
    (hc : ∀ i, c i ∈ (ω : V)) (z x : ξ) :
    internalSetSuccGraph (internalSetFvar (c z)) (internalSetFvar (c x)) =
      SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c
        (Rew.embSubsts ![(Semiterm.fvar x : Semiterm ℒₛₑₜ ξ 0),Semiterm.fvar z] ▹
          (f“x z. !isSucc z x” : Semisentence ℒₛₑₜ 2)) := by
  unfold internalSetSuccGraph
  rw [internalSetClosedGraphCall_quote]
  exact subst_closed_quote c hc ![Semiterm.fvar x,Semiterm.fvar z] succGraphPattern

private def syntacticIsSucc : SyntacticSemiformula ℒₛₑₜ 2 := isSucc

private def successorBody : SyntacticSemiformula ℒₛₑₜ 1 :=
  ⤫formula(faf)[ z | x | !syntacticIsSucc z x ]

private theorem successor_instance {T : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setSuccessorExistenceSentence} : V)) :
    InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode (fun i : ℕ ↦ (i : V))
          (f“x | ∃ z, !syntacticIsSucc z x” : SyntacticFormula ℒₛₑₜ)} : V) := by
  let c : ℕ → V := fun i ↦ (i : V)
  let φ : SyntacticSemiformula ℒₛₑₜ 1 := f“x. ∃ z, !syntacticIsSucc z x”
  have hSeed' : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c (∀⁰* φ)} : V) := hSeed
  exact InternalSetTaitProvable.allClosure_elim_quote c ofNat_mem_ω φ ![&0] hSeed'

private theorem shift_subst_fvar {p : V}
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p) (n : ℕ) :
    internalSetSyntacticShift (internalSetSyntacticSubst (internalSetFvar (n : V)) p) =
      internalSetSyntacticSubst (internalSetFvar ((n + 1 : ℕ) : V)) p := by
  simpa only [internalSetTermFreeShift_fvar (ofNat_mem_ω n),num_succ_def,cast_zero_def] using
    internalSetSyntacticShift_subst_of_closed hp (fvar_term (V := V) n)

/-- Actual child-name existence and a fixed successor seed yield actual
successor-name existence, by two native witness eliminations. -/
theorem internalSetTaitProvable_succName_exists {T a : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hA : InternalSetTaitProvable T ({internalSetExs a} : V))
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setSuccessorExistenceSentence} : V))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T ({internalSetExs (internalSetSuccName a)} : V) := by
  let G : V := internalSetExs (internalSetSuccName a)
  let A : ℕ → V := fun n ↦ internalSetSyntacticSubst (internalSetFvar (n : V)) a
  let j : V := SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
    SetSyntaxQuotation.setRelCode (fun i : ℕ ↦ (i : V)) successorBody
  let I : V := internalSetSyntacticFree j
  have ha' := ha.mono_free (empty_subset (ω : V))
  have hAform (n : ℕ) : IsInternalSetOpenFormula (A n) := ha'.syntacticSubst (fvar_term n)
  have hG : IsInternalSetSentence G := isInternalSetFormula_exs_iff.mpr
    ⟨zero_mem_ω,by simpa only [num_succ_def,cast_zero_def] using ha.succName⟩
  have hG' := hG.mono_free (empty_subset (ω : V))
  have hj : IsInternalSetFormula (ω : V) (1 : V) j :=
    IsInternalSetFormula.quoteFormula _ ofNat_mem_ω successorBody
  have hI := hj.syntacticFree
  have hGraph : internalSetSuccGraph (internalSetFvar (0 : V)) (internalSetFvar (1 : V)) = I := by
    have hQuote := internalSetSuccGraph_quote (fun i : ℕ ↦ (i : V)) ofNat_mem_ω 0 1
    simp only [cast_zero_def,cast_one_def] at hQuote
    rw [hQuote]
    exact (internalSetSyntacticFree_quoteFormula successorBody).symm
  let ΓA : V := insert (internalSetNeg (A 0)) ({G} : V)
  let ΓZ : V := insert (internalSetNeg I) (insert (internalSetNeg (A 1)) ({G} : V))
  have hΓA : IsInternalSetSequent ΓA :=
    (isInternalSetSequent_singleton_iff.mpr hG').insert (hAform 0).neg
  have hΓZ : IsInternalSetSequent ΓZ :=
    ((isInternalSetSequent_singleton_iff.mpr hG').insert (hAform 1).neg).insert hI.neg
  have hPosA : InternalSetTaitProvable T (insert (A 1) ΓZ) :=
    identity_of_neg_mem hΓZ (hAform 1) (by simp [ΓZ])
  have hPosI : InternalSetTaitProvable T (insert I ΓZ) :=
    identity_of_neg_mem hΓZ hI (by simp [ΓZ])
  have hSucc := InternalSetTaitProvable.succName_intro ha (fvar_term 1) (fvar_term 0)
    hPosA (hGraph.symm ▸ hPosI) hRefl hSymm hRel
  have hExists := hSucc.exs_intro_context (ha.succName.mono_free (empty_subset _))
    (fvar_term 0) hΓZ
  have hCaseZ : InternalSetTaitProvable T ΓZ :=
    hExists.weaken hΓZ (by simp [G,ΓZ])
  have hCaseA : InternalSetTaitProvable T ΓA := by
    have hJ := successor_instance hSeed
    have hJ' : InternalSetTaitProvable T (insert (internalSetExs j) ΓA) :=
      hJ.weaken (hΓA.insert (isInternalSetFormula_exs_iff.mpr
        ⟨zero_mem_ω,by simpa only [num_succ_def,cast_zero_def] using hj⟩))
        (by simp [j,successorBody])
    apply hJ'.exs_elim hj hΓA
    simpa only [ΓA,ΓZ,I,internalSetShiftSequent_insert,
      internalSetSyntacticShift_neg (hAform 0),shift_subst_fvar ha 0,A,
      internalSetShiftSequent_eq_self_of_sentences (Γ := ({G} : V))
        (by intro p hp; exact (mem_singleton_iff.mp hp) ▸ hG)] using hCaseZ
  have hA' := hA.weaken ((isInternalSetSequent_singleton_iff.mpr hG').insert
    (isInternalSetSequent_singleton_iff.mp hA.sequent)) (by simp)
  apply hA'.exs_elim ha' (isInternalSetSequent_singleton_iff.mpr hG')
  rw [internalSetSyntacticFree_eq_subst_of_closed ha,
    internalSetShiftSequent_eq_self_of_sentences (Γ := ({G} : V))
      (by intro p hp; exact (mem_singleton_iff.mp hp) ▸ hG)]
  exact hCaseA

theorem internalSetZFProvable_succName_exists {a : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hA : InternalSetZFProvable (internalSetExs a)) :
    InternalSetZFProvable (internalSetExs (internalSetSuccName a)) :=
  internalSetTaitProvable_succName_exists ha hA internalSetZFProvable_successorExistenceSentence
    (quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.refl))
    (quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.symm))
    (fun r ↦ quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ (Theory.eqAxiom.relExt (L := ℒₛₑₜ) r)))

end LO.FirstOrder.SetTheory
