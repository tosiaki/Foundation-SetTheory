module

public import Foundation.FirstOrder.SetTheory.InternalSetInsertFunctionality
public import Foundation.FirstOrder.SetTheory.InternalSetExistentialTupleOpening

@[expose] public section
namespace LO.FirstOrder.SetTheory

def setSubsetAt4 (i j : Fin 4) : Semisentence ℒₛₑₜ 4 :=
  isSubsetOf ⇜ ![Semiterm.bvar i,Semiterm.bvar j]
def setEmptyAt4 : Semisentence ℒₛₑₜ 4 :=
  isEmpty ⇜ ![(Semiterm.bvar 3 : Semiterm ℒₛₑₜ Empty 4)]
def setInsertAt4 : Semisentence ℒₛₑₜ 4 :=
  f“l h t s. !isInsert s h l”

/-- One fixed six-law subset matrix. Subset and empty predicates are direct
rewritings, whereas the insertion graph retains its literal call wrapper. -/
def setSubsetProofMatrix : Semisentence ℒₛₑₜ 4 :=
  (setEmptyAt4 ➝ setSubsetAt4 3 2) ⋏
    ((setInsertAt4 ➝ (“#1 ∈ #2” : Semisentence ℒₛₑₜ 4) ➝ setSubsetAt4 0 2 ➝ setSubsetAt4 3 2) ⋏
    ((setInsertAt4 ➝ (“#1 ∉ #2” : Semisentence ℒₛₑₜ 4) ➝ ∼(setSubsetAt4 3 2)) ⋏
    ((setInsertAt4 ➝ ∼(setSubsetAt4 0 2) ➝ ∼(setSubsetAt4 3 2)) ⋏
    ((setSubsetAt4 3 2 ➝ setSubsetAt4 2 3 ➝ (“#3 = #2” : Semisentence ℒₛₑₜ 4)) ⋏
    (∼(setSubsetAt4 3 2) ➝ (“#3 ≠ #2” : Semisentence ℒₛₑₜ 4))))))

def setSubsetProofSentence : Sentence ℒₛₑₜ := ∀⁰* setSubsetProofMatrix

/-- Completeness supplies only this fixed external theorem, not a
truth-to-proof principle for native formulas or native HF parameters. -/
theorem zf_provable_subsetProofSentence : 𝗭𝗙 ⊢ setSubsetProofSentence := by
  apply provable_of_models.{0} 𝗭𝗙 setSubsetProofSentence
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  simp [setSubsetProofSentence,setSubsetProofMatrix,setSubsetAt4,setEmptyAt4,setInsertAt4,models_iff]
  intro e
  constructor
  · intro hs w hw
    rw [hs] at hw
    exact (not_mem_empty hw).elim
  constructor
  · intro hs hh hl w hw
    rw [hs] at hw
    rcases mem_insert.mp hw with rfl | hw
    · exact hh
    · exact hl w hw
  constructor
  · intro hs hh hSub
    exact hh (hSub _ (by rw [hs]; simp))
  constructor
  · intro hs hl hSub
    apply hl
    intro w hw
    exact hSub w (by rw [hs]; exact mem_insert.mpr (.inr hw))
  constructor
  · intro hst hts
    exact subset_antisymm hst hts
  · intro hst he
    apply hst
    rw [he]

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Direct native universal subset formula, not a formula-call wrapper. -/
noncomputable def internalSetSubsetInstance (s t : V) : V :=
  internalSetSubst (ω : V) 0
    (quoteInternalAssignment (internalSetTerms (ω : V) 0) ![s,t])
    internalSetFreeIdentityMap (SetSyntaxQuotation.quoteSetSemisentence isSubsetOf)

instance internalSetSubsetInstance.definable :
    ℒₛₑₜ-function₂[V] internalSetSubsetInstance := by
  have hTail : ℒₛₑₜ-function₂[V] (fun (_s : V) t ↦
      assignmentPrepend (internalSetTerms (ω : V) (0 : V)) 0 t ∅) :=
    Language.DefinableFunction₄.comp (F := assignmentPrepend)
      (Language.DefinableFunction.const _) (Language.DefinableFunction.const _)
      (Language.DefinableFunction.projection 1) (Language.DefinableFunction.const _)
  have hTuple : ℒₛₑₜ-function₂[V] (fun s t ↦
      assignmentPrepend (internalSetTerms (ω : V) (0 : V)) 1 s
        (assignmentPrepend (internalSetTerms (ω : V) (0 : V)) 0 t ∅)) :=
    Language.DefinableFunction₄.comp (F := assignmentPrepend)
      (Language.DefinableFunction.const _) (Language.DefinableFunction.const _)
      (Language.DefinableFunction.projection 0) hTail
  exact Language.DefinableFunction₅.comp (F := internalSetSubst)
    (Language.DefinableFunction.const _) (Language.DefinableFunction.const _)
    hTuple (Language.DefinableFunction.const _) (Language.DefinableFunction.const _)

theorem internalSetSubsetInstance_formula {s t : V}
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    IsInternalSetOpenFormula (internalSetSubsetInstance s t) := by
  apply ((isInternalSetFormula_quoteSetSemisentence (∅ : V) isSubsetOf).mono_free
    (empty_subset (ω : V))).subst zero_mem_ω _
      internalSetFreeIdentityMap_mem_function
  exact (quoteInternalAssignment_valid ![s,t]
    (by simp [Fin.forall_fin_succ,mem_internalSetTerms,hs,ht])).2

/-- Native eigenvariable shifting acts on both subset terms. -/
theorem internalSetSyntacticShift_subsetInstance {s t : V}
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    internalSetSyntacticShift (internalSetSubsetInstance s t) =
      internalSetSubsetInstance (internalSetTermFreeShift s) (internalSetTermFreeShift t) := by
  have hTerms : ∀ i : Fin 2, IsInternalSetTerm (ω : V) (0 : V) (![s,t] i) := by
    simp [Fin.forall_fin_succ,hs,ht]
  have hTuple : (fun i : Fin 2 ↦ internalSetTermFreeShift (![s,t] i)) =
      ![internalSetTermFreeShift s,internalSetTermFreeShift t] := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ Fin.elim0 k) j) i
  unfold internalSetSubsetInstance
  rw [internalSetSyntacticShift_subst_quote ![s,t]
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) isSubsetOf) hTerms,hTuple]

theorem internalSetZFProvable_subsetProofSentence :
    InternalSetZFProvable (SetSyntaxQuotation.quoteSetSentence (V := V) setSubsetProofSentence) :=
  internalSetZFProvable_of_provable zf_provable_subsetProofSentence

private theorem direct_quote {ξ : Type*} (c : ξ → V) (hc : ∀ i, c i ∈ (ω : V))
    {n : ℕ} (φ : Semisentence ℒₛₑₜ n) (u : Fin n → Semiterm ℒₛₑₜ ξ 0) :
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

private theorem subset_quote {ξ : Type*} (c : ξ → V)
    (hc : ∀ i, c i ∈ (ω : V)) (s t : ξ) :
    internalSetSubsetInstance (internalSetFvar (c s)) (internalSetFvar (c t)) =
      SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c
        (Rew.embSubsts ![(Semiterm.fvar s : Semiterm ℒₛₑₜ ξ 0),Semiterm.fvar t] ▹ isSubsetOf) :=
  direct_quote c hc isSubsetOf ![Semiterm.fvar s,Semiterm.fvar t]

private theorem empty_quote {ξ : Type*} (c : ξ → V)
    (hc : ∀ i, c i ∈ (ω : V)) (s : ξ) :
    internalSetSyntacticSubst (internalSetFvar (c s)) (internalSetEmptyName : V) =
      SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c
        (Rew.embSubsts ![(Semiterm.fvar s : Semiterm ℒₛₑₜ ξ 0)] ▹ isEmpty) := by
  rw [internalSetSyntacticSubst_eq_quoteAssignment
    (isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,hc s⟩)]
  exact direct_quote c hc isEmpty ![Semiterm.fvar s]

private def insertPattern : Semisentence ℒₛₑₜ 3 := f“l h s. !isInsert s h l”
private theorem insert_quote {ξ : Type*} (c : ξ → V)
    (hc : ∀ i, c i ∈ (ω : V)) (s h l : ξ) :
    internalSetInsertGraph (internalSetFvar (c s)) (internalSetFvar (c h)) (internalSetFvar (c l)) =
      SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c
        (Rew.embSubsts ![(Semiterm.fvar l : Semiterm ℒₛₑₜ ξ 0),Semiterm.fvar h,Semiterm.fvar s] ▹ insertPattern) := by
  unfold internalSetInsertGraph
  rw [internalSetClosedGraphCall_quote]
  exact direct_quote c hc insertPattern ![Semiterm.fvar l,Semiterm.fvar h,Semiterm.fvar s]


/-- The six fixed laws after instantiation at native terms. -/
noncomputable def internalSetSubsetProofBundle (s t h l : V) : V :=
  internalSetAnd
    (internalSetImp (internalSetSyntacticSubst s internalSetEmptyName) (internalSetSubsetInstance s t))
    (internalSetAnd
      (internalSetImp (internalSetInsertGraph s h l) (internalSetImp (internalSetRel 1 h t)
        (internalSetImp (internalSetSubsetInstance l t) (internalSetSubsetInstance s t))))
      (internalSetAnd
        (internalSetImp (internalSetInsertGraph s h l) (internalSetImp (internalSetNRel 1 h t)
          (internalSetNeg (internalSetSubsetInstance s t))))
        (internalSetAnd
          (internalSetImp (internalSetInsertGraph s h l)
            (internalSetImp (internalSetNeg (internalSetSubsetInstance l t))
              (internalSetNeg (internalSetSubsetInstance s t))))
          (internalSetAnd
            (internalSetImp (internalSetSubsetInstance s t)
              (internalSetImp (internalSetSubsetInstance t s) (internalSetRel 0 s t)))
            (internalSetImp (internalSetNeg (internalSetSubsetInstance s t)) (internalSetNRel 0 s t))))))

/-- One native fixed-pattern instantiation supplies all six laws. The
four native free indices may be nonstandard or coincide. -/
theorem internalSetTaitProvable_subset_instance {T s t h l : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setSubsetProofSentence} : V))
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hh : IsInternalSetTerm (ω : V) (0 : V) h)
    (hl : IsInternalSetTerm (ω : V) (0 : V) l) :
    InternalSetTaitProvable T ({internalSetSubsetProofBundle s t h l} : V) := by
  obtain ⟨si,hsi,rfl⟩ := hs.exists_fvar_of_zero
  obtain ⟨ti,hti,rfl⟩ := ht.exists_fvar_of_zero
  obtain ⟨hi,hhi,rfl⟩ := hh.exists_fvar_of_zero
  obtain ⟨li,hli,rfl⟩ := hl.exists_fvar_of_zero
  let c : Fin 4 → V := ![si,ti,hi,li]
  have hc : ∀ i, c i ∈ (ω : V) := by simp [c,Fin.forall_fin_succ,hsi,hti,hhi,hli]
  let φ : Semiformula ℒₛₑₜ (Fin 4) 4 := Rewriting.emb setSubsetProofMatrix
  have hSeed' : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c (∀⁰* φ)} : V) := hSeed
  have hInst := InternalSetTaitProvable.allClosure_elim_quote c hc φ
    (![(&3 : Semiterm ℒₛₑₜ (Fin 4) 0),&2,&1,&0]) hSeed'
  have hCode : SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode c
      (φ ⇜ ![(&3 : Semiterm ℒₛₑₜ (Fin 4) 0),&2,&1,&0]) =
      internalSetSubsetProofBundle (internalSetFvar si) (internalSetFvar ti)
        (internalSetFvar hi) (internalSetFvar li) := by
    let E : Semiformula ℒₛₑₜ (Fin 4) 0 :=
      Rew.embSubsts ![(&0 : Semiterm ℒₛₑₜ (Fin 4) 0)] ▹ isEmpty
    let S : Semiformula ℒₛₑₜ (Fin 4) 0 :=
      Rew.embSubsts ![(&0 : Semiterm ℒₛₑₜ (Fin 4) 0),&1] ▹ isSubsetOf
    let L : Semiformula ℒₛₑₜ (Fin 4) 0 :=
      Rew.embSubsts ![(&3 : Semiterm ℒₛₑₜ (Fin 4) 0),&1] ▹ isSubsetOf
    let R : Semiformula ℒₛₑₜ (Fin 4) 0 :=
      Rew.embSubsts ![(&1 : Semiterm ℒₛₑₜ (Fin 4) 0),&0] ▹ isSubsetOf
    let I : Semiformula ℒₛₑₜ (Fin 4) 0 :=
      Rew.embSubsts ![(&3 : Semiterm ℒₛₑₜ (Fin 4) 0),&2,&0] ▹ insertPattern
    change SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode c
      ((E ➝ S) ⋏
        ((I ➝ (“&2 ∈ &1” : Semiformula ℒₛₑₜ (Fin 4) 0) ➝ L ➝ S) ⋏
        ((I ➝ (“&2 ∉ &1” : Semiformula ℒₛₑₜ (Fin 4) 0) ➝ ∼S) ⋏
        ((I ➝ ∼L ➝ ∼S) ⋏
        ((S ➝ R ➝ (“&0 = &1” : Semiformula ℒₛₑₜ (Fin 4) 0)) ⋏
        (∼S ➝ (“&0 ≠ &1” : Semiformula ℒₛₑₜ (Fin 4) 0))))))) = _
    change internalSetAnd _ (internalSetAnd _ (internalSetAnd _
      (internalSetAnd _ (internalSetAnd _ _)))) = _
    simp only [← internalSetImp_quoteFormula,← internalSetNeg_quoteFormula]
    rw [← empty_quote c hc (0 : Fin 4),
      ← subset_quote c hc (0 : Fin 4) 1,
      ← subset_quote c hc (3 : Fin 4) 1,
      ← subset_quote c hc (1 : Fin 4) 0,
      ← insert_quote c hc (0 : Fin 4) 2 3]
    unfold internalSetSubsetProofBundle
    apply congrArg₂ internalSetAnd
    · rfl
    · apply congrArg₂ internalSetAnd
      · rfl
      · apply congrArg₂ internalSetAnd
        · apply congrArg₂ internalSetImp
          · rfl
          · apply congrArg₂ internalSetImp
            · exact internalSetNeg_rel 1 (internalSetFvar hi) (internalSetFvar ti)
            · rfl
        · apply congrArg₂ internalSetAnd
          · rfl
          · apply congrArg₂ internalSetAnd
            · rfl
            · apply congrArg₂ internalSetImp
              · rfl
              · exact internalSetNeg_rel 0 (internalSetFvar si) (internalSetFvar ti)
  exact hCode ▸ hInst

private theorem subset_bundle_context {T Γ s t h l : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setSubsetProofSentence} : V))
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hh : IsInternalSetTerm (ω : V) (0 : V) h)
    (hl : IsInternalSetTerm (ω : V) (0 : V) l)
    (hΓ : IsInternalSetSequent Γ) :
    InternalSetTaitProvable T (insert (internalSetSubsetProofBundle s t h l) Γ) := by
  have hInst := internalSetTaitProvable_subset_instance hSeed hs ht hh hl
  exact hInst.weaken
    (hΓ.insert (isInternalSetSequent_singleton_iff.mp hInst.sequent)) (by simp)

/-- The empty set is a subset of every native term. All premises use
the same arbitrary native side context. -/
theorem InternalSetTaitProvable.subset_empty_context {T Γ s t : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setSubsetProofSentence} : V))
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hEmpty : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst s internalSetEmptyName) Γ)) :
    InternalSetTaitProvable T (insert (internalSetSubsetInstance s t) Γ) := by
  have hΓ := hEmpty.sequent.subset (show Γ ⊆ insert
    (internalSetSyntacticSubst s internalSetEmptyName) Γ by intro p hp; simp [hp])
  have h := (subset_bundle_context hSeed hs ht hs hs hΓ).and_elim_left_context
  exact h.modusPonens_context hEmpty

/-- Inserting a member of the upper set preserves a subset proof. -/
theorem InternalSetTaitProvable.subset_insert_context {T Γ s t h l : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setSubsetProofSentence} : V))
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hh : IsInternalSetTerm (ω : V) (0 : V) h)
    (hl : IsInternalSetTerm (ω : V) (0 : V) l)
    (hI : InternalSetTaitProvable T (insert (internalSetInsertGraph s h l) Γ))
    (hMem : InternalSetTaitProvable T (insert (internalSetRel 1 h t) Γ))
    (hSub : InternalSetTaitProvable T (insert (internalSetSubsetInstance l t) Γ)) :
    InternalSetTaitProvable T (insert (internalSetSubsetInstance s t) Γ) := by
  have hΓ := hI.sequent.subset (show Γ ⊆ insert (internalSetInsertGraph s h l) Γ by
    intro p hp; simp [hp])
  have h := (subset_bundle_context hSeed hs ht hh hl hΓ).and_elim_right_context.and_elim_left_context
  exact ((h.modusPonens_context hI).modusPonens_context hMem).modusPonens_context hSub

/-- An inserted point outside the upper set refutes inclusion. -/
theorem InternalSetTaitProvable.not_subset_insert_head_context {T Γ s t h l : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setSubsetProofSentence} : V))
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hh : IsInternalSetTerm (ω : V) (0 : V) h)
    (hl : IsInternalSetTerm (ω : V) (0 : V) l)
    (hI : InternalSetTaitProvable T (insert (internalSetInsertGraph s h l) Γ))
    (hNMem : InternalSetTaitProvable T (insert (internalSetNRel 1 h t) Γ)) :
    InternalSetTaitProvable T (insert (internalSetNeg (internalSetSubsetInstance s t)) Γ) := by
  have hΓ := hI.sequent.subset (show Γ ⊆ insert (internalSetInsertGraph s h l) Γ by
    intro p hp; simp [hp])
  have h := (subset_bundle_context hSeed hs ht hh hl hΓ).and_elim_right_context.and_elim_right_context.and_elim_left_context
  exact (h.modusPonens_context hI).modusPonens_context hNMem

/-- A failed inclusion for the old set also refutes inclusion after insertion. -/
theorem InternalSetTaitProvable.not_subset_insert_tail_context {T Γ s t h l : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setSubsetProofSentence} : V))
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hh : IsInternalSetTerm (ω : V) (0 : V) h)
    (hl : IsInternalSetTerm (ω : V) (0 : V) l)
    (hI : InternalSetTaitProvable T (insert (internalSetInsertGraph s h l) Γ))
    (hNSub : InternalSetTaitProvable T (insert (internalSetNeg (internalSetSubsetInstance l t)) Γ)) :
    InternalSetTaitProvable T (insert (internalSetNeg (internalSetSubsetInstance s t)) Γ) := by
  have hΓ := hI.sequent.subset (show Γ ⊆ insert (internalSetInsertGraph s h l) Γ by
    intro p hp; simp [hp])
  have h := (subset_bundle_context hSeed hs ht hh hl hΓ).and_elim_right_context.and_elim_right_context.and_elim_right_context.and_elim_left_context
  exact (h.modusPonens_context hI).modusPonens_context hNSub

/-- Extensional equality follows from the two direct subset proofs. -/
theorem InternalSetTaitProvable.eq_of_subsets_context {T Γ s t : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setSubsetProofSentence} : V))
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hST : InternalSetTaitProvable T (insert (internalSetSubsetInstance s t) Γ))
    (hTS : InternalSetTaitProvable T (insert (internalSetSubsetInstance t s) Γ)) :
    InternalSetTaitProvable T (insert (internalSetRel 0 s t) Γ) := by
  have hΓ := hST.sequent.subset (show Γ ⊆ insert (internalSetSubsetInstance s t) Γ by
    intro p hp; simp [hp])
  have h := (subset_bundle_context hSeed hs ht hs hs hΓ).and_elim_right_context.and_elim_right_context.and_elim_right_context.and_elim_right_context.and_elim_left_context
  exact (h.modusPonens_context hST).modusPonens_context hTS

/-- Failure of inclusion gives a signed native disequality proof. -/
theorem InternalSetTaitProvable.neq_of_not_subset_context {T Γ s t : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setSubsetProofSentence} : V))
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hNST : InternalSetTaitProvable T (insert (internalSetNeg (internalSetSubsetInstance s t)) Γ)) :
    InternalSetTaitProvable T (insert (internalSetNRel 0 s t) Γ) := by
  have hΓ := hNST.sequent.subset (show Γ ⊆ insert (internalSetNeg (internalSetSubsetInstance s t)) Γ by
    intro p hp; simp [hp])
  have h := (subset_bundle_context hSeed hs ht hs hs hΓ).and_elim_right_context.and_elim_right_context.and_elim_right_context.and_elim_right_context.and_elim_right_context
  exact h.modusPonens_context hNST

end LO.FirstOrder.SetTheory
