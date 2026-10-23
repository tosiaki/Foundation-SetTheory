module

public import Foundation.FirstOrder.SetTheory.InternalSetPairNameIntroduction
public import Foundation.FirstOrder.SetTheory.InternalSetQuantifierTupleRules

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Closed renaming followed by a valid native tuple is substitution
by the selected tuple. The native body itself need not be a quotation. -/
theorem internalSetSubst_closedBoundRename_tuple {n m : ℕ} (σ : Fin n → Fin m)
    {p b : V} (hp : IsInternalSetFormula (∅ : V) (n : V) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (m : V)) :
    internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap
      (internalSetClosedBoundRename σ p) =
    internalSetSubst (ω : V) 0
      (quoteInternalAssignment (internalSetTerms (ω : V) 0)
        (fun i ↦ b ‘ ((σ i).val : V))) internalSetFreeIdentityMap p := by
  have hEntries : ∀ i : Fin n, b ‘ ((σ i).val : V) ∈ internalSetTerms (ω : V) 0 := by
    intro i
    exact range_subset_of_mem_function hb _
      (value_mem_range hb ((mem_natCast_iff_exists_fin m _).mpr ⟨σ i,rfl⟩))
  have hCompose : InternalSetSubstMapsComposeOn
      (∅ : V) (n : V) ∅ (m : V) (internalSetClosedBoundRenamingMap σ) ∅ ∅
      (ω : V) 0 b internalSetFreeIdentityMap ω
      0 (quoteInternalAssignment (internalSetTerms (ω : V) 0)
        (fun i ↦ b ‘ ((σ i).val : V))) internalSetFreeIdentityMap ω := by
    refine ⟨ofNat_mem_ω m,zero_mem_ω,zero_mem_ω,
      internalSetClosedBoundRenamingMap_mem_function σ,
      (IsInternalAssignment.empty (internalSetTerms (∅ : V) (m : V))).2,
      hb,internalSetFreeIdentityMap_mem_function,
      (quoteInternalAssignment_valid _ hEntries).2,
      internalSetFreeIdentityMap_mem_function,empty_subset _,empty_subset _,empty_subset _,?_,?_⟩
    · intro i hi
      obtain ⟨j,rfl⟩ := (mem_natCast_iff_exists_fin n i).mp hi
      rw [internalSetClosedBoundRenamingMap_value σ j,internalSetTermSubst_bvar]
      exact (quoteInternalAssignment_value _ hEntries j).symm
    · intro i hi
      exact (not_mem_empty hi).elim
  exact internalSetSubst_comp hp hCompose

private theorem subst_empty_sentence {p : V} (hp : IsInternalSetSentence p) :
    internalSetSubst (ω : V) 0
      (quoteInternalAssignment (internalSetTerms (ω : V) 0) (![] : Fin 0 → V))
      internalSetFreeIdentityMap p = p := by
  apply internalSetSubst_eq_self hp
  refine ⟨zero_mem_ω,?_,internalSetFreeIdentityMap_mem_function,empty_subset _,?_,?_⟩
  · exact (quoteInternalAssignment_valid ![] (fun i ↦ Fin.elim0 i)).2
  · intro i hi
    exact (not_mem_empty hi).elim
  · intro i hi
    exact (not_mem_empty hi).elim

/-- The fixed compatibility theorem is instantiated by native tuple
universal elimination. No externally enumerated native terms, large
free-variable embedding, or semantic proof reflection is used. -/
theorem internalSetTaitProvable_pairGraph_compatibility_instance {T z x y : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setBoundedPairCompatibilitySentence} : V))
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x)
    (hy : IsInternalSetTerm (ω : V) (0 : V) y) :
    InternalSetTaitProvable T ({internalSetImp
      (internalSetSubst (ω : V) 0
        (quoteInternalAssignment (internalSetTerms (ω : V) 0) ![z,x,y])
        internalSetFreeIdentityMap (SetSyntaxQuotation.quoteSetSemisentence boundedKPair))
      (internalSetPairGraph z x y)} : V) := by
  let P : V := SetSyntaxQuotation.quoteSetSemisentence boundedKPair
  let Q : V := internalSetClosedGraphCall (n := 3) (m := 3) ![2,1,0]
    (SetSyntaxQuotation.quoteSetSemisentence (V := V) kpair.dfn)
  let M : V := SetSyntaxQuotation.quoteSetSemisentence setBoundedPairCompatibilityMatrix
  let σ : Fin 3 → Fin 3 := ![2,1,0]
  have hP : IsInternalSetFormula (∅ : V) (3 : V) P :=
    isInternalSetFormula_quoteSetSemisentence _ _
  have hQ : IsInternalSetFormula (∅ : V) (3 : V) Q :=
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) kpair.dfn).closedGraphCall ![2,1,0]
  have hM : IsInternalSetFormula (ω : V) (3 : V) M :=
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) setBoundedPairCompatibilityMatrix).mono_free
      (empty_subset _)
  have hMcode : M = internalSetImp P (internalSetClosedBoundRename σ Q) := by
    have hCall : Q = SetSyntaxQuotation.quoteSetSemisentence (V := V) setPairGraphPattern :=
      internalSetClosedGraphCall_quote (V := V) (![(2 : Fin 3),1,0]) kpair.dfn
    have hRename := internalSetClosedBoundRename_quote (V := V) σ setPairGraphPattern
    have hσ : (fun i : Fin 3 ↦ (Semiterm.bvar (σ i) : Semiterm ℒₛₑₜ Empty 3)) =
        ![#2,#1,#0] := by
      funext i
      exact Fin.cases rfl (fun j ↦ Fin.cases rfl
        (fun k ↦ Fin.cases rfl (fun l ↦ Fin.elim0 l) k) j) i
    rw [hσ] at hRename
    change SetSyntaxQuotation.quoteSetSemisentence setBoundedPairCompatibilityMatrix = _
    unfold setBoundedPairCompatibilityMatrix
    rw [show SetSyntaxQuotation.quoteSetSemisentence (V := V)
        (boundedKPair ➝ Rew.subst ![(#2 : Semiterm ℒₛₑₜ Empty 3),#1,#0] ▹ setPairGraphPattern) =
        internalSetImp P
          (SetSyntaxQuotation.quoteSetSemisentence
            (Rew.subst ![(#2 : Semiterm ℒₛₑₜ Empty 3),#1,#0] ▹ setPairGraphPattern)) from
      (internalSetImp_quoteFormula Empty.elim boundedKPair _).symm]
    rw [← hRename,← hCall]
  have hAll1 : IsInternalSetFormula (ω : V) (2 : V) (internalSetAll M) :=
    isInternalSetFormula_all_iff.mpr ⟨ofNat_mem_ω 2,hM⟩
  have hAll2 : IsInternalSetFormula (ω : V) (1 : V) (internalSetAll (internalSetAll M)) :=
    isInternalSetFormula_all_iff.mpr ⟨ofNat_mem_ω 1,hAll1⟩
  have hSentence : IsInternalSetSentence (internalSetAll (internalSetAll (internalSetAll M))) := by
    exact isInternalSetFormula_quoteSetSemisentence (∅ : V) setBoundedPairCompatibilitySentence
  have hSeed0 : InternalSetTaitProvable T (insert
      (internalSetSubst (ω : V) 0
        (quoteInternalAssignment (internalSetTerms (ω : V) 0) (![] : Fin 0 → V))
        internalSetFreeIdentityMap (internalSetAll (internalSetAll (internalSetAll M)))) ∅) := by
    rw [subst_empty_sentence hSentence,insert_empty_eq]
    exact hSeed
  have hY := hSeed0.all_elim_subst_quote hAll2 (fun i ↦ Fin.elim0 i) hy
  have hX := hY.all_elim_subst_quote hAll1 (by simpa using hy) hx
  have hZ := hX.all_elim_subst_quote hM
    (by simp [Fin.forall_fin_succ,hx,hy]) hz
  have hTuple : (quoteInternalAssignment (internalSetTerms (ω : V) 0) ![z,x,y]) ∈
      internalSetTerms (ω : V) 0 ^ (3 : V) :=
    (quoteInternalAssignment_valid ![z,x,y]
      (by simp [Fin.forall_fin_succ,mem_internalSetTerms,hz,hx,hy])).2
  have hRename := internalSetSubst_closedBoundRename_tuple σ hQ hTuple
  have hSelected : (fun i : Fin 3 ↦
      (quoteInternalAssignment (internalSetTerms (ω : V) 0) ![z,x,y]) ‘ ((σ i).val : V)) =
      ![y,x,z] := by
    funext i
    exact Fin.cases (quoteInternalAssignment_value _ (by
      simp [Fin.forall_fin_succ,mem_internalSetTerms,hz,hx,hy]) (2 : Fin 3))
      (fun j ↦ Fin.cases
        (quoteInternalAssignment_value _ (by
          simp [Fin.forall_fin_succ,mem_internalSetTerms,hz,hx,hy]) (1 : Fin 3))
        (fun k ↦ Fin.cases
          (quoteInternalAssignment_value _ (by
            simp [Fin.forall_fin_succ,mem_internalSetTerms,hz,hx,hy]) (0 : Fin 3))
          (fun l ↦ Fin.elim0 l) k) j) i
  rw [hSelected] at hRename
  rw [hMcode] at hZ
  unfold internalSetImp at hZ ⊢
  simp only [internalSetSubst,internalSetSubstAt_or zero_mem_ω,
    internalSetSubstAt_neg hP zero_mem_ω] at hZ
  change InternalSetTaitProvable T (insert
    (internalSetOr
      (internalSetNeg (internalSetSubst (ω : V) 0
        (quoteInternalAssignment (internalSetTerms (ω : V) 0) ![z,x,y])
        internalSetFreeIdentityMap P))
      (internalSetSubst (ω : V) 0
        (quoteInternalAssignment (internalSetTerms (ω : V) 0) ![z,x,y])
        internalSetFreeIdentityMap (internalSetClosedBoundRename σ Q))) ∅) at hZ
  rw [hRename] at hZ
  simpa only [insert_empty_eq] using hZ

/-- Convert a direct bounded ordered-pair proof into the literal graph
conjunct needed by PairName, without changing its native context. -/
theorem InternalSetTaitProvable.pairGraph_of_bounded {T Γ z x y : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setBoundedPairCompatibilitySentence} : V))
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x)
    (hy : IsInternalSetTerm (ω : V) (0 : V) y)
    (h : InternalSetTaitProvable T (insert
      (internalSetSubst (ω : V) 0
        (quoteInternalAssignment (internalSetTerms (ω : V) 0) ![z,x,y])
        internalSetFreeIdentityMap (SetSyntaxQuotation.quoteSetSemisentence boundedKPair)) Γ)) :
    InternalSetTaitProvable T (insert (internalSetPairGraph z x y) Γ) := by
  have hΓ : IsInternalSetSequent Γ := h.sequent.subset (by intro p hp; simp [hp])
  have hInst := internalSetTaitProvable_pairGraph_compatibility_instance hSeed hz hx hy
  have hInstΓ := hInst.weaken
    (hΓ.insert (isInternalSetSequent_singleton_iff.mp hInst.sequent)) (by simp)
  exact hInstΓ.modusPonens_context h

end LO.FirstOrder.SetTheory
