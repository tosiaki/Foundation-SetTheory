module

public import Foundation.FirstOrder.SetTheory.InternalSetInsertFunctionality
public import Foundation.FirstOrder.SetTheory.InternalSetExistentialTupleOpening
public import Foundation.FirstOrder.SetTheory.InternalSetTaitClosedGraphCall
public import Foundation.FirstOrder.SetTheory.InternalSetInsertGraphOpening

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem fvar_term (n : ℕ) :
    IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar (n : V)) :=
  isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,ofNat_mem_ω n⟩

private noncomputable def insertBody (a b : V) : V :=
  internalSetAnd (internalSetClosedGraphCall (m := 3) ![1] a)
    (internalSetAnd (internalSetClosedGraphCall (m := 3) ![0] b)
      (internalSetClosedGraphCall (n := 3) (m := 3) ![2,1,0]
        (SetSyntaxQuotation.quoteSetSemisentence (V := V) isInsert)))

private theorem insertBody_formula {a b : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b) :
    IsInternalSetFormula (∅ : V) (3 : V) (insertBody a b) :=
  isInternalSetFormula_and_iff.mpr ⟨ha.closedGraphCall ![1],
    isInternalSetFormula_and_iff.mpr ⟨hb.closedGraphCall ![0],
      (isInternalSetFormula_quoteSetSemisentence (∅ : V) isInsert).closedGraphCall ![2,1,0]⟩⟩

private theorem identity_of_neg_mem {T Γ p : V} (hΓ : IsInternalSetSequent Γ)
    (hp : IsInternalSetOpenFormula p) (hn : internalSetNeg p ∈ Γ) :
    InternalSetTaitProvable T (insert p Γ) :=
  internalSetTaitProvable_closed (p := p) (hΓ.insert hp) (by simp) (by simp [hn])

private theorem cut_three {T Γ p q r : V}
    (hP : InternalSetTaitProvable T (insert p Γ))
    (hQ : InternalSetTaitProvable T (insert q Γ))
    (hR : InternalSetTaitProvable T (insert r Γ))
    (hCase : InternalSetTaitProvable T
      (insert (internalSetNeg p) (insert (internalSetNeg q) (insert (internalSetNeg r) Γ)))) :
    InternalSetTaitProvable T Γ := by
  have hΓ : IsInternalSetSequent Γ := hP.sequent.subset (by intro u hu; simp [hu])
  have hp := hP.sequent.2 p (by simp)
  have hq := hQ.sequent.2 q (by simp)
  have hr := hR.sequent.2 r (by simp)
  let Δ : V := insert (internalSetNeg q) (insert (internalSetNeg r) Γ)
  have hΔ : IsInternalSetSequent Δ := (hΓ.insert hr.neg).insert hq.neg
  have hP' : InternalSetTaitProvable T (insert p Δ) :=
    hP.weaken (hΔ.insert hp) (by
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · simp
      · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_insert.mpr (.inr hu))))))
  have hQR : InternalSetTaitProvable T Δ := hP'.cut hCase hΔ hp
  have hQ' : InternalSetTaitProvable T (insert q (insert (internalSetNeg r) Γ)) :=
    hQ.weaken ((hΓ.insert hr.neg).insert hq) (by
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · simp
      · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr hu))))
  have hR' : InternalSetTaitProvable T (insert (internalSetNeg r) Γ) :=
    hQ'.cut hQR (hΓ.insert hr.neg) hq
  exact hR.cut hR' hΓ hr

/-- Genuine two-witness elimination for an insertion name instance. Its
case sees both direct native child bodies and the exact wrapped insertion
graph, after shifting every original free term and side formula twice. -/
theorem InternalSetTaitProvable.insertName_elim {T Γ a b s : V}
    (h : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst s (internalSetInsertName a b)) Γ))
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hCase : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (1 : V)) a))
        (insert (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (0 : V)) b))
          (insert (internalSetNeg (internalSetInsertGraph
            (internalSetTermFreeShift (internalSetTermFreeShift s))
            (internalSetFvar (1 : V)) (internalSetFvar (0 : V))))
            (internalSetShiftSequent (internalSetShiftSequent Γ)))))) :
    InternalSetTaitProvable T Γ := by
  let C : V := insertBody a b
  let Q : V := internalSetSubstAt (ω : V) 0
    (quoteInternalAssignment (internalSetTerms (ω : V) 0) ![s])
    internalSetFreeIdentityMap (1 : V) (internalSetExs C)
  let R : V := internalSetSubstAt (ω : V) 0
    (quoteInternalAssignment (internalSetTerms (ω : V) 0)
      ![internalSetFvar (0 : V),internalSetTermFreeShift s])
    internalSetFreeIdentityMap (1 : V) C
  let β : V := quoteInternalAssignment (internalSetTerms (ω : V) 0)
    ![internalSetFvar (0 : V),internalSetFvar (1 : V),
      internalSetTermFreeShift (internalSetTermFreeShift s)]
  have hC : IsInternalSetFormula (∅ : V) (3 : V) C := insertBody_formula ha hb
  have hExC : IsInternalSetFormula (∅ : V) (2 : V) (internalSetExs C) :=
    isInternalSetFormula_exs_iff.mpr ⟨ofNat_mem_ω 2,
      by simpa only [num_succ_def] using hC⟩
  have hMain : internalSetSyntacticSubst s (internalSetInsertName a b) =
      internalSetExs Q := by
    rw [internalSetSyntacticSubst_eq_quoteAssignment hs]
    exact internalSetSubst_exs _ _ _ _ _
  have hOpenQ : internalSetSyntacticFree Q = internalSetExs R := by
    rw [internalSetSyntacticFree_substBody_quote ![s] hExC (by simpa using hs),
      internalSetSubst_exs]
    rfl
  have hOpenR : internalSetSyntacticFree R =
      internalSetSubst (ω : V) 0 β internalSetFreeIdentityMap C := by
    rw [internalSetSyntacticFree_substBody_quote
      ![internalSetFvar (0 : V),internalSetTermFreeShift s] hC
      (by simp only [Fin.forall_fin_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
        Fin.forall_fin_zero,and_true]; exact ⟨fvar_term 0,hs.termFreeShift⟩)]
    congr 2
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rfl
    · refine Fin.cases ?_ (fun k ↦ ?_) j
      · change internalSetTermFreeShift (internalSetFvar (0 : V)) = internalSetFvar (1 : V)
        rw [internalSetTermFreeShift_fvar zero_mem_ω]
        exact congrArg internalSetFvar (num_succ_def (V := V) 0).symm
      · exact Fin.cases rfl (fun z ↦ Fin.elim0 z) k
  have hΓ : IsInternalSetSequent Γ := h.sequent.subset (by intro p hp; simp [hp])
  have hSource := h.sequent.2
    (internalSetSyntacticSubst s (internalSetInsertName a b)) (by simp)
  rw [hMain] at hSource
  have hQ : IsInternalSetFormula (ω : V) (1 : V) Q := by
    simpa only [num_succ_def,cast_zero_def] using (isInternalSetFormula_exs_iff.mp hSource).2
  have hR : IsInternalSetFormula (ω : V) (1 : V) R := by
    have hQR := hQ.syntacticFree
    rw [hOpenQ] at hQR
    simpa only [num_succ_def,cast_zero_def] using (isInternalSetFormula_exs_iff.mp hQR).2
  let Δ : V := insert (internalSetNeg (internalSetSyntacticFree R))
    (internalSetShiftSequent (internalSetShiftSequent Γ))
  have hΔ : IsInternalSetSequent Δ := hΓ.shift.shift.insert hR.syntacticFree.neg
  have hId := identity_of_neg_mem (T := T) hΔ hR.syntacticFree (by simp [Δ])
  rw [hOpenR] at hId
  have hId' : InternalSetTaitProvable T
      (insert (internalSetAnd
        (internalSetSubst (ω : V) 0 β internalSetFreeIdentityMap
          (internalSetClosedGraphCall (m := 3) ![1] a))
        (internalSetAnd (internalSetSubst (ω : V) 0 β internalSetFreeIdentityMap
          (internalSetClosedGraphCall (m := 3) ![0] b))
          (internalSetInsertGraph (internalSetTermFreeShift (internalSetTermFreeShift s))
            (internalSetFvar (1 : V)) (internalSetFvar (0 : V))))) Δ) := by
    simpa only [C,insertBody,internalSetSubst,internalSetSubstAt_and zero_mem_ω] using hId
  have hβentries : ∀ i : Fin 3,
      (![internalSetFvar (0 : V),internalSetFvar (1 : V),
        internalSetTermFreeShift (internalSetTermFreeShift s)] i) ∈
          internalSetTerms (ω : V) 0 := by
    simp only [Fin.forall_fin_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
      Fin.forall_fin_zero,and_true]
    exact ⟨mem_internalSetTerms.mpr (fvar_term 0),
      mem_internalSetTerms.mpr (fvar_term 1),mem_internalSetTerms.mpr hs.termFreeShift.termFreeShift⟩
  have hβ : β ∈ internalSetTerms (ω : V) 0 ^ (3 : V) :=
    (quoteInternalAssignment_valid _ hβentries).2
  have hA : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst (internalSetFvar (1 : V)) a) Δ) := by
    have hAc := hId'.and_elim_left_context
    have hA' := hAc.closedGraphCall_elim (m := 3) ![1] ha hβ hRefl
    change InternalSetTaitProvable T (insert (internalSetSyntacticSubst (β ‘ (1 : V)) a) Δ) at hA'
    rw [show β ‘ (1 : V) = internalSetFvar (1 : V) from
      quoteInternalAssignment_value_fin _ hβentries (1 : Fin 3)] at hA'
    exact hA'
  have hB : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst (internalSetFvar (0 : V)) b) Δ) := by
    have hBc := hId'.and_elim_right_context.and_elim_left_context
    have hB' := hBc.closedGraphCall_elim (m := 3) ![0] hb hβ hRefl
    change InternalSetTaitProvable T (insert (internalSetSyntacticSubst (β ‘ (0 : V)) b) Δ) at hB'
    rw [show β ‘ (0 : V) = internalSetFvar (0 : V) from
      quoteInternalAssignment_value_fin _ hβentries (0 : Fin 3)] at hB'
    exact hB'
  have hI := hId'.and_elim_right_context.and_elim_right_context
  have hCase' : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (1 : V)) a))
        (insert (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (0 : V)) b))
          (insert (internalSetNeg (internalSetInsertGraph
            (internalSetTermFreeShift (internalSetTermFreeShift s))
            (internalSetFvar (1 : V)) (internalSetFvar (0 : V)))) Δ))) := by
    have hAf : IsInternalSetOpenFormula
        (internalSetSyntacticSubst (internalSetFvar (1 : V)) a) := hA.sequent.2 _ (by simp)
    have hBf : IsInternalSetOpenFormula
        (internalSetSyntacticSubst (internalSetFvar (0 : V)) b) := hB.sequent.2 _ (by simp)
    have hIf : IsInternalSetOpenFormula (internalSetInsertGraph
        (internalSetTermFreeShift (internalSetTermFreeShift s))
        (internalSetFvar (1 : V)) (internalSetFvar (0 : V))) := hI.sequent.2 _ (by simp)
    apply hCase.weaken (((hΔ.insert hIf.neg).insert hBf.neg).insert hAf.neg)
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · simp
    rcases mem_insert.mp hp with rfl | hp
    · simp
    rcases mem_insert.mp hp with rfl | hp
    · simp
    exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_insert.mpr (.inr
      (mem_insert.mpr (.inr hp)))))))
  have hCaseR : InternalSetTaitProvable T Δ := cut_three hA hB hI hCase'
  have hNegR : InternalSetTaitProvable T
      (insert (internalSetAll (internalSetNeg R)) (internalSetShiftSequent Γ)) := by
    apply InternalSetTaitProvable.all_intro_context hR.neg hΓ.shift
    rw [internalSetSyntacticFree_neg hR]
    exact hCaseR
  rw [hMain] at h
  apply h.exs_elim hQ hΓ
  rw [hOpenQ,internalSetNeg_exs]
  exact hNegR


private theorem mem_shift_twice {p Γ : V} (hp : p ∈ Γ) :
    internalSetSyntacticShift (internalSetSyntacticShift p) ∈
      internalSetShiftSequent (internalSetShiftSequent Γ) :=
  mem_internalSetShiftSequent.mpr
    ⟨internalSetSyntacticShift p,mem_internalSetShiftSequent.mpr ⟨p,hp,rfl⟩,rfl⟩

private noncomputable def shiftTerm2 (t : V) : V :=
  internalSetTermFreeShift (internalSetTermFreeShift t)

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem shiftTerm2_fvar (n : ℕ) :
    shiftTerm2 (internalSetFvar (n : V)) = internalSetFvar ((n + 2 : ℕ) : V) := by
  unfold shiftTerm2
  rw [internalSetTermFreeShift_fvar (ofNat_mem_ω n),
    internalSetTermFreeShift_fvar (ω_succ_closed (ofNat_mem_ω n))]
  simp only [num_succ_def]

private theorem shift_instance_twice {p t : V}
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    internalSetSyntacticShift (internalSetSyntacticShift (internalSetSyntacticSubst t p)) =
      internalSetSyntacticSubst (shiftTerm2 t) p := by
  rw [internalSetSyntacticShift_subst_of_closed hp ht,
    internalSetSyntacticShift_subst_of_closed hp ht.termFreeShift]
  rfl

private theorem shift_neg_twice {p : V} (hp : IsInternalSetOpenFormula p) :
    internalSetSyntacticShift (internalSetSyntacticShift (internalSetNeg p)) =
      internalSetNeg (internalSetSyntacticShift (internalSetSyntacticShift p)) := by
  rw [internalSetSyntacticShift_neg hp,internalSetSyntacticShift_neg hp.syntacticShift]

private theorem shift_graph_twice {z x y : V}
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x)
    (hy : IsInternalSetTerm (ω : V) (0 : V) y) :
    internalSetSyntacticShift (internalSetSyntacticShift (internalSetInsertGraph z x y)) =
      internalSetInsertGraph (shiftTerm2 z) (shiftTerm2 x) (shiftTerm2 y) := by
  rw [internalSetSyntacticShift_insertGraph hz hx hy,
    internalSetSyntacticShift_insertGraph hz.termFreeShift hx.termFreeShift hy.termFreeShift]
  rfl

private theorem shift_rel_twice (r s t : V) :
    internalSetSyntacticShift (internalSetSyntacticShift (internalSetRel r s t)) =
      internalSetRel r (shiftTerm2 s) (shiftTerm2 t) := by
  rw [internalSetSyntacticShift_rel,internalSetSyntacticShift_rel]
  rfl

/-- Insertion preserves proof-theoretic uniqueness. Four genuine child
witnesses are opened; child uniqueness and the fixed six-term insertion
congruence proof then identify the two outputs. No existence premise or
semantic identification of native name formulas is used. -/
theorem InternalSetNameUnique.insertName {T a b : V}
    (hUa : InternalSetNameUnique T a) (hUb : InternalSetNameUnique T b)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setInsertCongruenceSentence} : V))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T) :
    InternalSetNameUnique T (internalSetInsertName a b) := by
  intro s t hs ht
  let N : V := internalSetInsertName a b
  let Γ : V := insert (internalSetNeg (internalSetSyntacticSubst s N))
    (insert (internalSetNeg (internalSetSyntacticSubst t N))
      ({internalSetRel (0 : V) s t} : V))
  let Ξ : V := insert
    (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (1 : V)) a))
    (insert (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (0 : V)) b))
      (insert (internalSetNeg (internalSetInsertGraph (shiftTerm2 s)
        (internalSetFvar (1 : V)) (internalSetFvar (0 : V))))
        (internalSetShiftSequent (internalSetShiftSequent Γ))))
  let Ω : V := insert
    (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (1 : V)) a))
    (insert (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (0 : V)) b))
      (insert (internalSetNeg (internalSetInsertGraph (shiftTerm2 (shiftTerm2 t))
        (internalSetFvar (1 : V)) (internalSetFvar (0 : V))))
        (internalSetShiftSequent (internalSetShiftSequent Ξ))))
  have hN : IsInternalSetFormula (∅ : V) (1 : V) N := ha.insertName hb
  have hS := (hN.mono_free (empty_subset (ω : V))).syntacticSubst hs
  have hT := (hN.mono_free (empty_subset (ω : V))).syntacticSubst ht
  have hE : IsInternalSetOpenFormula (internalSetRel (0 : V) s t) :=
    isInternalSetFormula_rel_iff.mpr ⟨zero_mem_ω,by simp,hs,ht⟩
  have hΓ : IsInternalSetSequent Γ :=
    ((isInternalSetSequent_singleton_iff.mpr hE).insert hT.neg).insert hS.neg
  have haF (n : ℕ) : IsInternalSetOpenFormula
      (internalSetSyntacticSubst (internalSetFvar (n : V)) a) :=
    (ha.mono_free (empty_subset _)).syntacticSubst (fvar_term n)
  have hbF (n : ℕ) : IsInternalSetOpenFormula
      (internalSetSyntacticSubst (internalSetFvar (n : V)) b) :=
    (hb.mono_free (empty_subset _)).syntacticSubst (fvar_term n)
  have hs2 : IsInternalSetTerm (ω : V) (0 : V) (shiftTerm2 s) := hs.termFreeShift.termFreeShift
  have ht2 : IsInternalSetTerm (ω : V) (0 : V) (shiftTerm2 t) := ht.termFreeShift.termFreeShift
  have hs4 : IsInternalSetTerm (ω : V) (0 : V) (shiftTerm2 (shiftTerm2 s)) :=
    hs2.termFreeShift.termFreeShift
  have ht4 : IsInternalSetTerm (ω : V) (0 : V) (shiftTerm2 (shiftTerm2 t)) :=
    ht2.termFreeShift.termFreeShift
  have hIs := internalSetInsertGraph_formula hs2 (fvar_term (V := V) 1) (fvar_term (V := V) 0)
  have hIt := internalSetInsertGraph_formula ht4 (fvar_term (V := V) 1) (fvar_term (V := V) 0)
  have hΞ : IsInternalSetSequent Ξ :=
    ((hΓ.shift.shift.insert hIs.neg).insert (hbF 0).neg).insert (haF 1).neg
  have hΩ : IsInternalSetSequent Ω :=
    ((hΞ.shift.shift.insert hIt.neg).insert (hbF 0).neg).insert (haF 1).neg
  have hSpos := identity_of_neg_mem (T := T) hΓ hS (by simp [Γ])
  have hTpos := identity_of_neg_mem (T := T) hΓ hT (by simp [Γ])
  have hTshift := hTpos.shift.shift
  rw [internalSetShiftSequent_insert,internalSetShiftSequent_insert,
    shift_instance_twice hN ht] at hTshift
  have hTinner : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst (shiftTerm2 t) N) Ξ) :=
    hTshift.weaken (hΞ.insert ((hN.mono_free (empty_subset _)).syntacticSubst ht2)) (by
      intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · simp
      · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_insert.mpr (.inr
          (mem_insert.mpr (.inr hp))))))))
  apply hSpos.insertName_elim ha hb hs hRefl
  change InternalSetTaitProvable T Ξ
  apply hTinner.insertName_elim ha hb ht2 hRefl
  change InternalSetTaitProvable T Ω
  have hNegA3 : internalSetNeg
      (internalSetSyntacticSubst (internalSetFvar (3 : V)) a) ∈ Ω := by
    have hh := mem_shift_twice (Γ := Ξ)
      (p := internalSetNeg (internalSetSyntacticSubst (internalSetFvar (1 : V)) a))
      (by simp [Ξ])
    change internalSetSyntacticShift (internalSetSyntacticShift
      (internalSetNeg (internalSetSyntacticSubst (internalSetFvar ((1 : ℕ) : V)) a))) ∈
        internalSetShiftSequent (internalSetShiftSequent Ξ) at hh
    rw [shift_neg_twice (haF 1),shift_instance_twice ha (fvar_term 1),shiftTerm2_fvar] at hh
    exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_insert.mpr (.inr hh)))))
  have hNegB2 : internalSetNeg
      (internalSetSyntacticSubst (internalSetFvar (2 : V)) b) ∈ Ω := by
    have hh := mem_shift_twice (Γ := Ξ)
      (p := internalSetNeg (internalSetSyntacticSubst (internalSetFvar (0 : V)) b))
      (by simp [Ξ])
    change internalSetSyntacticShift (internalSetSyntacticShift
      (internalSetNeg (internalSetSyntacticSubst (internalSetFvar ((0 : ℕ) : V)) b))) ∈
        internalSetShiftSequent (internalSetShiftSequent Ξ) at hh
    rw [shift_neg_twice (hbF 0),shift_instance_twice hb (fvar_term 0),shiftTerm2_fvar] at hh
    exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_insert.mpr (.inr hh)))))
  have hNegIs : internalSetNeg (internalSetInsertGraph (shiftTerm2 (shiftTerm2 s))
      (internalSetFvar (3 : V)) (internalSetFvar (2 : V))) ∈ Ω := by
    have hh := mem_shift_twice (Γ := Ξ)
      (p := internalSetNeg (internalSetInsertGraph (shiftTerm2 s)
        (internalSetFvar (1 : V)) (internalSetFvar (0 : V)))) (by simp [Ξ])
    change internalSetSyntacticShift (internalSetSyntacticShift
      (internalSetNeg (internalSetInsertGraph (shiftTerm2 s)
        (internalSetFvar ((1 : ℕ) : V)) (internalSetFvar ((0 : ℕ) : V))))) ∈
          internalSetShiftSequent (internalSetShiftSequent Ξ) at hh
    rw [shift_neg_twice hIs,shift_graph_twice hs2 (fvar_term 1) (fvar_term 0),
      shiftTerm2_fvar,shiftTerm2_fvar] at hh
    exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_insert.mpr (.inr hh)))))
  have hA3 := identity_of_neg_mem (T := T) hΩ (haF 3) hNegA3
  have hA1 := identity_of_neg_mem (T := T) hΩ (haF 1) (by simp [Ω])
  have hB2 := identity_of_neg_mem (T := T) hΩ (hbF 2) hNegB2
  have hB0 := identity_of_neg_mem (T := T) hΩ (hbF 0) (by simp [Ω])
  have hI : InternalSetTaitProvable T (insert
      (internalSetInsertGraph (shiftTerm2 (shiftTerm2 s))
        (internalSetFvar (3 : V)) (internalSetFvar (2 : V))) Ω) :=
    identity_of_neg_mem hΩ (internalSetInsertGraph_formula hs4 (fvar_term 3) (fvar_term 2)) hNegIs
  have hJ : InternalSetTaitProvable T (insert
      (internalSetInsertGraph (shiftTerm2 (shiftTerm2 t))
        (internalSetFvar (1 : V)) (internalSetFvar (0 : V))) Ω) :=
    identity_of_neg_mem hΩ hIt (by simp [Ω])
  have hX := hUa.eq_of_instances (fvar_term 3) (fvar_term 1) hA3 hA1
  have hY := hUb.eq_of_instances (fvar_term 2) (fvar_term 0) hB2 hB0
  have hEq := InternalSetTaitProvable.insert_congr_context hSeed hs4 ht4
    (fvar_term 3) (fvar_term 1) (fvar_term 2) (fvar_term 0) hX hY hI hJ
  have hEqMem : internalSetRel (0 : V) (shiftTerm2 (shiftTerm2 s))
      (shiftTerm2 (shiftTerm2 t)) ∈ Ω := by
    have hh := mem_shift_twice (mem_shift_twice (Γ := Γ) (p := internalSetRel (0 : V) s t)
      (by simp [Γ]))
    rw [shift_rel_twice,shift_rel_twice] at hh
    have hSub : internalSetShiftSequent (internalSetShiftSequent Γ) ⊆ Ξ := by
      intro q hq
      exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_insert.mpr (.inr hq)))))
    have hLift := internalSetShiftSequent_mono (internalSetShiftSequent_mono hSub) _ hh
    exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_insert.mpr (.inr hLift)))))
  apply hEq.weaken hΩ
  intro q hq
  rcases mem_insert.mp hq with rfl | hq
  · exact hEqMem
  · exact hq

/-- Concrete ZF insertion-name uniqueness. Child uniqueness is enough:
child existence, syntax standardness and semantic name correctness are
not additional premises. -/
theorem internalSetZFNameUnique_insertName {a b : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hUa : InternalSetNameUnique (internalSetZFAxioms : V) a)
    (hUb : InternalSetNameUnique (internalSetZFAxioms : V) b) :
    InternalSetNameUnique (internalSetZFAxioms : V) (internalSetInsertName a b) :=
  hUa.insertName hUb ha hb internalSetZFProvable_insertCongruenceSentence
    (quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.refl))

end LO.FirstOrder.SetTheory
