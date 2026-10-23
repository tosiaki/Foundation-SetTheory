module

public import Foundation.FirstOrder.SetTheory.InternalSetTaitRuleCertificateSoundness

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Pack only the fixed number of local rule objects and certificate
supports. This does not enumerate any internally finite formula or proof. -/
private theorem exists_hf_rule_support {k l : ℕ} (values : Fin k → V)
    (hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V))
    (supports : Fin l → V)
    (hSupports : ∀ i, supports i ∈ cumulativeHierarchy (ω : V)) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      (∀ i, values i ∈ W) ∧ ∀ i, supports i ⊆ W := by
  let Q := quoteInternalFiniteSet values Finset.univ
  let S := quoteInternalFiniteSet supports Finset.univ
  have hQ : Q ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite values Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i,_hi,rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact hValues i)
  have hS : S ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite supports Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i,_hi,rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact hSupports i)
  refine ⟨Q ∪ ⋃ˢ S,isLimitOrdinal_omega.union_mem_cumulativeHierarchy hQ
    (IsOrdinal.ω.sUnion_mem_cumulativeHierarchy hS),?_,?_⟩
  · intro i
    exact mem_union_iff.mpr (.inl (mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩))
  · intro i x hx
    exact mem_union_iff.mpr (.inr (mem_sUnion_iff.mpr
      ⟨supports i,mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩,hx⟩))

private theorem free_witness_mono {y p C W : V} (hCW : C ⊆ W)
    (h : V ⊧/![y,p,C] boundedInternalSetSyntacticFreeWitness) :
    V ⊧/![y,p,W] boundedInternalSetSyntacticFreeWitness := by
  apply (eval_boundedInternalSetSyntacticFreeWitness_iff (V := V) ![y,p,W]).mpr
  exact boundedInternalSetSyntacticOperationWitness_mono_support .free (V := V)
    (y := y) (t := p) (p := p) (W := C) (D := W) hCW
    ((eval_boundedInternalSetSyntacticFreeWitness_iff (V := V) ![y,p,C]).mp h)

private theorem subst_witness_mono {y t p C W : V} (hCW : C ⊆ W)
    (h : V ⊧/![y,t,p,C] boundedInternalSetSyntacticSubstWitness) :
    V ⊧/![y,t,p,W] boundedInternalSetSyntacticSubstWitness :=
  boundedInternalSetSyntacticOperationWitness_mono_support .subst (V := V)
    (y := y) (t := t) (p := p) (W := C) (D := W) hCW h

private theorem rule_identity_complete {T H Γ C : V}
    (hΓ : IsInternalSetSequent Γ) (hC : C ∈ cumulativeHierarchy (ω : V))
    (hParse : V ⊧/![Γ,C] boundedInternalSetSequentContainerWitness)
    (h : ∃ p ∈ Γ, internalSetNeg p ∈ Γ) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![T,H,Γ,W] boundedInternalSetTaitRuleWitness := by
  obtain ⟨p,hp,hn⟩ := h
  obtain ⟨N,hN,hNeg⟩ := exists_hf_boundedInternalSetNegContainerWitness
    (hΓ.2 p hp).mem_cumulativeHierarchy_omega
  obtain ⟨W,hW,_hMem,hSub⟩ := exists_hf_rule_support (V := V) (![] : Fin 0 → V)
    (fun i ↦ Fin.elim0 i) ![C,N] (by
      simp only [Fin.forall_fin_succ]
      exact ⟨hC,hN,fun i ↦ Fin.elim0 i⟩)
  refine ⟨W,hW,(eval_boundedInternalSetTaitRuleWitness_iff (V := V) ![T,H,Γ,W]).mpr
    ⟨boundedInternalSetSequentContainerWitness_mono_support (V := V)
      (Γ := Γ) (W := C) (D := W) (hSub 0) hParse,.inl ?_⟩⟩
  exact (eval_boundedInternalSetTaitIdentityClause_iff (V := V) ![T,H,Γ,W]).mpr
    ⟨p,hp,internalSetNeg p,hn,boundedInternalSetNegContainerWitness_mono_support (V := V)
      (y := internalSetNeg p) (p := p) (W := N) (C := W) (hSub 1) hNeg⟩

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem rule_axiom_complete {T H Γ C : V}
    (hC : C ∈ cumulativeHierarchy (ω : V))
    (hParse : V ⊧/![Γ,C] boundedInternalSetSequentContainerWitness)
    (h : ∃ p ∈ Γ, p ∈ T) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![T,H,Γ,W] boundedInternalSetTaitRuleWitness := by
  obtain ⟨p,hp,hT⟩ := h
  refine ⟨C,hC,(eval_boundedInternalSetTaitRuleWitness_iff (V := V) ![T,H,Γ,C]).mpr ⟨hParse,.inr (.inl ?_)⟩⟩
  exact (eval_boundedInternalSetTaitAxiomClause_iff (V := V)
    boundedInternalSetTaitAxiomMembership ![T,H,Γ,C]).mpr
    ⟨p,hp,(eval_boundedInternalSetTaitAxiomMembership_iff (V := V) ![T,p,C]).mpr hT⟩

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem rule_verum_complete {T H Γ C : V}
    (hC : C ∈ cumulativeHierarchy (ω : V))
    (hParse : V ⊧/![Γ,C] boundedInternalSetSequentContainerWitness)
    (h : (internalSetVerum : V) ∈ Γ) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![T,H,Γ,W] boundedInternalSetTaitRuleWitness := by
  refine ⟨C,hC,(eval_boundedInternalSetTaitRuleWitness_iff (V := V) ![T,H,Γ,C]).mpr ⟨hParse,.inr (.inr (.inl ?_))⟩⟩
  exact (eval_boundedInternalSetTaitVerumClause_iff (V := V) ![T,H,Γ,C]).mpr h

private theorem rule_and_complete {T H Γ C : V}
    (hΓ : IsInternalSetSequent Γ) (hC : C ∈ cumulativeHierarchy (ω : V))
    (hParse : V ⊧/![Γ,C] boundedInternalSetSequentContainerWitness)
    (h : ∃ p q, internalSetAnd p q ∈ Γ ∧ insert p Γ ∈ H ∧ insert q Γ ∈ H) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![T,H,Γ,W] boundedInternalSetTaitRuleWitness := by
  obtain ⟨p,q,ha,hP,hQ⟩ := h
  have hpq := isInternalSetFormula_and_iff.mp (hΓ.2 _ ha)
  obtain ⟨W,hW,hMem,hSub⟩ := exists_hf_rule_support (V := V) ![p,q] (by
      simp only [Fin.forall_fin_succ]
      exact ⟨hpq.1.mem_cumulativeHierarchy_omega,hpq.2.mem_cumulativeHierarchy_omega,
        fun i ↦ Fin.elim0 i⟩) ![C] (by
      simp only [Fin.forall_fin_succ]
      exact ⟨hC,fun i ↦ Fin.elim0 i⟩)
  refine ⟨W,hW,(eval_boundedInternalSetTaitRuleWitness_iff (V := V) ![T,H,Γ,W]).mpr
    ⟨boundedInternalSetSequentContainerWitness_mono_support (V := V)
      (Γ := Γ) (W := C) (D := W) (hSub 0) hParse,
      .inr (.inr (.inr (.inl ?_)))⟩⟩
  exact (eval_boundedInternalSetTaitAndClause_iff (V := V) ![T,H,Γ,W]).mpr
    ⟨p,hMem 0,q,hMem 1,internalSetAnd p q,ha,insert p Γ,hP,insert q Γ,hQ,rfl,rfl,rfl⟩

private theorem rule_or_complete {T H Γ C : V}
    (hΓ : IsInternalSetSequent Γ) (hC : C ∈ cumulativeHierarchy (ω : V))
    (hParse : V ⊧/![Γ,C] boundedInternalSetSequentContainerWitness)
    (h : ∃ p q, internalSetOr p q ∈ Γ ∧ insert p (insert q Γ) ∈ H) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![T,H,Γ,W] boundedInternalSetTaitRuleWitness := by
  obtain ⟨p,q,ha,hP⟩ := h
  have hpq := isInternalSetFormula_or_iff.mp (hΓ.2 _ ha)
  have hu := isLimitOrdinal_omega.insert_mem_cumulativeHierarchy
    hpq.2.mem_cumulativeHierarchy_omega hΓ.mem_cumulativeHierarchy_omega
  obtain ⟨W,hW,hMem,hSub⟩ := exists_hf_rule_support (V := V) ![p,q,insert q Γ] (by
      simp only [Fin.forall_fin_succ]
      exact ⟨hpq.1.mem_cumulativeHierarchy_omega,hpq.2.mem_cumulativeHierarchy_omega,hu,
        fun i ↦ Fin.elim0 i⟩) ![C] (by
      simp only [Fin.forall_fin_succ]
      exact ⟨hC,fun i ↦ Fin.elim0 i⟩)
  refine ⟨W,hW,(eval_boundedInternalSetTaitRuleWitness_iff (V := V) ![T,H,Γ,W]).mpr
    ⟨boundedInternalSetSequentContainerWitness_mono_support (V := V)
      (Γ := Γ) (W := C) (D := W) (hSub 0) hParse,
      .inr (.inr (.inr (.inr (.inl ?_))))⟩⟩
  exact (eval_boundedInternalSetTaitOrClause_iff (V := V) ![T,H,Γ,W]).mpr
    ⟨p,hMem 0,q,hMem 1,internalSetOr p q,ha,insert q Γ,hMem 2,
      insert p (insert q Γ),hP,rfl,rfl,rfl⟩

private theorem rule_all_complete {T H Γ C : V}
    (hΓ : IsInternalSetSequent Γ) (hC : C ∈ cumulativeHierarchy (ω : V))
    (hParse : V ⊧/![Γ,C] boundedInternalSetSequentContainerWitness)
    (h : ∃ p, internalSetAll p ∈ Γ ∧
      insert (internalSetSyntacticFree p) (internalSetShiftSequent Γ) ∈ H) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![T,H,Γ,W] boundedInternalSetTaitRuleWitness := by
  obtain ⟨p,ha,hP⟩ := h
  have hp := (isInternalSetFormula_all_iff.mp (hΓ.2 _ ha)).2
  obtain ⟨F,hF,hFree⟩ := exists_hf_boundedInternalSetSyntacticFreeWitness hp
  obtain ⟨S,hS,hShift⟩ := exists_hf_boundedInternalSetShiftSequentWitness hΓ
  obtain ⟨W,hW,hMem,hSub⟩ := exists_hf_rule_support
    ![p,internalSetSyntacticFree p,internalSetShiftSequent Γ] (by
      simp only [Fin.forall_fin_succ]
      exact ⟨hp.mem_cumulativeHierarchy_omega,hp.syntacticFree.mem_cumulativeHierarchy_omega,
        hΓ.shift.mem_cumulativeHierarchy_omega,fun i ↦ Fin.elim0 i⟩) ![C,F,S] (by
      simp only [Fin.forall_fin_succ]
      exact ⟨hC,hF,hS,fun i ↦ Fin.elim0 i⟩)
  refine ⟨W,hW,(eval_boundedInternalSetTaitRuleWitness_iff (V := V) ![T,H,Γ,W]).mpr
    ⟨boundedInternalSetSequentContainerWitness_mono_support (V := V)
      (Γ := Γ) (W := C) (D := W) (hSub 0) hParse,
      .inr (.inr (.inr (.inr (.inr (.inl ?_)))))⟩⟩
  exact (eval_boundedInternalSetTaitAllClause_iff (V := V) ![T,H,Γ,W]).mpr
    ⟨p,hMem 0,internalSetAll p,ha,internalSetSyntacticFree p,hMem 1,
      internalSetShiftSequent Γ,hMem 2,
      insert (internalSetSyntacticFree p) (internalSetShiftSequent Γ),hP,rfl,
      free_witness_mono (V := V) (y := internalSetSyntacticFree p)
      (p := p) (C := F) (W := W) (hSub 1) hFree,
      boundedInternalSetShiftSequentWitness_mono_support (V := V)
      (Δ := internalSetShiftSequent Γ) (Γ := Γ) (W := S) (D := W) (hSub 2) hShift,rfl⟩

private theorem rule_exs_complete {T H Γ C : V}
    (hΓ : IsInternalSetSequent Γ) (hC : C ∈ cumulativeHierarchy (ω : V))
    (hParse : V ⊧/![Γ,C] boundedInternalSetSequentContainerWitness)
    (h : ∃ p t, internalSetExs p ∈ Γ ∧ IsInternalSetTerm (ω : V) (0 : V) t ∧
      insert (internalSetSyntacticSubst t p) Γ ∈ H) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![T,H,Γ,W] boundedInternalSetTaitRuleWitness := by
  obtain ⟨p,t,ha,ht,hP⟩ := h
  have hp := (isInternalSetFormula_exs_iff.mp (hΓ.2 _ ha)).2
  obtain ⟨S,hS,hSubst⟩ := exists_hf_boundedInternalSetSyntacticSubstWitness hp ht
  obtain ⟨W,hW,hMem,hSub⟩ := exists_hf_rule_support
    ![p,t,internalSetSyntacticSubst t p] (by
      simp only [Fin.forall_fin_succ]
      exact ⟨hp.mem_cumulativeHierarchy_omega,ht.mem_cumulativeHierarchy_omega,
        (hp.syntacticSubst ht).mem_cumulativeHierarchy_omega,fun i ↦ Fin.elim0 i⟩) ![C,S] (by
      simp only [Fin.forall_fin_succ]
      exact ⟨hC,hS,fun i ↦ Fin.elim0 i⟩)
  refine ⟨W,hW,(eval_boundedInternalSetTaitRuleWitness_iff (V := V) ![T,H,Γ,W]).mpr
    ⟨boundedInternalSetSequentContainerWitness_mono_support (V := V)
      (Γ := Γ) (W := C) (D := W) (hSub 0) hParse,
      .inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))⟩⟩
  exact (eval_boundedInternalSetTaitExsClause_iff (V := V) ![T,H,Γ,W]).mpr
    ⟨p,hMem 0,t,hMem 1,internalSetExs p,ha,internalSetSyntacticSubst t p,hMem 2,
      insert (internalSetSyntacticSubst t p) Γ,hP,rfl,subst_witness_mono (V := V) (y := internalSetSyntacticSubst t p)
      (t := t) (p := p) (C := S) (W := W) (hSub 1) hSubst,rfl⟩

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem rule_weakening_complete {T H Γ C : V}
    (hC : C ∈ cumulativeHierarchy (ω : V))
    (hParse : V ⊧/![Γ,C] boundedInternalSetSequentContainerWitness)
    (h : ∃ Δ ∈ H, Δ ⊆ Γ) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![T,H,Γ,W] boundedInternalSetTaitRuleWitness := by
  refine ⟨C,hC,(eval_boundedInternalSetTaitRuleWitness_iff (V := V) ![T,H,Γ,C]).mpr
    ⟨hParse,.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_)))))))⟩⟩
  exact (eval_boundedInternalSetTaitWeakeningClause_iff (V := V) ![T,H,Γ,C]).mpr h

private theorem rule_shift_complete {T H Γ C : V}
    (hC : C ∈ cumulativeHierarchy (ω : V))
    (hParse : V ⊧/![Γ,C] boundedInternalSetSequentContainerWitness)
    (h : ∃ Δ ∈ H, IsInternalSetSequent Δ ∧ Γ = internalSetShiftSequent Δ) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![T,H,Γ,W] boundedInternalSetTaitRuleWitness := by
  obtain ⟨Δ,hΔ,hΔSeq,hEq⟩ := h
  obtain ⟨S,hS,hShift⟩ := exists_hf_boundedInternalSetShiftSequentWitness hΔSeq
  obtain ⟨W,hW,_hMem,hSub⟩ := exists_hf_rule_support (V := V) (![] : Fin 0 → V)
    (fun i ↦ Fin.elim0 i) ![C,S] (by
      simp only [Fin.forall_fin_succ]
      exact ⟨hC,hS,fun i ↦ Fin.elim0 i⟩)
  refine ⟨W,hW,(eval_boundedInternalSetTaitRuleWitness_iff (V := V) ![T,H,Γ,W]).mpr
    ⟨boundedInternalSetSequentContainerWitness_mono_support (V := V)
      (Γ := Γ) (W := C) (D := W) (hSub 0) hParse,
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))))⟩⟩
  apply (eval_boundedInternalSetTaitShiftClause_iff (V := V) ![T,H,Γ,W]).mpr
  refine ⟨Δ,hΔ,?_⟩
  exact hEq.symm ▸ boundedInternalSetShiftSequentWitness_mono_support (V := V)
      (Δ := internalSetShiftSequent Δ) (Γ := Δ) (W := S) (D := W) (hSub 1) hShift

private theorem rule_cut_complete {T H Γ C : V}
    (hΓ : IsInternalSetSequent Γ) (hC : C ∈ cumulativeHierarchy (ω : V))
    (hParse : V ⊧/![Γ,C] boundedInternalSetSequentContainerWitness)
    (h : ∃ p, IsInternalSetOpenFormula p ∧ insert p Γ ∈ H ∧ insert (internalSetNeg p) Γ ∈ H) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![T,H,Γ,W] boundedInternalSetTaitRuleWitness := by
  obtain ⟨p,hp,hP,hQ⟩ := h
  obtain ⟨N,hN,hNeg⟩ := exists_hf_boundedInternalSetNegContainerWitness hp.mem_cumulativeHierarchy_omega
  obtain ⟨P,hPSeq,hPremise⟩ := (hΓ.insert hp).exists_hf_bounded_certificate
  obtain ⟨W,hW,hMem,hSub⟩ := exists_hf_rule_support (V := V) ![p,internalSetNeg p] (by
      simp only [Fin.forall_fin_succ]
      exact ⟨hp.mem_cumulativeHierarchy_omega,
        internalSetNeg_mem_cumulativeHierarchy_omega hp.mem_cumulativeHierarchy_omega,
        fun i ↦ Fin.elim0 i⟩) ![C,N,P] (by
      simp only [Fin.forall_fin_succ]
      exact ⟨hC,hN,hPSeq,fun i ↦ Fin.elim0 i⟩)
  refine ⟨W,hW,(eval_boundedInternalSetTaitRuleWitness_iff (V := V) ![T,H,Γ,W]).mpr
    ⟨boundedInternalSetSequentContainerWitness_mono_support (V := V)
      (Γ := Γ) (W := C) (D := W) (hSub 0) hParse,
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ?_))))))))⟩⟩
  exact (eval_boundedInternalSetTaitCutClause_iff (V := V) ![T,H,Γ,W]).mpr
    ⟨p,hMem 0,internalSetNeg p,hMem 1,insert p Γ,hP,insert (internalSetNeg p) Γ,hQ,
      boundedInternalSetNegContainerWitness_mono_support (V := V)
      (y := internalSetNeg p) (p := p) (W := N) (C := W) (hSub 1) hNeg,rfl,rfl,
      boundedInternalSetSequentContainerWitness_mono_support (V := V)
      (Γ := insert p Γ) (W := P) (D := W) (hSub 2) hPremise⟩

/-- Every actual rule admits an HF support, even when T and H are
infinite raw sets. Only the selected local rule data and their bounded
certificates are collected. Native syntax and proof data need not be
externally standard, and no object-level choice principle is used. -/
theorem exists_hf_boundedInternalSetTaitRuleWitness {T H Γ : V}
    (hRule : IsInternalSetTaitRule T H Γ) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![T,H,Γ,W] boundedInternalSetTaitRuleWitness := by
  obtain ⟨hΓ,hRule⟩ := hRule
  obtain ⟨C,hC,hParse⟩ := hΓ.exists_hf_bounded_certificate
  rcases hRule with h | h | h | h | h | h | h | h | h | h
  · exact rule_identity_complete (V := V) (T := T) (H := H) (Γ := Γ) (C := C) hΓ hC hParse h
  · exact rule_axiom_complete (V := V) (T := T) (H := H) (Γ := Γ) (C := C) hC hParse h
  · exact rule_verum_complete (V := V) (T := T) (H := H) (Γ := Γ) (C := C) hC hParse h
  · exact rule_and_complete (V := V) (T := T) (H := H) (Γ := Γ) (C := C) hΓ hC hParse h
  · exact rule_or_complete (V := V) (T := T) (H := H) (Γ := Γ) (C := C) hΓ hC hParse h
  · exact rule_all_complete (V := V) (T := T) (H := H) (Γ := Γ) (C := C) hΓ hC hParse h
  · exact rule_exs_complete (V := V) (T := T) (H := H) (Γ := Γ) (C := C) hΓ hC hParse h
  · exact rule_weakening_complete (V := V) (T := T) (H := H) (Γ := Γ) (C := C) hC hParse h
  · exact rule_shift_complete (V := V) (T := T) (H := H) (Γ := Γ) (C := C) hC hParse h
  · exact rule_cut_complete (V := V) (T := T) (H := H) (Γ := Γ) (C := C) hΓ hC hParse h

/-- The one unbounded existential supplies the common support. Its
checking matrix is membership-bounded; arbitrary T and H stay explicit. -/
def internalSetTaitRuleCertificateGraph : Semisentence ℒₛₑₜ 3 :=
  ∃⁰ boundedInternalSetTaitRuleWitness.subst ![#1,#2,#3,#0]

theorem isInternalSetTaitRule_iff_hf_bounded_certificate {T H Γ : V} :
    IsInternalSetTaitRule T H Γ ↔ ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![T,H,Γ,W] boundedInternalSetTaitRuleWitness :=
  ⟨exists_hf_boundedInternalSetTaitRuleWitness (V := V) (T := T) (H := H) (Γ := Γ),
    fun ⟨_W,_hW,hAccept⟩ ↦ boundedInternalSetTaitRuleWitness_sound (V := V) (T := T) (H := H) (Γ := Γ) (W := _W) hAccept⟩

@[simp] theorem eval_internalSetTaitRuleCertificateGraph_iff (e : Fin 3 → V) :
    V ⊧/e internalSetTaitRuleCertificateGraph ↔ IsInternalSetTaitRule (e 0) (e 1) (e 2) := by
  have hEval : V ⊧/e internalSetTaitRuleCertificateGraph ↔
      ∃ W, V ⊧/![e 0,e 1,e 2,W] boundedInternalSetTaitRuleWitness := by
    simp [internalSetTaitRuleCertificateGraph]
  rw [hEval]
  constructor
  · rintro ⟨_W,hAccept⟩
    exact boundedInternalSetTaitRuleWitness_sound hAccept
  · intro hRule
    obtain ⟨W,_hW,hAccept⟩ := exists_hf_boundedInternalSetTaitRuleWitness (V := V)
      (T := e 0) (H := e 1) (Γ := e 2) hRule
    exact ⟨W,hAccept⟩

instance internalSetTaitRuleCertificateGraph.defined :
    ℒₛₑₜ-relation₃[V] IsInternalSetTaitRule via internalSetTaitRuleCertificateGraph :=
  ⟨eval_internalSetTaitRuleCertificateGraph_iff⟩

theorem eval_internalSetTaitRuleCertificateGraph_iff_original (e : Fin 3 → V) :
    V ⊧/e internalSetTaitRuleCertificateGraph ↔ V ⊧/e IsInternalSetTaitRule.dfn := by simp

end LO.FirstOrder.SetTheory
