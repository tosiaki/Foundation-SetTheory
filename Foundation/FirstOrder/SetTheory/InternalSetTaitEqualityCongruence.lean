module

public import Foundation.FirstOrder.SetTheory.InternalSetTaitPatternInstantiation
public import Foundation.FirstOrder.SetTheory.InternalSetTaitPropositionalClosure
public import Foundation.FirstOrder.SetTheory.InternalSetTaitEquality

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

private theorem quoted_axiom {T : V} {σ : Sentence ℒₛₑₜ}
    (hσ : SetSyntaxQuotation.quoteSetSentence (V := V) σ ∈ T) :
    InternalSetTaitProvable T ({SetSyntaxQuotation.quoteSetSentence σ} : V) :=
  internalSetTaitProvable_axiom
    (isInternalSetSequent_singleton_iff.mpr
      (isInternalSetFormula_quoteSetSemisentence (ω : V) σ)) (by simp) hσ

/-- Instantiate the fixed symmetry axiom at arbitrary native terms. -/
theorem internalSetTaitProvable_eq_symm_instance {T t u : V}
    (hAx : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hu : IsInternalSetTerm (ω : V) (0 : V) u) :
    InternalSetTaitProvable T
      ({internalSetImp (internalSetRel (0 : V) t u) (internalSetRel (0 : V) u t)} : V) := by
  obtain ⟨i,hi,rfl⟩ := ht.exists_fvar_of_zero
  obtain ⟨j,hj,rfl⟩ := hu.exists_fvar_of_zero
  let c : Fin 2 → V := ![i,j]
  have hc : ∀ x, c x ∈ (ω : V) := by simp [c,Fin.forall_fin_succ,hi,hj]
  let φ : Semiformula ℒₛₑₜ (Fin 2) 2 := “#1 = #0 → #0 = #1”
  have hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c (∀⁰* φ)} : V) := quoted_axiom hAx
  have hInst := InternalSetTaitProvable.allClosure_elim_quote c hc φ
    (![(&1 : Semiterm ℒₛₑₜ (Fin 2) 0),&0]) hSeed
  have hCode : SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode c (φ ⇜ ![(&1 : Semiterm ℒₛₑₜ (Fin 2) 0),&0]) =
      internalSetImp (internalSetRel (0 : V) (internalSetFvar i) (internalSetFvar j))
        (internalSetRel (0 : V) (internalSetFvar j) (internalSetFvar i)) := by
    exact (internalSetImp_quoteFormula c
      (“&0 = &1” : Semiformula ℒₛₑₜ (Fin 2) 0) (“&1 = &0” : Semiformula ℒₛₑₜ (Fin 2) 0)).symm
  exact hCode ▸ hInst

/-- Instantiate the fixed transitivity axiom at arbitrary native terms. -/
theorem internalSetTaitProvable_eq_trans_instance {T t u v : V}
    (hAx : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.trans ℒₛₑₜ) ∈ T)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hu : IsInternalSetTerm (ω : V) (0 : V) u)
    (hv : IsInternalSetTerm (ω : V) (0 : V) v) :
    InternalSetTaitProvable T ({internalSetImp (internalSetRel (0 : V) t u)
      (internalSetImp (internalSetRel (0 : V) u v) (internalSetRel (0 : V) t v))} : V) := by
  obtain ⟨i,hi,rfl⟩ := ht.exists_fvar_of_zero
  obtain ⟨j,hj,rfl⟩ := hu.exists_fvar_of_zero
  obtain ⟨k,hk,rfl⟩ := hv.exists_fvar_of_zero
  let c : Fin 3 → V := ![i,j,k]
  have hc : ∀ x, c x ∈ (ω : V) := by simp [c,Fin.forall_fin_succ,hi,hj,hk]
  let φ : Semiformula ℒₛₑₜ (Fin 3) 3 := “#2 = #1 → #1 = #0 → #2 = #0”
  have hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c (∀⁰* φ)} : V) := quoted_axiom hAx
  have hInst := InternalSetTaitProvable.allClosure_elim_quote c hc φ
    (![(&2 : Semiterm ℒₛₑₜ (Fin 3) 0),&1,&0]) hSeed
  have hCode : SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode c (φ ⇜ ![(&2 : Semiterm ℒₛₑₜ (Fin 3) 0),&1,&0]) =
      internalSetImp (internalSetRel (0 : V) (internalSetFvar i) (internalSetFvar j))
        (internalSetImp (internalSetRel (0 : V) (internalSetFvar j) (internalSetFvar k))
          (internalSetRel (0 : V) (internalSetFvar i) (internalSetFvar k))) := by
    change SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode c
        ((“&0 = &1” : Semiformula ℒₛₑₜ (Fin 3) 0) ➝
          ((“&1 = &2” : Semiformula ℒₛₑₜ (Fin 3) 0) ➝ (“&0 = &2” : Semiformula ℒₛₑₜ (Fin 3) 0))) = _
    rw [← internalSetImp_quoteFormula,← internalSetImp_quoteFormula]
    rfl
  exact hCode ▸ hInst

/-- Native symmetry as a proof rule, not semantic equality of values. -/
theorem InternalSetTaitProvable.eq_symm {T t u : V}
    (h : InternalSetTaitProvable T ({internalSetRel (0 : V) t u} : V))
    (hAx : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T) :
    InternalSetTaitProvable T ({internalSetRel (0 : V) u t} : V) := by
  have hForm := isInternalSetSequent_singleton_iff.mp h.sequent
  obtain ⟨_,_,ht,hu⟩ := isInternalSetFormula_rel_iff.mp hForm
  exact (internalSetTaitProvable_eq_symm_instance hAx ht hu).modusPonens h

/-- Native transitivity combines actual derivations by modus ponens. -/
theorem InternalSetTaitProvable.eq_trans {T t u v : V}
    (h : InternalSetTaitProvable T ({internalSetRel (0 : V) t u} : V))
    (h' : InternalSetTaitProvable T ({internalSetRel (0 : V) u v} : V))
    (hAx : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.trans ℒₛₑₜ) ∈ T) :
    InternalSetTaitProvable T ({internalSetRel (0 : V) t v} : V) := by
  obtain ⟨_,_,ht,hu⟩ := isInternalSetFormula_rel_iff.mp
    (isInternalSetSequent_singleton_iff.mp h.sequent)
  obtain ⟨_,_,_,hv⟩ := isInternalSetFormula_rel_iff.mp
    (isInternalSetSequent_singleton_iff.mp h'.sequent)
  exact ((internalSetTaitProvable_eq_trans_instance hAx ht hu hv).modusPonens h).modusPonens h'

/-- A literal relation-extensionality instance. The trailing verum in
the fixed two-term equality conjunction is preserved exactly. -/
theorem internalSetTaitProvable_rel_congr_instance (r : Language.Set.Rel 2)
    {T t u v w : V}
    (hAx : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hu : IsInternalSetTerm (ω : V) (0 : V) u)
    (hv : IsInternalSetTerm (ω : V) (0 : V) v)
    (hw : IsInternalSetTerm (ω : V) (0 : V) w) :
    InternalSetTaitProvable T ({internalSetImp
      (internalSetAnd (internalSetRel (0 : V) t u)
        (internalSetAnd (internalSetRel (0 : V) v w) internalSetVerum))
      (internalSetImp (internalSetRel (SetSyntaxQuotation.setRelCode 2 r) t v)
        (internalSetRel (SetSyntaxQuotation.setRelCode 2 r) u w))} : V) := by
  obtain ⟨i,hi,rfl⟩ := ht.exists_fvar_of_zero
  obtain ⟨j,hj,rfl⟩ := hu.exists_fvar_of_zero
  obtain ⟨k,hk,rfl⟩ := hv.exists_fvar_of_zero
  obtain ⟨l,hl,rfl⟩ := hw.exists_fvar_of_zero
  let c : Fin 4 → V := ![i,j,k,l]
  have hc : ∀ x, c x ∈ (ω : V) := by simp [c,Fin.forall_fin_succ,hi,hj,hk,hl]
  let φ : Semiformula ℒₛₑₜ (Fin 4) 4 :=
    (Matrix.conj fun a : Fin 2 ↦
      (“#(a.addCast 2) = #(a.addNat 2)” : Semiformula ℒₛₑₜ (Fin 4) 4)) ➝
      Semiformula.rel r ![#0,#1] ➝ Semiformula.rel r ![#2,#3]
  have hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c (∀⁰* φ)} : V) := quoted_axiom hAx
  have hInst := InternalSetTaitProvable.allClosure_elim_quote c hc φ
    (![(&0 : Semiterm ℒₛₑₜ (Fin 4) 0),&2,&1,&3]) hSeed
  have hCode : SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode c (φ ⇜ ![(&0 : Semiterm ℒₛₑₜ (Fin 4) 0),&2,&1,&3]) =
      internalSetImp
        (internalSetAnd (internalSetRel (0 : V) (internalSetFvar i) (internalSetFvar j))
          (internalSetAnd (internalSetRel (0 : V) (internalSetFvar k) (internalSetFvar l)) internalSetVerum))
        (internalSetImp (internalSetRel (SetSyntaxQuotation.setRelCode 2 r) (internalSetFvar i) (internalSetFvar k))
          (internalSetRel (SetSyntaxQuotation.setRelCode 2 r) (internalSetFvar j) (internalSetFvar l))) := by
    change SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode c
        (((“&0 = &1” : Semiformula ℒₛₑₜ (Fin 4) 0) ⋏
          ((“&2 = &3” : Semiformula ℒₛₑₜ (Fin 4) 0) ⋏ ⊤)) ➝
            (Semiformula.rel r ![&0,&2] ➝ Semiformula.rel r ![&1,&3])) = _
    rw [← internalSetImp_quoteFormula,← internalSetImp_quoteFormula]
    rfl
  exact hCode ▸ hInst

/-- Atomic congruence for either equality or membership, with arbitrary
valid native terms supplied by the equality premise derivations. -/
theorem InternalSetTaitProvable.rel_congr (r : Language.Set.Rel 2) {T t u v w : V}
    (h : InternalSetTaitProvable T ({internalSetRel (0 : V) t u} : V))
    (h' : InternalSetTaitProvable T ({internalSetRel (0 : V) v w} : V))
    (hAtom : InternalSetTaitProvable T ({internalSetRel (SetSyntaxQuotation.setRelCode 2 r) t v} : V))
    (hAx : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T ({internalSetRel (SetSyntaxQuotation.setRelCode 2 r) u w} : V) := by
  obtain ⟨_,_,ht,hu⟩ := isInternalSetFormula_rel_iff.mp
    (isInternalSetSequent_singleton_iff.mp h.sequent)
  obtain ⟨_,_,hv,hw⟩ := isInternalSetFormula_rel_iff.mp
    (isInternalSetSequent_singleton_iff.mp h'.sequent)
  have hTop : InternalSetTaitProvable T ({internalSetVerum} : V) :=
    internalSetTaitProvable_verum
      (isInternalSetSequent_singleton_iff.mpr (isInternalSetFormula_verum_iff.mpr zero_mem_ω)) (by simp)
  exact ((internalSetTaitProvable_rel_congr_instance r hAx ht hu hv hw).modusPonens
    (h.and_intro (h'.and_intro hTop))).modusPonens hAtom

theorem InternalSetTaitProvable.eq_congr {T t u v w : V}
    (h : InternalSetTaitProvable T ({internalSetRel (0 : V) t u} : V))
    (h' : InternalSetTaitProvable T ({internalSetRel (0 : V) v w} : V))
    (hEq : InternalSetTaitProvable T ({internalSetRel (0 : V) t v} : V))
    (hAx : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt Language.Set.Rel.eq) ∈ T) :
    InternalSetTaitProvable T ({internalSetRel (0 : V) u w} : V) :=
  h.rel_congr Language.Set.Rel.eq h' hEq hAx

theorem InternalSetTaitProvable.mem_congr {T t u v w : V}
    (h : InternalSetTaitProvable T ({internalSetRel (0 : V) t u} : V))
    (h' : InternalSetTaitProvable T ({internalSetRel (0 : V) v w} : V))
    (hMem : InternalSetTaitProvable T ({internalSetRel (1 : V) t v} : V))
    (hAx : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt Language.Set.Rel.mem) ∈ T) :
    InternalSetTaitProvable T ({internalSetRel (1 : V) u w} : V) :=
  h.rel_congr Language.Set.Rel.mem h' hMem hAx

theorem InternalSetZFProvable.eq_symm {t u : V}
    (h : InternalSetZFProvable (internalSetRel (0 : V) t u)) :
    InternalSetZFProvable (internalSetRel (0 : V) u t) :=
  InternalSetTaitProvable.eq_symm h (quoteSetSentence_mem_internalSetZFAxioms
    (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.symm))

theorem InternalSetZFProvable.eq_trans {t u v : V}
    (h : InternalSetZFProvable (internalSetRel (0 : V) t u))
    (h' : InternalSetZFProvable (internalSetRel (0 : V) u v)) :
    InternalSetZFProvable (internalSetRel (0 : V) t v) :=
  InternalSetTaitProvable.eq_trans h h' (quoteSetSentence_mem_internalSetZFAxioms
    (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.trans))

theorem InternalSetZFProvable.eq_congr {t u v w : V}
    (h : InternalSetZFProvable (internalSetRel (0 : V) t u))
    (h' : InternalSetZFProvable (internalSetRel (0 : V) v w))
    (hEq : InternalSetZFProvable (internalSetRel (0 : V) t v)) :
    InternalSetZFProvable (internalSetRel (0 : V) u w) :=
  InternalSetTaitProvable.eq_congr h h' hEq (quoteSetSentence_mem_internalSetZFAxioms
    (ZermeloFraenkel.axiom_of_equality _
      (Theory.eqAxiom.relExt (L := ℒₛₑₜ) Language.Set.Rel.eq)))

theorem InternalSetZFProvable.mem_congr {t u v w : V}
    (h : InternalSetZFProvable (internalSetRel (0 : V) t u))
    (h' : InternalSetZFProvable (internalSetRel (0 : V) v w))
    (hMem : InternalSetZFProvable (internalSetRel (1 : V) t v)) :
    InternalSetZFProvable (internalSetRel (1 : V) u w) :=
  InternalSetTaitProvable.mem_congr h h' hMem (quoteSetSentence_mem_internalSetZFAxioms
    (ZermeloFraenkel.axiom_of_equality _
      (Theory.eqAxiom.relExt (L := ℒₛₑₜ) Language.Set.Rel.mem)))
end LO.FirstOrder.SetTheory
