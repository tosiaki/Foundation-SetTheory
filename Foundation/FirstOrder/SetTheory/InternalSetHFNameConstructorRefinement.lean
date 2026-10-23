module

public import Foundation.FirstOrder.SetTheory.InternalSetNamedApplicationTransport
public import Foundation.FirstOrder.SetTheory.InternalSetHFBoundedInstances
public import Foundation.FirstOrder.SetTheory.InternalSetSuccGraphCompatibility
public import Foundation.FirstOrder.SetTheory.InternalSetPairNameIntroduction
public import Foundation.FirstOrder.SetTheory.InternalSetPairGraphCompatibility

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem fresh_term :
    IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar (0 : V)) :=
  isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩

private theorem shift_name_instance {T a t Γ Δ : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (h : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t a) Γ))
    (hΔ : IsInternalSetSequent Δ) (hIncl : internalSetShiftSequent Γ ⊆ Δ) :
    InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst (internalSetTermFreeShift t) a) Δ) := by
  have hs := h.shift
  rw [internalSetShiftSequent_insert,internalSetSyntacticShift_subst_of_closed ha ht] at hs
  have hA := (ha.mono_free (empty_subset (ω : V))).syntacticSubst ht.termFreeShift
  exact hs.weaken (hΔ.insert hA) (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · simp
    · exact mem_insert.mpr (.inr (hIncl q hq)))

private theorem name_identity {T a t Γ : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) (hΓ : IsInternalSetSequent Γ)
    (hNeg : internalSetNeg (internalSetSyntacticSubst t a) ∈ Γ) :
    InternalSetTaitProvable T (insert (internalSetSyntacticSubst t a) Γ) :=
  internalSetTaitProvable_closed (p := internalSetSyntacticSubst t a)
    (hΓ.insert ((ha.mono_free (empty_subset _)).syntacticSubst ht))
    (by simp) (mem_insert.mpr (.inr hNeg))

/-- A decoded empty presentation refines the literal empty name by an
actual equality diagram and actual target-name witness. -/
theorem internalSetZFNameImp_hfName_empty {c : V}
    (hc : internalSetHFDecode c = ∅) :
    InternalSetNameImp (internalSetZFAxioms : V)
      (internalSetHFName c) (internalSetEmptyName : V) := by
  have hEq := internalSetZFNameRel_hfName_eq
    (c := c) (d := (∅ : V)) (by simpa only [internalSetHFDecode_empty] using hc)
  have h := InternalSetNameImp.of_eq hEq (internalSetHFName_formula c)
    (internalSetHFName_formula (∅ : V)) (internalSetZFProvable_hfName_exists (∅ : V))
    (quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.refl))
    (quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.symm))
    (fun r ↦ quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ (Theory.eqAxiom.relExt (L := ℒₛₑₜ) r)))
  simpa only [internalSetHFName_empty] using h

/-- Positive successor-name refinement. A real HF child witness is
opened, the genuinely bounded successor graph is compiled at the two
actual HF-name instances, and the literal successor constructor is
introduced. The semantic equality is never used as a native term. -/
theorem internalSetZFNameImp_hfName_succName {c d a : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hDecode : internalSetHFDecode c = succ (internalSetHFDecode d))
    (hChild : InternalSetNameImp (internalSetZFAxioms : V) (internalSetHFName d) a) :
    InternalSetNameImp (internalSetZFAxioms : V)
      (internalSetHFName c) (internalSetSuccName a) := by
  apply InternalSetNameImp.of_context_rule (internalSetHFName_formula c) ha.succName
  intro t Γ ht hSource
  let R : V := internalSetSyntacticSubst t (internalSetSuccName a)
  let Θ : V := insert R Γ
  let D : V := internalSetSyntacticSubst (internalSetFvar (0 : V)) (internalSetHFName d)
  let Δ : V := insert (internalSetNeg D) (internalSetShiftSequent Θ)
  have hΓ : IsInternalSetSequent Γ := hSource.sequent.subset (by intro q hq; simp [hq])
  have hR : IsInternalSetOpenFormula R :=
    (ha.succName.mono_free (empty_subset (ω : V))).syntacticSubst ht
  have hΘ : IsInternalSetSequent Θ := hΓ.insert hR
  apply InternalSetTaitProvable.exists_name_elim_context
    (internalSetZFProvable_hfName_exists d) (internalSetHFName_formula d) hΘ
  change InternalSetTaitProvable (internalSetZFAxioms : V) Δ
  have hDf : IsInternalSetOpenFormula D :=
    ((internalSetHFName_formula d).mono_free (empty_subset _)).syntacticSubst fresh_term
  have hΔ : IsInternalSetSequent Δ := hΘ.shift.insert hDf.neg
  have hDpos : InternalSetTaitProvable (internalSetZFAxioms : V) (insert D Δ) :=
    name_identity (internalSetHFName_formula d) fresh_term hΔ (by simp [Δ,D])
  have hIncl : internalSetShiftSequent Γ ⊆ Δ := by
    have hΓΘ : Γ ⊆ Θ := by intro q hq; simp [Θ,hq]
    intro q hq
    exact mem_insert.mpr (.inr (internalSetShiftSequent_mono hΓΘ q hq))
  have hCpos := shift_name_instance (internalSetHFName_formula c) ht hSource hΔ hIncl
  have hBounded : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetBoundedSuccGraph (internalSetTermFreeShift t)
        (internalSetFvar (0 : V))) Δ) := by
    apply internalSetZFProvable_hf_membershipBounded_instances
      boundedSuccessor_membershipBounded ![c,d]
      ![internalSetTermFreeShift t,internalSetFvar (0 : V)]
    · simp only [boundedSuccessor,eval_boundedInsertGraph_iff]
      change internalSetHFDecode c = insert (internalSetHFDecode d) (internalSetHFDecode d)
      exact hDecode
    · intro j
      exact Fin.cases ht.termFreeShift (fun k ↦
        Fin.cases fresh_term (fun l ↦ Fin.elim0 l) k) j
    · exact hΔ
    · intro j
      exact Fin.cases hCpos (fun k ↦
        Fin.cases hDpos (fun l ↦ Fin.elim0 l) k) j
  have hGraph := internalSetZFTaitProvable_succGraph_of_bounded ht.termFreeShift fresh_term hBounded
  have hOut := internalSetZFTaitProvable_succName_intro ha fresh_term ht.termFreeShift
    (hChild.of_instance fresh_term hDpos) hGraph
  have hPresent : internalSetSyntacticSubst (internalSetTermFreeShift t)
      (internalSetSuccName a) ∈ Δ := by
    have hh : internalSetSyntacticShift R ∈ internalSetShiftSequent Θ :=
      mem_internalSetShiftSequent.mpr ⟨R,by simp [Θ],rfl⟩
    rw [internalSetSyntacticShift_subst_of_closed ha.succName ht] at hh
    exact mem_insert.mpr (.inr hh)
  exact hOut.weaken hΔ (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact hPresent
    · exact hq)

/-- Positive pair-name refinement opens two real HF witnesses and
uses the bounded ordered-pair graph only through its actual literal
compatibility proof. Both old source and target contexts are shifted
twice; the two child presentations need not be different. -/
theorem internalSetZFNameImp_hfName_pairName {c d e a b : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hDecode : internalSetHFDecode c = ⟨internalSetHFDecode d,internalSetHFDecode e⟩ₖ)
    (hD : InternalSetNameImp (internalSetZFAxioms : V) (internalSetHFName d) a)
    (hE : InternalSetNameImp (internalSetZFAxioms : V) (internalSetHFName e) b) :
    InternalSetNameImp (internalSetZFAxioms : V)
      (internalSetHFName c) (internalSetPairName a b) := by
  apply InternalSetNameImp.of_context_rule (internalSetHFName_formula c) (ha.pairName hb)
  intro t Γ ht hSource
  let R : V := internalSetSyntacticSubst t (internalSetPairName a b)
  let Θ : V := insert R Γ
  let D : V := internalSetSyntacticSubst (internalSetFvar (0 : V)) (internalSetHFName d)
  let Δ₁ : V := insert (internalSetNeg D) (internalSetShiftSequent Θ)
  let E : V := internalSetSyntacticSubst (internalSetFvar (0 : V)) (internalSetHFName e)
  let Δ₂ : V := insert (internalSetNeg E) (internalSetShiftSequent Δ₁)
  have hΓ : IsInternalSetSequent Γ := hSource.sequent.subset (by intro q hq; simp [hq])
  have hR : IsInternalSetOpenFormula R :=
    ((ha.pairName hb).mono_free (empty_subset (ω : V))).syntacticSubst ht
  have hΘ : IsInternalSetSequent Θ := hΓ.insert hR
  apply InternalSetTaitProvable.exists_name_elim_context
    (internalSetZFProvable_hfName_exists d) (internalSetHFName_formula d) hΘ
  change InternalSetTaitProvable (internalSetZFAxioms : V) Δ₁
  have hDf : IsInternalSetOpenFormula D :=
    ((internalSetHFName_formula d).mono_free (empty_subset _)).syntacticSubst fresh_term
  have hΔ₁ : IsInternalSetSequent Δ₁ := hΘ.shift.insert hDf.neg
  have hDpos₁ : InternalSetTaitProvable (internalSetZFAxioms : V) (insert D Δ₁) :=
    name_identity (internalSetHFName_formula d) fresh_term hΔ₁ (by simp [Δ₁,D])
  have hIncl₁ : internalSetShiftSequent Γ ⊆ Δ₁ := by
    have hΓΘ : Γ ⊆ Θ := by intro q hq; simp [Θ,hq]
    intro q hq
    exact mem_insert.mpr (.inr (internalSetShiftSequent_mono hΓΘ q hq))
  have hCpos₁ := shift_name_instance (internalSetHFName_formula c) ht hSource hΔ₁ hIncl₁
  apply InternalSetTaitProvable.exists_name_elim_context
    (internalSetZFProvable_hfName_exists e) (internalSetHFName_formula e) hΔ₁
  change InternalSetTaitProvable (internalSetZFAxioms : V) Δ₂
  have hEf : IsInternalSetOpenFormula E :=
    ((internalSetHFName_formula e).mono_free (empty_subset _)).syntacticSubst fresh_term
  have hΔ₂ : IsInternalSetSequent Δ₂ := hΔ₁.shift.insert hEf.neg
  have hIncl₂ : internalSetShiftSequent Δ₁ ⊆ Δ₂ := by
    intro q hq
    exact mem_insert.mpr (.inr hq)
  have hEpos : InternalSetTaitProvable (internalSetZFAxioms : V) (insert E Δ₂) :=
    name_identity (internalSetHFName_formula e) fresh_term hΔ₂ (by simp [Δ₂,E])
  have hDpos := shift_name_instance (internalSetHFName_formula d) fresh_term hDpos₁ hΔ₂ hIncl₂
  have hCpos := shift_name_instance (internalSetHFName_formula c) ht.termFreeShift hCpos₁ hΔ₂ hIncl₂
  have hBounded : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSubst (ω : V) 0
        (quoteInternalAssignment (internalSetTerms (ω : V) 0)
          ![internalSetTermFreeShift (internalSetTermFreeShift t),
            internalSetTermFreeShift (internalSetFvar (0 : V)),internalSetFvar (0 : V)])
        internalSetFreeIdentityMap (SetSyntaxQuotation.quoteSetSemisentence boundedKPair)) Δ₂) := by
    apply internalSetZFProvable_hf_membershipBounded_instances boundedKPair_membershipBounded
      ![c,d,e] ![internalSetTermFreeShift (internalSetTermFreeShift t),
        internalSetTermFreeShift (internalSetFvar (0 : V)),internalSetFvar (0 : V)]
    · rw [boundedKPair,eval_boundedKPairGraph_iff]
      exact hDecode
    · intro j
      exact Fin.cases ht.termFreeShift.termFreeShift (fun k ↦
        Fin.cases fresh_term.termFreeShift (fun l ↦
          Fin.cases fresh_term (fun m ↦ Fin.elim0 m) l) k) j
    · exact hΔ₂
    · intro j
      exact Fin.cases hCpos (fun k ↦
        Fin.cases hDpos (fun l ↦
          Fin.cases hEpos (fun m ↦ Fin.elim0 m) l) k) j
  have hGraph := InternalSetTaitProvable.pairGraph_of_bounded
    internalSetZFProvable_boundedPairCompatibility ht.termFreeShift.termFreeShift
    fresh_term.termFreeShift fresh_term hBounded
  have hOut := InternalSetTaitProvable.pairName_intro ha hb ht.termFreeShift.termFreeShift
    fresh_term.termFreeShift fresh_term (hD.of_instance fresh_term.termFreeShift hDpos)
    (hE.of_instance fresh_term hEpos) hGraph
    (quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.refl))
    (quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.symm))
    (fun r ↦ quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ (Theory.eqAxiom.relExt (L := ℒₛₑₜ) r)))
  have hPresent : internalSetSyntacticSubst
      (internalSetTermFreeShift (internalSetTermFreeShift t)) (internalSetPairName a b) ∈ Δ₂ := by
    have hr₁ : internalSetSyntacticShift R ∈ Δ₁ :=
      mem_insert.mpr (.inr (mem_internalSetShiftSequent.mpr ⟨R,by simp [Θ],rfl⟩))
    have hr₂ : internalSetSyntacticShift (internalSetSyntacticShift R) ∈ Δ₂ :=
      mem_insert.mpr (.inr (mem_internalSetShiftSequent.mpr ⟨_,hr₁,rfl⟩))
    change internalSetSyntacticShift (internalSetSyntacticShift
      (internalSetSyntacticSubst t (internalSetPairName a b))) ∈ Δ₂ at hr₂
    rw [internalSetSyntacticShift_subst_of_closed (ha.pairName hb) ht,
      internalSetSyntacticShift_subst_of_closed (ha.pairName hb) ht.termFreeShift] at hr₂
    exact hr₂
  exact hOut.weaken hΔ₂ (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact hPresent
    · exact hq)

end LO.FirstOrder.SetTheory
