module

public import Foundation.FirstOrder.SetTheory.InternalSetHFMembersName
public import Foundation.FirstOrder.SetTheory.InternalSetInsertNameElimination
public import Foundation.FirstOrder.SetTheory.InternalSetInsertMembershipCases
public import Foundation.FirstOrder.SetTheory.InternalSetEmptyMembership
public import Foundation.FirstOrder.SetTheory.InternalSetNameRelations

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Actual native coverage of all members of a named set by a unary
predicate. The two guards are the set's name and actual membership;
the conclusion is a predicate instance, not a semantic assertion. -/
def InternalSetNameMembershipCoverage (T a p : V) : Prop :=
  ∀ w z, IsInternalSetTerm (ω : V) (0 : V) w →
    IsInternalSetTerm (ω : V) (0 : V) z →
      InternalSetTaitProvable T
        (insert (internalSetNeg (internalSetSyntacticSubst z a))
          (insert (internalSetNeg (internalSetRel (1 : V) w z))
            ({internalSetSyntacticSubst w p} : V)))

instance InternalSetNameMembershipCoverage.definable :
    ℒₛₑₜ-relation₃[V] InternalSetNameMembershipCoverage := by
  unfold InternalSetNameMembershipCoverage
  definability

theorem InternalSetNameMembershipCoverage.mono {T U a p : V}
    (h : InternalSetNameMembershipCoverage T a p) (hTU : T ⊆ U) :
    InternalSetNameMembershipCoverage U a p := by
  intro w z hw hz
  exact (h w z hw hz).mono hTU

theorem InternalSetNameMembershipCoverage.context {T a p w z Γ : V}
    (h : InternalSetNameMembershipCoverage T a p)
    (hw : IsInternalSetTerm (ω : V) (0 : V) w)
    (hz : IsInternalSetTerm (ω : V) (0 : V) z) (hΓ : IsInternalSetSequent Γ) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst z a))
        (insert (internalSetNeg (internalSetRel (1 : V) w z))
          (insert (internalSetSyntacticSubst w p) Γ))) :=
  (h w z hw hz).signed_binary_context hΓ

theorem InternalSetNameMembershipCoverage.of_instances {T a p w z Γ : V}
    (h : InternalSetNameMembershipCoverage T a p)
    (hw : IsInternalSetTerm (ω : V) (0 : V) w)
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hName : InternalSetTaitProvable T (insert (internalSetSyntacticSubst z a) Γ))
    (hMem : InternalSetTaitProvable T (insert (internalSetRel (1 : V) w z) Γ)) :
    InternalSetTaitProvable T (insert (internalSetSyntacticSubst w p) Γ) :=
  (h w z hw hz).signed_binary_of_instances hName hMem

/-- Turn a uniform actual contextual rule into a signed coverage sequent.
Explicit grammar makes its two identity premises meaningful. -/
theorem InternalSetNameMembershipCoverage.of_context_rule {T a p : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hRule : ∀ w z Γ, IsInternalSetTerm (ω : V) (0 : V) w →
      IsInternalSetTerm (ω : V) (0 : V) z →
      InternalSetTaitProvable T (insert (internalSetSyntacticSubst z a) Γ) →
      InternalSetTaitProvable T (insert (internalSetRel (1 : V) w z) Γ) →
      InternalSetTaitProvable T (insert (internalSetSyntacticSubst w p) Γ)) :
    InternalSetNameMembershipCoverage T a p := by
  intro w z hw hz
  let A : V := internalSetSyntacticSubst z a
  let M : V := internalSetRel (1 : V) w z
  let P : V := internalSetSyntacticSubst w p
  let Γ : V := insert (internalSetNeg A) (insert (internalSetNeg M) ({P} : V))
  have hA := (ha.mono_free (empty_subset (ω : V))).syntacticSubst hz
  have hM : IsInternalSetOpenFormula M :=
    isInternalSetFormula_rel_iff.mpr ⟨zero_mem_ω,by simp,hw,hz⟩
  have hP := (hp.mono_free (empty_subset (ω : V))).syntacticSubst hw
  have hΓ : IsInternalSetSequent Γ :=
    ((isInternalSetSequent_singleton_iff.mpr hP).insert hM.neg).insert hA.neg
  have hApos : InternalSetTaitProvable T (insert A Γ) :=
    internalSetTaitProvable_closed (p := A) (hΓ.insert hA) (by simp) (by simp [Γ])
  have hMpos : InternalSetTaitProvable T (insert M Γ) :=
    internalSetTaitProvable_closed (p := M) (hΓ.insert hM) (by simp) (by simp [Γ])
  exact (hRule w z Γ hw hz hApos hMpos).weaken hΓ (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · simp
    · exact hq)

theorem InternalSetNameMembershipCoverage.emptyName {T p : V}
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setEmptyMembershipSentence} : V)) :
    InternalSetNameMembershipCoverage T internalSetEmptyName p := by
  apply InternalSetNameMembershipCoverage.of_context_rule internalSetEmptyName_formula hp
  intro w z Γ hw hz hEmpty hMem
  have hΓ : IsInternalSetSequent Γ := hMem.sequent.subset (by intro q hq; simp [hq])
  have hM : IsInternalSetOpenFormula (internalSetRel (1 : V) w z) :=
    isInternalSetFormula_rel_iff.mpr ⟨zero_mem_ω,by simp,hw,hz⟩
  have hNot : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetRel (1 : V) w z)) Γ) := by
    simpa only [internalSetNeg_rel] using
      InternalSetTaitProvable.empty_not_mem_context hSeed hw hz hEmpty
  exact (hMem.cut hNot hΓ hM).weaken
    (hΓ.insert ((hp.mono_free (empty_subset _)).syntacticSubst hw))
    (by intro q hq; simp [hq])

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem fresh_term (n : ℕ) :
    IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar (n : V)) :=
  isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,ofNat_mem_ω n⟩

private theorem shift_instance_twice {p w : V}
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hw : IsInternalSetTerm (ω : V) (0 : V) w) :
    internalSetSyntacticShift (internalSetSyntacticShift (internalSetSyntacticSubst w p)) =
      internalSetSyntacticSubst
        (internalSetTermFreeShift (internalSetTermFreeShift w)) p := by
  rw [internalSetSyntacticShift_subst_of_closed hp hw,
    internalSetSyntacticShift_subst_of_closed hp hw.termFreeShift]

private theorem weaken_insert {T Γ Δ P : V}
    (h : InternalSetTaitProvable T (insert P Γ))
    (hΔ : IsInternalSetSequent Δ) (hIncl : Γ ⊆ Δ) :
    InternalSetTaitProvable T (insert P Δ) :=
  h.weaken (hΔ.insert (h.sequent.2 P (by simp))) (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · simp
    · exact mem_insert.mpr (.inr (hIncl q hq)))

private theorem drop_present {T Γ P : V}
    (h : InternalSetTaitProvable T (insert P Γ))
    (hΓ : IsInternalSetSequent Γ) (hP : P ∈ Γ) : InternalSetTaitProvable T Γ :=
  h.weaken hΓ (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact hP
    · exact hq)

/-- Insertion adds the head name as one more disjunct covering members.
Only the bounding-set name is opened; the closed output predicate and
the entire old context undergo the exact same two free shifts. -/
theorem InternalSetNameMembershipCoverage.insertName {T a b p : V}
    (hTail : InternalSetNameMembershipCoverage T b p)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setInsertMembershipSentence} : V))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetNameMembershipCoverage T (internalSetInsertName a b) (internalSetOr a p) := by
  have hOr := isInternalSetFormula_or_iff.mpr ⟨ha,hp⟩
  apply InternalSetNameMembershipCoverage.of_context_rule (ha.insertName hb) hOr
  intro w z Γ hw hz hInsert hMem
  apply hInsert.insertName_elim_into ha hb hz
    ((hOr.mono_free (empty_subset _)).syntacticSubst hw) hRefl
  intro Δ hΔ hOld hA hB hI
  let w₂ : V := internalSetTermFreeShift (internalSetTermFreeShift w)
  let z₂ : V := internalSetTermFreeShift (internalSetTermFreeShift z)
  let A : V := internalSetSyntacticSubst w₂ a
  let P : V := internalSetSyntacticSubst w₂ p
  let O : V := internalSetOr A P
  let Θ : V := insert O Δ
  have hw₂ : IsInternalSetTerm (ω : V) (0 : V) w₂ := hw.termFreeShift.termFreeShift
  have hz₂ : IsInternalSetTerm (ω : V) (0 : V) z₂ := hz.termFreeShift.termFreeShift
  have hAf : IsInternalSetOpenFormula A := (ha.mono_free (empty_subset _)).syntacticSubst hw₂
  have hPf : IsInternalSetOpenFormula P := (hp.mono_free (empty_subset _)).syntacticSubst hw₂
  have hOf : IsInternalSetOpenFormula O := isInternalSetFormula_or_iff.mpr ⟨hAf,hPf⟩
  have hΘ : IsInternalSetSequent Θ := hΔ.insert hOf
  have hΔΘ : Δ ⊆ Θ := by intro q hq; simp [Θ,hq]
  have hMemShift := hMem.shift.shift
  rw [internalSetShiftSequent_insert,internalSetShiftSequent_insert,
    internalSetSyntacticShift_rel,internalSetSyntacticShift_rel] at hMemShift
  have hM : InternalSetTaitProvable T (insert (internalSetRel (1 : V) w₂ z₂) Δ) :=
    weaken_insert hMemShift hΔ hOld
  have hIΘ := weaken_insert hI hΘ hΔΘ
  have hMΘ := weaken_insert hM hΘ hΔΘ
  have hEq : IsInternalSetOpenFormula
      (internalSetRel (0 : V) w₂ (internalSetFvar (1 : V))) :=
    isInternalSetFormula_rel_iff.mpr ⟨zero_mem_ω,by simp,hw₂,fresh_term 1⟩
  have hOldMem : IsInternalSetOpenFormula
      (internalSetRel (1 : V) w₂ (internalSetFvar (0 : V))) :=
    isInternalSetFormula_rel_iff.mpr ⟨zero_mem_ω,by simp,hw₂,fresh_term 0⟩
  have hEqCase : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetRel (0 : V) w₂ (internalSetFvar (1 : V)))) Θ) := by
    let K : V := insert (internalSetNeg
      (internalSetRel (0 : V) w₂ (internalSetFvar (1 : V)))) Θ
    have hK : IsInternalSetSequent K := hΘ.insert hEq.neg
    have hIncl : Δ ⊆ K := by intro q hq; simp [K,Θ,hq]
    have hHead := weaken_insert hA hK hIncl
    have hEqPos : InternalSetTaitProvable T
        (insert (internalSetRel (0 : V) w₂ (internalSetFvar (1 : V))) K) :=
      internalSetTaitProvable_closed
        (p := internalSetRel (0 : V) w₂ (internalSetFvar (1 : V)))
        (hK.insert hEq) (by simp) (by simp [K])
    have hReverse := hEqPos.eq_symm_context hSymm
    have hSubst := internalSetTaitProvable_eq_substitution_imp hRefl hSymm hRel
      (ha.mono_free (empty_subset _)) (fresh_term 1) hw₂
    have hSubstK := hSubst.weaken
      (hK.insert (isInternalSetSequent_singleton_iff.mp hSubst.sequent)) (by simp)
    have hAt : InternalSetTaitProvable T (insert A K) :=
      (hSubstK.modusPonens_context hReverse).modusPonens_context hHead
    have hOut : InternalSetTaitProvable T (insert O K) := hAt.or_intro_left_context hPf
    exact drop_present hOut hK (by simp [Θ])
  have hTailCase : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetRel (1 : V) w₂ (internalSetFvar (0 : V)))) Θ) := by
    let K : V := insert (internalSetNeg
      (internalSetRel (1 : V) w₂ (internalSetFvar (0 : V)))) Θ
    have hK : IsInternalSetSequent K := hΘ.insert hOldMem.neg
    have hIncl : Δ ⊆ K := by intro q hq; simp [K,Θ,hq]
    have hBpos := weaken_insert hB hK hIncl
    have hMemPos : InternalSetTaitProvable T
        (insert (internalSetRel (1 : V) w₂ (internalSetFvar (0 : V))) K) :=
      internalSetTaitProvable_closed
        (p := internalSetRel (1 : V) w₂ (internalSetFvar (0 : V)))
        (hK.insert hOldMem) (by simp) (by simp [K])
    have hPt := hTail.of_instances hw₂ (fresh_term 0) hBpos hMemPos
    have hOut : InternalSetTaitProvable T (insert O K) := hPt.or_intro_right_context hAf
    exact drop_present hOut hK (by simp [Θ])
  have hResult : InternalSetTaitProvable T Θ :=
    InternalSetTaitProvable.insert_mem_cases_elim hSeed hw₂ hz₂
      (fresh_term 1) (fresh_term 0) hIΘ hMΘ hEqCase hTailCase
  rw [shift_instance_twice hOr hw]
  simpa only [internalSetSyntacticSubst,internalSetSubst,internalSetSubstAt_or zero_mem_ω]
    using hResult

/-- Every raw HF presentation has actual native membership exhaustion.
The native rank induction reduces only the raw tail; no enumeration by
external finite syntax and no body-parameter reassignment is involved. -/
theorem internalSetZF_hfMembersCoverage (c : V) :
    InternalSetNameMembershipCoverage (internalSetZFAxioms : V)
      (internalSetHFName c) (internalSetHFMembersName c) := by
  have hAll : ∀ c : V, True → InternalSetNameMembershipCoverage (internalSetZFAxioms : V)
      (internalSetHFName c) (internalSetHFMembersName c) := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun c ↦ InternalSetNameMembershipCoverage (internalSetZFAxioms : V)
        (internalSetHFName c) (internalSetHFMembersName c)) (by definability)
    intro c _ ih
    by_cases hc : IsKPair c
    · obtain ⟨x,y,rfl⟩ := hc
      rw [internalSetHFName_kpair,internalSetHFMembersName_kpair]
      exact (ih y trivial (rank_lt_kpair_right x y)).insertName
        (internalSetHFName_formula x) (internalSetHFName_formula y)
        (internalSetHFMembersName_formula y) internalSetZFProvable_insertMembershipSentence
        (quoteSetSentence_mem_internalSetZFAxioms
          (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.refl))
        (quoteSetSentence_mem_internalSetZFAxioms
          (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.symm))
        (fun r ↦ quoteSetSentence_mem_internalSetZFAxioms
          (ZermeloFraenkel.axiom_of_equality _ (Theory.eqAxiom.relExt (L := ℒₛₑₜ) r)))
    · rw [internalSetHFName_of_not_pair hc,internalSetHFMembersName_of_not_pair hc]
      exact InternalSetNameMembershipCoverage.emptyName
        (isInternalSetFormula_falsum_iff.mpr (ofNat_mem_ω 1))
        internalSetZFProvable_emptyMembershipSentence
  exact hAll c trivial

theorem internalSetZFTaitProvable_hfMembers_of_mem {c w z Γ : V}
    (hw : IsInternalSetTerm (ω : V) (0 : V) w)
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hName : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSyntacticSubst z (internalSetHFName c)) Γ))
    (hMem : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetRel (1 : V) w z) Γ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSyntacticSubst w (internalSetHFMembersName c)) Γ) :=
  (internalSetZF_hfMembersCoverage c).of_instances hw hz hName hMem

theorem internalSetHFMembersCoverage_of_zf_subset {T : V}
    (hT : (internalSetZFAxioms : V) ⊆ T) (c : V) :
    InternalSetNameMembershipCoverage T (internalSetHFName c) (internalSetHFMembersName c) :=
  (internalSetZF_hfMembersCoverage c).mono hT

end LO.FirstOrder.SetTheory

