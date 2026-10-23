module

public import Foundation.FirstOrder.SetTheory.InternalSetTaitRuleCertificate

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

private theorem identity_sound {T H Γ W : V}
    (h : V ⊧/![T,H,Γ,W] boundedInternalSetTaitIdentityClause) :
    ∃ p ∈ Γ, internalSetNeg p ∈ Γ := by
  obtain ⟨p,hp,q,hq,hNeg⟩ := (eval_boundedInternalSetTaitIdentityClause_iff ![T,H,Γ,W]).mp h
  exact ⟨p,hp,(boundedInternalSetNegContainerWitness_sound hNeg).2 ▸ hq⟩

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem axiom_sound {T H Γ W : V}
    (h : V ⊧/![T,H,Γ,W] (boundedInternalSetTaitAxiomClause boundedInternalSetTaitAxiomMembership)) :
    ∃ p ∈ Γ, p ∈ T := by
  obtain ⟨p,hp,hAx⟩ := (eval_boundedInternalSetTaitAxiomClause_iff boundedInternalSetTaitAxiomMembership ![T,H,Γ,W]).mp h
  exact ⟨p,hp,(eval_boundedInternalSetTaitAxiomMembership_iff ![T,p,W]).mp hAx⟩

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem verum_sound {T H Γ W : V}
    (h : V ⊧/![T,H,Γ,W] boundedInternalSetTaitVerumClause) : (internalSetVerum : V) ∈ Γ :=
  (eval_boundedInternalSetTaitVerumClause_iff ![T,H,Γ,W]).mp h

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem and_sound {T H Γ W : V}
    (h : V ⊧/![T,H,Γ,W] boundedInternalSetTaitAndClause) :
    ∃ p q, internalSetAnd p q ∈ Γ ∧ insert p Γ ∈ H ∧ insert q Γ ∈ H := by
  obtain ⟨p,_hp,q,_hq,a,ha,P,hP,Q,hQ,hEq,hPEq,hQEq⟩ :=
    (eval_boundedInternalSetTaitAndClause_iff ![T,H,Γ,W]).mp h
  exact ⟨p,q,hEq ▸ ha,hPEq ▸ hP,hQEq ▸ hQ⟩

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem or_sound {T H Γ W : V}
    (h : V ⊧/![T,H,Γ,W] boundedInternalSetTaitOrClause) :
    ∃ p q, internalSetOr p q ∈ Γ ∧ insert p (insert q Γ) ∈ H := by
  obtain ⟨p,_hp,q,_hq,a,ha,u,_hu,P,hP,hEq,huEq,hPEq⟩ :=
    (eval_boundedInternalSetTaitOrClause_iff ![T,H,Γ,W]).mp h
  exact ⟨p,q,hEq ▸ ha,by simpa only [hPEq,huEq] using hP⟩

private theorem all_sound {T H Γ W : V}
    (h : V ⊧/![T,H,Γ,W] boundedInternalSetTaitAllClause) :
    ∃ p, internalSetAll p ∈ Γ ∧
      insert (internalSetSyntacticFree p) (internalSetShiftSequent Γ) ∈ H := by
  obtain ⟨p,_hp,a,ha,f,_hf,S,_hS,P,hP,hEq,hFree,hShift,hInsert⟩ :=
    (eval_boundedInternalSetTaitAllClause_iff ![T,H,Γ,W]).mp h
  have hFreeEq := (boundedInternalSetSyntacticFreeWitness_sound hFree).2
  have hShiftEq := (boundedInternalSetShiftSequentWitness_sound hShift).2
  exact ⟨p,hEq ▸ ha,by simpa only [hInsert,hFreeEq,hShiftEq] using hP⟩

private theorem exs_sound {T H Γ W : V}
    (h : V ⊧/![T,H,Γ,W] boundedInternalSetTaitExsClause) :
    ∃ p t, internalSetExs p ∈ Γ ∧ IsInternalSetTerm (ω : V) (0 : V) t ∧
      insert (internalSetSyntacticSubst t p) Γ ∈ H := by
  obtain ⟨p,_hp,t,_ht,a,ha,s,_hs,P,hP,hEq,hSubst,hInsert⟩ :=
    (eval_boundedInternalSetTaitExsClause_iff ![T,H,Γ,W]).mp h
  have hSubstSound := boundedInternalSetSyntacticSubstWitness_sound hSubst
  exact ⟨p,t,hEq ▸ ha,hSubstSound.1.2,by simpa only [hInsert,hSubstSound.2] using hP⟩

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem weakening_sound {T H Γ W : V}
    (h : V ⊧/![T,H,Γ,W] boundedInternalSetTaitWeakeningClause) :
    ∃ Δ ∈ H, Δ ⊆ Γ :=
  (eval_boundedInternalSetTaitWeakeningClause_iff ![T,H,Γ,W]).mp h

private theorem shift_sound {T H Γ W : V}
    (h : V ⊧/![T,H,Γ,W] boundedInternalSetTaitShiftClause) :
    ∃ Δ ∈ H, IsInternalSetSequent Δ ∧ Γ = internalSetShiftSequent Δ := by
  obtain ⟨Δ,hΔ,hShift⟩ := (eval_boundedInternalSetTaitShiftClause_iff ![T,H,Γ,W]).mp h
  have hShiftSound := boundedInternalSetShiftSequentWitness_sound hShift
  exact ⟨Δ,hΔ,hShiftSound.1,hShiftSound.2⟩

private theorem cut_sound {T H Γ W : V}
    (h : V ⊧/![T,H,Γ,W] boundedInternalSetTaitCutClause) :
    ∃ p, IsInternalSetOpenFormula p ∧ insert p Γ ∈ H ∧ insert (internalSetNeg p) Γ ∈ H := by
  obtain ⟨p,_hp,n,_hn,P,hP,Q,hQ,hNeg,hPEq,hQEq,hParseP⟩ :=
    (eval_boundedInternalSetTaitCutClause_iff ![T,H,Γ,W]).mp h
  have hPSeq := boundedInternalSetSequentContainerWitness_sound hParseP
  have hpP : p ∈ P := hPEq.symm ▸ mem_insert.mpr (.inl rfl)
  have hNegEq := (boundedInternalSetNegContainerWitness_sound hNeg).2
  exact ⟨p,hPSeq.2 p hpP,hPEq ▸ hP,by simpa only [hQEq,hNegEq] using hQ⟩

/-- Soundness of all ten literal clauses on raw supports. No HF,
finiteness, or global sequent condition is imposed on theory T or H.
Per-clause semantic lemmas keep elaboration compositional. -/
theorem boundedInternalSetTaitRuleWitness_sound {T H Γ W : V}
    (h : V ⊧/![T,H,Γ,W] boundedInternalSetTaitRuleWitness) : IsInternalSetTaitRule T H Γ := by
  obtain ⟨hParse,hRule⟩ := (eval_boundedInternalSetTaitRuleWitness_iff ![T,H,Γ,W]).mp h
  refine ⟨boundedInternalSetSequentContainerWitness_sound hParse,?_⟩
  exact hRule.imp (identity_sound (V := V) (T := T) (H := H) (Γ := Γ) (W := W))
    (Or.imp (axiom_sound (V := V) (T := T) (H := H) (Γ := Γ) (W := W))
      (Or.imp (verum_sound (V := V) (T := T) (H := H) (Γ := Γ) (W := W))
        (Or.imp (and_sound (V := V) (T := T) (H := H) (Γ := Γ) (W := W))
          (Or.imp (or_sound (V := V) (T := T) (H := H) (Γ := Γ) (W := W))
            (Or.imp (all_sound (V := V) (T := T) (H := H) (Γ := Γ) (W := W))
              (Or.imp (exs_sound (V := V) (T := T) (H := H) (Γ := Γ) (W := W))
                (Or.imp (weakening_sound (V := V) (T := T) (H := H) (Γ := Γ) (W := W))
                  (Or.imp (shift_sound (V := V) (T := T) (H := H) (Γ := Γ) (W := W)) (cut_sound (V := V) (T := T) (H := H) (Γ := Γ) (W := W))))))))))

end LO.FirstOrder.SetTheory
