module

public import Foundation.FirstOrder.SetTheory.InternalSetHFWitnessedInstances
public import Foundation.FirstOrder.SetTheory.InternalSetBoundedRankLabel
public import Foundation.FirstOrder.SetTheory.ConstructibleRankTaggedTruth

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- After opening the two existentials the binder order is F,U,x,a,
whereas the published checker has parameter order x,a,U,F. -/
def rankGuardCertificateBody : Semisentence ℒₛₑₜ 4 :=
  boundedRankLabelWitness.subst ![#2,#3,#1,#0]

def rankGuardCertificate : Semisentence ℒₛₑₜ 2 := ∃⁰ (∃⁰ rankGuardCertificateBody)

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem eval_rankGuardCertificateBody (e : Fin 4 → V) :
    V ⊧/e rankGuardCertificateBody ↔ V ⊧/![e 2,e 3,e 1,e 0] boundedRankLabelWitness := by
  rw [rankGuardCertificateBody,Semiformula.eval_substs]
  apply Eq.to_iff
  apply congrArg (fun u ↦ Semiformula.Evalbm V u boundedRankLabelWitness)
  exact Matrix.fun_eq_vec_four

/-- The soundness implication has no HF restriction. The finite bound
is needed by the compiler to *supply* the two HF witnesses. -/
theorem zf_proves_rankGuardCertificate_sound :
    𝗭𝗙 ⊢ ∀⁰* (rankGuardCertificate ➝ rankTaggedBelow) := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  simp [models_iff,rankGuardCertificate,rankTaggedBelow,eval_rankGuardCertificateBody]
  intro e U F h
  exact boundedRankLabelWitness_sound h

/-- A finite true rank bound yields a native ZF proof *at these terms*
in this context. The auxiliary transitive set and the label relation
are introduced and eliminated locally; neither has a name premise. -/
theorem nativeRuleInstance_rankTaggedBelow_of_names
    {x a cx ca b Γ : V} (ha : a ∈ (ω : V)) (hx : rank x ∈ a)
    (hcx : internalSetHFDecode cx = x) (hca : internalSetHFDecode ca = a)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ ((2 : ℕ) : V)) (hΓ : IsInternalSetSequent Γ)
    (hX : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSyntacticSubst (b ‘ (0 : V)) (internalSetHFName cx)) Γ))
    (hA : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSyntacticSubst (b ‘ (1 : V)) (internalSetHFName ca)) Γ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleInstance b rankTaggedBelow) Γ) := by
  obtain ⟨U,hU,F,hF,hEval⟩ := exists_hf_boundedRankLabelWitness ha hx
  have hw : HFWitnessedInstance V rankGuardCertificate ![x,a] :=
    .exs hU (.exs hF (.bounded (boundedRankLabelWitness_bounded.subst _)
      ((eval_rankGuardCertificateBody (F :> U :> ![x,a])).mpr hEval)))
  have hc (i : Fin 2) : internalSetHFDecode (![cx,ca] i) = ![x,a] i :=
    Fin.cases hcx (fun j ↦ Fin.cases hca (fun k ↦ Fin.elim0 k) j) i
  have hN (i : Fin 2) : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSyntacticSubst (b ‘ (i.val : V)) (internalSetHFName (![cx,ca] i))) Γ) :=
    Fin.cases hX (fun j ↦ Fin.cases hA (fun k ↦ Fin.elim0 k) j) i
  have hC := hw.nativeRule ![cx,ca] hc hb hΓ hN
  have h := nativeZFRule_replay _ zf_proves_rankGuardCertificate_sound hΓ hb
  rw [nativeRuleInstance_imp] at h
  exact h.modusPonens_context hC

end LO.FirstOrder.SetTheory
