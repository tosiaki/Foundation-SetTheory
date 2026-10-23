module

public import Foundation.FirstOrder.SetTheory.InternalSetEqualityEnvironment
public import Foundation.FirstOrder.SetTheory.InternalSetTaitContextualTransport
public import Foundation.FirstOrder.SetTheory.InternalSetTaitQuantifierCongruence

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The definable induction invariant for equality substitution. Its two
actions and shared context are native sets; no proof family is selected. -/
def InternalSetSubstitutionCongruent (T n p : V) : Prop :=
  ∀ b₀ f₀ b₁ f₁ Γ,
    InternalSetEqualityEnvironment T n b₀ f₀ b₁ f₁ Γ →
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSubst (ω : V) 0 b₀ f₀ p))
        (insert (internalSetSubst (ω : V) 0 b₁ f₁ p) Γ))

instance InternalSetSubstitutionCongruent.definable :
    ℒₛₑₜ-relation₃[V] InternalSetSubstitutionCongruent := by
  unfold InternalSetSubstitutionCongruent
  apply Language.Definable.all
  apply Language.Definable.all
  apply Language.Definable.all
  apply Language.Definable.all
  apply Language.Definable.all
  apply Language.Definable.imp
  · definability
  · definability

private theorem substBody_formula {n p b f : V} (hn : n ∈ (ω : V))
    (hp : IsInternalSetFormula (ω : V) (succ n) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n)
    (hf : f ∈ internalSetTerms (ω : V) (0 : V) ^ (ω : V)) :
    IsInternalSetFormula (ω : V) (1 : V)
      (internalSetSubstAt (ω : V) 0 b f (1 : V) p) := by
  have hAll : IsInternalSetFormula (ω : V) n (internalSetAll p) :=
    isInternalSetFormula_all_iff.mpr ⟨hn,hp⟩
  have h := hAll.subst zero_mem_ω hb hf
  rw [internalSetSubst,internalSetSubstAt_all zero_mem_ω] at h
  simpa only [num_succ_def,cast_zero_def] using (isInternalSetFormula_all_iff.mp h).2

/-- Equality substitution for arbitrary native formulas by definable
native formula induction. Bound contexts, formula trees and input proof
lengths may all be internally nonstandard. -/
theorem internalSetTaitProvable_subst_congr {T n p b₀ f₀ b₁ f₁ Γ : V}
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T)
    (hp : IsInternalSetFormula (ω : V) n p)
    (hEnv : InternalSetEqualityEnvironment T n b₀ f₀ b₁ f₁ Γ) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSubst (ω : V) 0 b₀ f₀ p))
        (insert (internalSetSubst (ω : V) 0 b₁ f₁ p) Γ)) := by
  have hAll : InternalSetSubstitutionCongruent T n p := by
    refine hp.induction (fun n p ↦ InternalSetSubstitutionCongruent T n p)
      (by definability) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro n r t u _hn hr ht hu b₀ f₀ b₁ f₁ Γ hEnv
      have hT : InternalSetTaitProvable T
          (insert (internalSetRel (0 : V) (internalSetTermSubst b₀ f₀ t)
            (internalSetTermSubst b₁ f₁ t)) Γ) := hEnv.term ht
      have hU : InternalSetTaitProvable T
          (insert (internalSetRel (0 : V) (internalSetTermSubst b₀ f₀ u)
            (internalSetTermSubst b₁ f₁ u)) Γ) := hEnv.term hu
      simpa only [internalSetSubst,internalSetSubstAt_rel zero_mem_ω,
        internalSetSubstBoundAt_zero,internalSetSubstFreeAt_zero] using
        hT.rel_congr_context_native hr hU hRel
    · intro n r t u _hn hr ht hu b₀ f₀ b₁ f₁ Γ hEnv
      have hT : InternalSetTaitProvable T
          (insert (internalSetRel (0 : V) (internalSetTermSubst b₀ f₀ t)
            (internalSetTermSubst b₁ f₁ t)) Γ) := hEnv.term ht
      have hU : InternalSetTaitProvable T
          (insert (internalSetRel (0 : V) (internalSetTermSubst b₀ f₀ u)
            (internalSetTermSubst b₁ f₁ u)) Γ) := hEnv.term hu
      simpa only [internalSetSubst,internalSetSubstAt_nrel zero_mem_ω,
        internalSetSubstBoundAt_zero,internalSetSubstFreeAt_zero] using
        hT.nrel_congr_context_native hr hU hSymm hRel
    · intro n _hn b₀ f₀ b₁ f₁ Γ hEnv
      have hTop : IsInternalSetOpenFormula (internalSetVerum : V) :=
        isInternalSetFormula_verum_iff.mpr zero_mem_ω
      simpa only [internalSetSubst,internalSetSubstAt_verum zero_mem_ω] using
        (internalSetTaitProvable_verum (T := T)
          ((hEnv.sequent.insert hTop).insert hTop.neg) (by simp))
    · intro n _hn b₀ f₀ b₁ f₁ Γ hEnv
      have hBot : IsInternalSetOpenFormula (internalSetFalsum : V) :=
        isInternalSetFormula_falsum_iff.mpr zero_mem_ω
      simpa only [internalSetSubst,internalSetSubstAt_falsum zero_mem_ω] using
        (internalSetTaitProvable_verum (T := T)
          ((hEnv.sequent.insert hBot).insert hBot.neg) (by simp))
    · intro n p q _hp _hq ihp ihq b₀ f₀ b₁ f₁ Γ hEnv
      have hP := ihp b₀ f₀ b₁ f₁ Γ hEnv
      have hQ := ihq b₀ f₀ b₁ f₁ Γ hEnv
      simpa only [internalSetSubst,internalSetSubstAt_and zero_mem_ω] using
        hP.and_congr_context hQ
    · intro n p q _hp _hq ihp ihq b₀ f₀ b₁ f₁ Γ hEnv
      have hP := ihp b₀ f₀ b₁ f₁ Γ hEnv
      have hQ := ihq b₀ f₀ b₁ f₁ Γ hEnv
      simpa only [internalSetSubst,internalSetSubstAt_or zero_mem_ω] using
        hP.or_congr_context hQ
    · intro n p hn hp ih b₀ f₀ b₁ f₁ Γ hEnv
      have hCase := ih (internalSetOpenedBoundMap b₀) (internalSetOpenedFreeMap f₀)
        (internalSetOpenedBoundMap b₁) (internalSetOpenedFreeMap f₁)
        (internalSetShiftSequent Γ) (hEnv.q hn hRefl)
      rw [← internalSetSyntacticFree_substBody hp hEnv.bound_left hEnv.free_left,
        ← internalSetSyntacticFree_substBody hp hEnv.bound_right hEnv.free_right] at hCase
      have hOut := hCase.all_congr_context
        (substBody_formula hn hp hEnv.bound_left hEnv.free_left)
        (substBody_formula hn hp hEnv.bound_right hEnv.free_right) hEnv.sequent
      simpa only [internalSetSubst,internalSetSubstAt_all zero_mem_ω] using hOut
    · intro n p hn hp ih b₀ f₀ b₁ f₁ Γ hEnv
      have hCase := ih (internalSetOpenedBoundMap b₀) (internalSetOpenedFreeMap f₀)
        (internalSetOpenedBoundMap b₁) (internalSetOpenedFreeMap f₁)
        (internalSetShiftSequent Γ) (hEnv.q hn hRefl)
      rw [← internalSetSyntacticFree_substBody hp hEnv.bound_left hEnv.free_left,
        ← internalSetSyntacticFree_substBody hp hEnv.bound_right hEnv.free_right] at hCase
      have hOut := hCase.exs_congr_context
        (substBody_formula hn hp hEnv.bound_left hEnv.free_left)
        (substBody_formula hn hp hEnv.bound_right hEnv.free_right) hEnv.sequent
      simpa only [internalSetSubst,internalSetSubstAt_exs zero_mem_ω] using hOut
  exact hAll b₀ f₀ b₁ f₁ Γ hEnv

/-- The signed scalar equality-substitution sequent for a genuinely
arbitrary native unary formula. Only the fixed equality axioms are quoted. -/
theorem internalSetTaitProvable_eq_substitution {T p s t : V}
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T)
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst s p))
        (insert (internalSetSyntacticSubst t p) ({internalSetNeg (internalSetRel (0 : V) s t)} : V))) := by
  let Γ : V := {internalSetNeg (internalSetRel (0 : V) s t)}
  have hEq : IsInternalSetOpenFormula (internalSetRel (0 : V) s t) :=
    isInternalSetFormula_rel_iff.mpr ⟨zero_mem_ω,by simp,hs,ht⟩
  have hΓ : IsInternalSetSequent Γ := isInternalSetSequent_singleton_iff.mpr hEq.neg
  have hEnv : InternalSetEqualityEnvironment T (1 : V)
      (internalSetBoundSingletonMap s) internalSetFreeIdentityMap
      (internalSetBoundSingletonMap t) internalSetFreeIdentityMap Γ := by
    refine ⟨internalSetBoundSingletonMap_mem_function hs,internalSetFreeIdentityMap_mem_function,
      internalSetBoundSingletonMap_mem_function ht,internalSetFreeIdentityMap_mem_function,hΓ,?_,?_⟩
    · intro i hi
      have hiZero : i = (0 : V) := by simpa only [one_def,mem_singleton_iff] using hi
      subst i
      rw [internalSetBoundSingletonMap_value,internalSetBoundSingletonMap_value]
      exact internalSetTaitProvable_closed (p := internalSetRel (0 : V) s t)
        (hΓ.insert hEq) (by simp) (by simp [Γ])
    · intro x hx
      rw [internalSetFreeIdentityMap_value hx]
      have hxTerm : IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar x) :=
        isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,hx⟩
      have hh := internalSetTaitProvable_eq_refl hRefl hxTerm
      exact hh.weaken (hΓ.insert (isInternalSetSequent_singleton_iff.mp hh.sequent)) (by simp)
  exact internalSetTaitProvable_subst_congr hRefl hSymm hRel hp hEnv

/-- Package scalar substitution as the actual native implication code. -/
theorem internalSetTaitProvable_eq_substitution_imp {T p s t : V}
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T)
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    InternalSetTaitProvable T ({internalSetImp (internalSetRel (0 : V) s t)
      (internalSetImp (internalSetSyntacticSubst s p) (internalSetSyntacticSubst t p))} : V) := by
  have hEq : IsInternalSetOpenFormula (internalSetRel (0 : V) s t) :=
    isInternalSetFormula_rel_iff.mpr ⟨zero_mem_ω,by simp,hs,ht⟩
  have hSigned := internalSetTaitProvable_eq_substitution hRefl hSymm hRel hp hs ht
  have hImp := hSigned.imp_intro_context (hp.syntacticSubst hs)
  have hSwap : insert (internalSetImp (internalSetSyntacticSubst s p) (internalSetSyntacticSubst t p))
      ({internalSetNeg (internalSetRel (0 : V) s t)} : V) =
      insert (internalSetNeg (internalSetRel (0 : V) s t))
        ({internalSetImp (internalSetSyntacticSubst s p) (internalSetSyntacticSubst t p)} : V) := by
    ext r
    simp [or_comm]
  rw [hSwap] at hImp
  exact hImp.imp_intro hEq

/-- Native ZF proves equality substitution for every native unary body;
this is not quotation of a theorem with an externally standard body. -/
theorem internalSetZFProvable_eq_substitution {p s t : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    InternalSetZFProvable (internalSetImp (internalSetRel (0 : V) s t)
      (internalSetImp (internalSetSyntacticSubst s p) (internalSetSyntacticSubst t p))) :=
  internalSetTaitProvable_eq_substitution_imp
    (quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.refl))
    (quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.symm))
    (fun r ↦ quoteSetSentence_mem_internalSetZFAxioms
      (ZermeloFraenkel.axiom_of_equality _ (Theory.eqAxiom.relExt (L := ℒₛₑₜ) r))) hp hs ht

end LO.FirstOrder.SetTheory
