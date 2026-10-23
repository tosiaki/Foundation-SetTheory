module

public import Foundation.FirstOrder.SetTheory.InternalSetTaitQuantifierClosure
public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionQuotation

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
/-- A native zero-context term has a native natural free-name index.
The index need not be the quotation of any external natural number. -/
theorem IsInternalSetTerm.exists_fvar_of_zero {t : V}
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    ∃ i ∈ (ω : V), t = internalSetFvar i := by
  rcases ht.2 with ⟨i,hi,_he⟩ | h
  · exact (not_mem_empty (by simpa only [zero_def] using hi)).elim
  · exact h

/-- Singleton substitution on a fixed external pattern with arbitrary
native free-name codes. No standardness or injectivity of those codes is
required, unlike the natCode-only syntactic specialization. -/
theorem internalSetSyntacticSubst_quoteFormulaWithCode {ξ : Type*}
    (c : ξ → V) (hc : ∀ x, c x ∈ (ω : V))
    (t : Semiterm ℒₛₑₜ ξ 0) (φ : Semiformula ℒₛₑₜ ξ 1) :
    internalSetSyntacticSubst
      (SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode c t)
      (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c φ) =
      SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c (φ/[t]) := by
  have ht := IsInternalSetTerm.quoteTerm c hc t
  have hR : IsInternalSetRewQuotation (ω : V) (ω : V) (0 : V) c c
      (Rew.subst ![t]) (internalSetBoundSingletonMap
        (SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode c t))
      internalSetFreeIdentityMap := by
    refine ⟨hc,internalSetBoundSingletonMap_mem_function ht,
      internalSetFreeIdentityMap_mem_function,?_,?_⟩
    · intro i
      have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      subst i
      simp only [Fin.val_zero,cast_zero_def,internalSetBoundSingletonMap_value,
        Rew.subst_bvar,Matrix.cons_val_zero]
    · intro i
      rw [internalSetFreeIdentityMap_value (hc i),Rew.subst_fvar,quoteSetTerm_fvar]
  exact internalSetSubst_quoteFormula c c (Rew.subst ![t]) zero_mem_ω hR φ

/-- Actual native universal elimination on a fixed external pattern.
Only the pattern is external; its native free indices may be nonstandard. -/
theorem InternalSetTaitProvable.all_elim_quote {ξ : Type*} {T : V}
    (c : ξ → V) (hc : ∀ x, c x ∈ (ω : V))
    {φ : Semiformula ℒₛₑₜ ξ 1}
    (h : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c (∀⁰ φ)} : V))
    (t : Semiterm ℒₛₑₜ ξ 0) :
    InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c (φ/[t])} : V) := by
  rw [← internalSetSyntacticSubst_quoteFormulaWithCode c hc t φ]
  exact h.all_elim (IsInternalSetFormula.quoteFormula c hc φ)
    (IsInternalSetTerm.quoteTerm c hc t)

/-- Instantiate every binder of a fixed external-arity pattern using
actual native Tait universal elimination. The recursion is on the fixed
external arity, never on an allegedly standard native formula or proof. -/
theorem InternalSetTaitProvable.allClosure_elim_quote {ξ : Type*} {T : V}
    (c : ξ → V) (hc : ∀ x, c x ∈ (ω : V)) {n : ℕ}
    (φ : Semiformula ℒₛₑₜ ξ n) (u : Fin n → Semiterm ℒₛₑₜ ξ 0)
    (h : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c (∀⁰* φ)} : V)) :
    InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c (φ ⇜ u)} : V) := by
  induction n with
  | zero =>
      simpa only [allClosure_zero,Rewriting.subst,Rew.subst_zero,
        ReflectiveRewriting.id_app] using h
  | succ n ih =>
      have hRest := ih (∀⁰ φ) (fun i ↦ u i.succ) h
      change InternalSetTaitProvable T
        ({SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
          SetSyntaxQuotation.setRelCode c
          (∀⁰ ((Rew.subst (fun i : Fin n ↦ u i.succ)).q ▹ φ))} : V) at hRest
      have hLast := hRest.all_elim_quote c hc (u 0)
      have hComp : (Rew.subst ![u 0]).comp (Rew.subst (fun i : Fin n ↦ u i.succ)).q =
          Rew.subst u := by
        ext i
        · cases i using Fin.cases <;> simp [Rew.comp_app]
        · simp [Rew.comp_app]
      simpa only [Rewriting.subst,← TransitiveRewriting.comp_app,hComp] using hLast

end LO.FirstOrder.SetTheory
