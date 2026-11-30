module

public import Foundation.FirstOrder.SetTheory.InternalSetBoundedFormulaInduction
public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionComposition
public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionSemantics

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The literal bounded universal constructor commutes with simultaneous
native substitution at every native binder depth. The body is raw syntax;
only the bound and the current substitution maps require grammar. -/
theorem internalSetSubstAt_membershipBall_typed {X n t Y m b f k : V}
    (ht : IsInternalSetTerm X n t) (hk : k ∈ (ω : V))
    (hm : internalSetSubstContextAt Y m b f k ∈ (ω : V))
    (hb : internalSetSubstBoundAt Y m b f k ∈
      internalSetTerms Y (internalSetSubstContextAt Y m b f k) ^ n)
    (hf : internalSetSubstFreeAt Y m b f k ∈
      internalSetTerms Y (internalSetSubstContextAt Y m b f k) ^ X) (p : V) :
    internalSetSubstAt Y m b f k (internalSetMembershipBall t p) =
      internalSetMembershipBall
        (internalSetTermSubst (internalSetSubstBoundAt Y m b f k)
          (internalSetSubstFreeAt Y m b f k) t)
        (internalSetSubstAt Y m b f (succ k) p) := by
  unfold internalSetMembershipBall
  rw [internalSetSubstAt_all hk,internalSetSubstAt_or (ω_succ_closed hk),
    internalSetSubstAt_nrel (ω_succ_closed hk)]
  simp only [internalSetSubstBoundAt_succ Y m b f hk,
    internalSetSubstFreeAt_succ Y m b f hk,
    internalSetTermSubst_bvar,internalSetBoundLift_zero ht.1 hm hb,
    internalSetTermSubst_lift_shift ht hm hb hf (subset_refl X)]

/-- The corresponding exact raw identity for bounded existential
quantification, without restricting source/target contexts or free maps. -/
theorem internalSetSubstAt_membershipBex_typed {X n t Y m b f k : V}
    (ht : IsInternalSetTerm X n t) (hk : k ∈ (ω : V))
    (hm : internalSetSubstContextAt Y m b f k ∈ (ω : V))
    (hb : internalSetSubstBoundAt Y m b f k ∈
      internalSetTerms Y (internalSetSubstContextAt Y m b f k) ^ n)
    (hf : internalSetSubstFreeAt Y m b f k ∈
      internalSetTerms Y (internalSetSubstContextAt Y m b f k) ^ X) (p : V) :
    internalSetSubstAt Y m b f k (internalSetMembershipBex t p) =
      internalSetMembershipBex
        (internalSetTermSubst (internalSetSubstBoundAt Y m b f k)
          (internalSetSubstFreeAt Y m b f k) t)
        (internalSetSubstAt Y m b f (succ k) p) := by
  unfold internalSetMembershipBex
  rw [internalSetSubstAt_exs hk,internalSetSubstAt_and (ω_succ_closed hk),
    internalSetSubstAt_rel (ω_succ_closed hk)]
  simp only [internalSetSubstBoundAt_succ Y m b f hk,
    internalSetSubstFreeAt_succ Y m b f hk,
    internalSetTermSubst_bvar,internalSetBoundLift_zero ht.1 hm hb,
    internalSetTermSubst_lift_shift ht hm hb hf (subset_refl X)]

private instance boundedSubstContextAt_definable (Y m b f : V) :
    ℒₛₑₜ-function₁[V] (internalSetSubstContextAt Y m b f) :=
  Language.DefinableFunction₅.comp (F := internalSetSubstContextAt)
    (Language.DefinableFunction.const Y) (Language.DefinableFunction.const m)
    (Language.DefinableFunction.const b) (Language.DefinableFunction.const f)
    (Language.DefinableFunction.projection 0)

private instance boundedSubstBoundAt_definable (Y m b f : V) :
    ℒₛₑₜ-function₁[V] (internalSetSubstBoundAt Y m b f) :=
  Language.DefinableFunction₅.comp (F := internalSetSubstBoundAt)
    (Language.DefinableFunction.const Y) (Language.DefinableFunction.const m)
    (Language.DefinableFunction.const b) (Language.DefinableFunction.const f)
    (Language.DefinableFunction.projection 0)

private instance boundedSubstFreeAt_definable (Y m b f : V) :
    ℒₛₑₜ-function₁[V] (internalSetSubstFreeAt Y m b f) :=
  Language.DefinableFunction₅.comp (F := internalSetSubstFreeAt)
    (Language.DefinableFunction.const Y) (Language.DefinableFunction.const m)
    (Language.DefinableFunction.const b) (Language.DefinableFunction.const f)
    (Language.DefinableFunction.projection 0)

/-- Native membership-bounded formulas remain bounded under arbitrary
capture-avoiding term substitution, including internally nonstandard
contexts, bodies, and binder depths. -/
theorem IsInternalBoundedFormula.substAt {X n p Y m b f k : V}
    (hp : IsInternalBoundedFormula X n p) (hk : k ∈ (ω : V))
    (hm : internalSetSubstContextAt Y m b f k ∈ (ω : V))
    (hb : internalSetSubstBoundAt Y m b f k ∈
      internalSetTerms Y (internalSetSubstContextAt Y m b f k) ^ n)
    (hf : internalSetSubstFreeAt Y m b f k ∈
      internalSetTerms Y (internalSetSubstContextAt Y m b f k) ^ X) :
    IsInternalBoundedFormula Y (internalSetSubstContextAt Y m b f k)
      (internalSetSubstAt Y m b f k p) := by
  have hAll : ∀ k ∈ (ω : V),
      internalSetSubstContextAt Y m b f k ∈ (ω : V) →
      internalSetSubstBoundAt Y m b f k ∈
        internalSetTerms Y (internalSetSubstContextAt Y m b f k) ^ n →
      internalSetSubstFreeAt Y m b f k ∈
        internalSetTerms Y (internalSetSubstContextAt Y m b f k) ^ X →
      IsInternalBoundedFormula Y (internalSetSubstContextAt Y m b f k)
        (internalSetSubstAt Y m b f k p) := by
    refine hp.induction
      (fun n p ↦ ∀ k ∈ (ω : V),
        internalSetSubstContextAt Y m b f k ∈ (ω : V) →
        internalSetSubstBoundAt Y m b f k ∈
          internalSetTerms Y (internalSetSubstContextAt Y m b f k) ^ n →
        internalSetSubstFreeAt Y m b f k ∈
          internalSetTerms Y (internalSetSubstContextAt Y m b f k) ^ X →
        IsInternalBoundedFormula Y (internalSetSubstContextAt Y m b f k)
          (internalSetSubstAt Y m b f k p)) (by definability)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro n r t u _hn hr ht hu k hk hm hb hf
      rw [internalSetSubstAt_rel hk]
      exact .rel hr (ht.subst hb hf) (hu.subst hb hf)
    · intro n r t u _hn hr ht hu k hk hm hb hf
      rw [internalSetSubstAt_nrel hk]
      exact .nrel hr (ht.subst hb hf) (hu.subst hb hf)
    · intro n _hn k hk hm _hb _hf
      rw [internalSetSubstAt_verum hk]
      exact .verum hm
    · intro n _hn k hk hm _hb _hf
      rw [internalSetSubstAt_falsum hk]
      exact .falsum hm
    · intro n p q _hp _hq ihp ihq k hk hm hb hf
      rw [internalSetSubstAt_and hk]
      exact (ihp k hk hm hb hf).and (ihq k hk hm hb hf)
    · intro n p q _hp _hq ihp ihq k hk hm hb hf
      rw [internalSetSubstAt_or hk]
      exact (ihp k hk hm hb hf).or (ihq k hk hm hb hf)
    · intro n t p ht _hp ih k hk hm hb hf
      rw [internalSetSubstAt_membershipBall_typed ht hk hm hb hf]
      have hChild := ih (succ k) (ω_succ_closed hk)
      rw [internalSetSubstContextAt_succ Y m b f hk,
        internalSetSubstBoundAt_succ Y m b f hk,
        internalSetSubstFreeAt_succ Y m b f hk] at hChild
      exact (hChild (ω_succ_closed hm)
        (internalSetBoundLift_mem_function ht.1 hm hb)
        (internalSetShiftMap_mem_function hf)).ball (ht.subst hb hf)
    · intro n t p ht _hp ih k hk hm hb hf
      rw [internalSetSubstAt_membershipBex_typed ht hk hm hb hf]
      have hChild := ih (succ k) (ω_succ_closed hk)
      rw [internalSetSubstContextAt_succ Y m b f hk,
        internalSetSubstBoundAt_succ Y m b f hk,
        internalSetSubstFreeAt_succ Y m b f hk] at hChild
      exact (hChild (ω_succ_closed hm)
        (internalSetBoundLift_mem_function ht.1 hm hb)
        (internalSetShiftMap_mem_function hf)).bex (ht.subst hb hf)
  exact hAll k hk hm hb hf

/-- The zero-depth simultaneous substitution interface for all native
source/target free contexts and bound arities. -/
theorem IsInternalBoundedFormula.subst {X n p Y m b f : V}
    (hp : IsInternalBoundedFormula X n p) (hm : m ∈ (ω : V))
    (hb : b ∈ internalSetTerms Y m ^ n) (hf : f ∈ internalSetTerms Y m ^ X) :
    IsInternalBoundedFormula Y m (internalSetSubst Y m b f p) := by
  have h := hp.substAt (Y := Y) (m := m) (b := b) (f := f) (k := 0) zero_mem_ω
  simp only [internalSetSubstContextAt_zero,internalSetSubstBoundAt_zero,
    internalSetSubstFreeAt_zero] at h
  exact h hm hb hf

end LO.FirstOrder.SetTheory
