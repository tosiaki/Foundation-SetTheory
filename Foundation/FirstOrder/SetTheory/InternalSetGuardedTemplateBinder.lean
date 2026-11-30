module

public import Foundation.FirstOrder.SetTheory.InternalSetRelativizedBinderTransport
public import Foundation.FirstOrder.SetTheory.InternalSetRelativizedSchemaTemplates

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- The sole bound variable of a fixed closed-free guard is untouched upon
passing an ambient term substitution under a fresh binder. The earlier
relativization/substitution theorem supplies this identity for arbitrary
native depths; cancellation extracts it without re-running induction. -/
theorem internalSetSubstAt_one_closedGuard {n b f G : V} (hn : n ∈ (ω : V))
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) (hb : b ∈ internalSetTerms (ω : V) 0 ^ n) :
    internalSetSubstAt (ω : V) 0 b f (1 : V) G = G := by
  have h := internalSetRelativized_exs_subst (f := f) hG
    ((isInternalSetFormula_verum_iff (X := (ω : V))).mpr (ω_succ_closed hn)) hb
  simp only [internalSetRelativize_exs,internalSetRelativize_verum,internalSetSubst,internalSetSubstAt_exs zero_mem_ω] at h
  change internalSetExs (internalSetSubstAt (ω : V) 0 b f (1 : V) (internalSetAnd G internalSetVerum)) = _ at h
  rw [internalSetSubstAt_and one_mem_ω] at h
  exact (kpair_iff.mp (kpair_iff.mp (kpair_iff.mp h).2).2).1

private theorem substAtOne_typed {D n b f q : V} (hn : n ∈ (ω : V))
    (hq : IsInternalSetFormula D (succ n) q) (hb : b ∈ internalSetTerms (ω : V) 0 ^ n)
    (hf : f ∈ internalSetTerms (ω : V) 0 ^ D) :
    IsInternalSetFormula (ω : V) (1 : V) (internalSetSubstAt (ω : V) 0 b f (1 : V) q) := by
  have H := (isInternalSetFormula_all_iff.mpr ⟨hn,hq⟩).subst zero_mem_ω hb hf
  rw [internalSetSubst,internalSetSubstAt_all zero_mem_ω] at H
  exact (isInternalSetFormula_all_iff.mp H).2

namespace InternalSetSignedEquivalenceIn

/-- Binding is compatible with contextual equivalence after arbitrary
independent ambient substitutions on the two sides. The guards need
only be fixed closed-free unary formulas, not domains of a truth theory. -/
theorem guarded_binder_subst {T Γ G X Y m n b c f g p q : V} (existential : Bool)
    (hm : m ∈ (ω : V)) (hn : n ∈ (ω : V)) (hG : IsInternalSetFormula (∅ : V) (1 : V) G)
    (hp : IsInternalSetFormula X (succ m) p) (hq : IsInternalSetFormula Y (succ n) q)
    (hb : b ∈ internalSetTerms (ω : V) 0 ^ m) (hc : c ∈ internalSetTerms (ω : V) 0 ^ n)
    (hf : f ∈ internalSetTerms (ω : V) 0 ^ X) (hg : g ∈ internalSetTerms (ω : V) 0 ^ Y)
    (hΓ : IsInternalSetSequent Γ)
    (ih : InternalSetSignedEquivalenceIn T
      (insert (internalSetNeg (internalSetSyntacticFree G)) (internalSetShiftSequent Γ))
      (internalSetSubst (ω : V) 0 (internalSetOpenedBoundMap b) (internalSetOpenedFreeMap f) p)
      (internalSetSubst (ω : V) 0 (internalSetOpenedBoundMap c) (internalSetOpenedFreeMap g) q)) :
    let wrap := if existential then (fun r ↦ internalSetExs (internalSetAnd G r))
      else (fun r ↦ internalSetAll (internalSetOr (internalSetNeg G) r))
    InternalSetSignedEquivalenceIn T Γ (internalSetSubst (ω : V) 0 b f (wrap p))
      (internalSetSubst (ω : V) 0 c g (wrap q)) := by
  have h' := ih
  rw [← internalSetSyntacticFree_substBody_on hp hb hf,← internalSetSyntacticFree_substBody_on hq hc hg] at h'
  cases existential
  · change InternalSetSignedEquivalenceIn T Γ (internalSetSubst _ _ _ _ (internalSetAll (internalSetOr (internalSetNeg G) p)))
      (internalSetSubst _ _ _ _ (internalSetAll (internalSetOr (internalSetNeg G) q)))
    simp only [internalSetSubst,internalSetSubstAt_all zero_mem_ω] at ⊢
    change InternalSetSignedEquivalenceIn T Γ (internalSetAll (internalSetSubstAt _ _ b f (1 : V) (internalSetOr (internalSetNeg G) p)))
      (internalSetAll (internalSetSubstAt _ _ c g (1 : V) (internalSetOr (internalSetNeg G) q)))
    rw [internalSetSubstAt_or one_mem_ω,internalSetSubstAt_or one_mem_ω,
      internalSetSubstAt_one_closedGuard hm hG.neg hb,internalSetSubstAt_one_closedGuard hn hG.neg hc]
    exact guarded_all (hG.mono_free (empty_subset _)) (substAtOne_typed hm hp hb hf) (substAtOne_typed hn hq hc hg) hΓ h'
  · change InternalSetSignedEquivalenceIn T Γ (internalSetSubst _ _ _ _ (internalSetExs (internalSetAnd G p)))
      (internalSetSubst _ _ _ _ (internalSetExs (internalSetAnd G q)))
    simp only [internalSetSubst,internalSetSubstAt_exs zero_mem_ω] at ⊢
    change InternalSetSignedEquivalenceIn T Γ (internalSetExs (internalSetSubstAt _ _ b f (1 : V) (internalSetAnd G p)))
      (internalSetExs (internalSetSubstAt _ _ c g (1 : V) (internalSetAnd G q)))
    rw [internalSetSubstAt_and one_mem_ω,internalSetSubstAt_and one_mem_ω,
      internalSetSubstAt_one_closedGuard hm hG hb,internalSetSubstAt_one_closedGuard hn hG hc]
    exact guarded_exs (hG.mono_free (empty_subset _)) (substAtOne_typed hm hp hb hf) (substAtOne_typed hn hq hc hg) hΓ h'

end InternalSetSignedEquivalenceIn
end LO.FirstOrder.SetTheory
