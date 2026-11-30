module

public import Foundation.FirstOrder.SetTheory.InternalSetRelativizedUniversalClosure

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Two definable syntactic actions which commute with exposing one
universal binder are equal in *all native arities* if equal at arity zero.
This is induction in the model, not induction over external formula shapes. -/
theorem eq_underBinders_of_eq_open (X : V) (F H : V → V → V)
    (hF : ℒₛₑₜ-function₂[V] F) (hH : ℒₛₑₜ-function₂[V] H)
    (h0 : ∀ p, IsInternalSetFormula X 0 p → F 0 p = H 0 p)
    (hFA : ∀ i ∈ (ω : V), ∀ p, F i (internalSetAll p) = internalSetAll (F (succ i) p))
    (hHA : ∀ i ∈ (ω : V), ∀ p, H i (internalSetAll p) = internalSetAll (H (succ i) p))
    {n p : V} (hp : IsInternalSetFormula X n p) : F n p = H n p := by
  letI := hF
  letI := hH
  have h : ∀ i ∈ (ω : V), ∀ p, IsInternalSetFormula X i p → F i p = H i p := by
    apply naturalNumber_induction (P := fun i ↦ ∀ p, IsInternalSetFormula X i p → F i p = H i p)
      (by definability) h0
    intro i hi ih q hq
    have he := ih (internalSetAll q) (isInternalSetFormula_all_iff.mpr ⟨hi,hq⟩)
    rw [hFA _ hi,hHA _ hi] at he
    simpa only [internalSetAll,kpair.π₂_kpair] using congrArg kpair.π₂ he
  exact h n hp.context_mem_omega p hp

/-- Leave the n existing bound arguments in place and put every free name
below k into an additional bound argument. Both n and k are native. -/
noncomputable def internalSetAbstractParameters (k n p : V) : V :=
  internalSetSubstAt ∅ k ∅ (internalSetFreeClosureMap k) n p

/-- Reopen the additional arguments at the *same* binder depth. -/
noncomputable def internalSetRestoreParameters (k n p : V) : V :=
  internalSetSubstAt ω 0 (internalSetFiniteFreeIdentityMap k) internalSetFreeIdentityMap n p

instance internalSetAbstractParameters.parameter_definable (k : V) :
    ℒₛₑₜ-function₂[V] (internalSetAbstractParameters k) :=
  internalSetSubstAt_parameter_definable _ _ _ _

instance internalSetRestoreParameters.parameter_definable (k : V) :
    ℒₛₑₜ-function₂[V] (internalSetRestoreParameters k) :=
  internalSetSubstAt_parameter_definable _ _ _ _

theorem IsInternalSetFormula.abstractParameters {k n p : V} (hk : k ∈ (ω : V))
    (hp : IsInternalSetFormula k n p) :
    IsInternalSetFormula (∅ : V) (internalSetSubstContextAt ∅ k ∅ (internalSetFreeClosureMap k) n)
      (internalSetAbstractParameters k n p) := by
  let C := internalSetSubstContextAt (∅ : V) k ∅ (internalSetFreeClosureMap k)
  letI : ℒₛₑₜ-function₁[V] C := Language.DefinableFunction₅.comp (F := internalSetSubstContextAt)
    (Language.DefinableFunction.const (∅ : V)) (Language.DefinableFunction.const k)
    (Language.DefinableFunction.const (∅ : V)) (Language.DefinableFunction.const (internalSetFreeClosureMap k))
    (Language.DefinableFunction.projection 0)
  have h : ∀ i ∈ (ω : V), ∀ q : V, IsInternalSetFormula k i q →
      IsInternalSetFormula (∅ : V) (C i) (internalSetAbstractParameters k i q) := by
    apply naturalNumber_induction (P := fun i ↦ ∀ q : V, IsInternalSetFormula k i q →
      IsInternalSetFormula (∅ : V) (C i) (internalSetAbstractParameters k i q)) (by definability)
    · intro q hq
      simpa only [C,internalSetSubstContextAt_zero] using hq.freeClosureBody hk
    · intro i hi ih q hq
      have he := ih (internalSetAll q) (isInternalSetFormula_all_iff.mpr ⟨hi,hq⟩)
      change IsInternalSetFormula ∅ (C i) (internalSetSubstAt ∅ k ∅ (internalSetFreeClosureMap k) i (internalSetAll q)) at he
      rw [internalSetSubstAt_all hi] at he
      simpa only [C,internalSetSubstContextAt_succ _ _ _ _ hi] using (isInternalSetFormula_all_iff.mp he).2
  exact h n hp.context_mem_omega p hp

/-- Syntactic cancellation, not just agreement of truth values:
replacing the explicit parameters by the original free names reproduces
the original formula code, independently of any standard depth bound. -/
theorem internalSetRestore_abstractParameters {k n p : V} (hk : k ∈ (ω : V))
    (hp : IsInternalSetFormula k n p) :
    internalSetRestoreParameters k n (internalSetAbstractParameters k n p) = p := by
  apply eq_underBinders_of_eq_open k
    (fun i q ↦ internalSetRestoreParameters k i (internalSetAbstractParameters k i q))
    (fun _ q ↦ q) (by definability) (by definability) _ _ _ hp
  · intro q hq
    exact internalSetOpenBinders_freeClosureBody hk hq
  · intro i hi q
    simp only [internalSetRestoreParameters,internalSetAbstractParameters,internalSetSubstAt_all hi]
  · exact fun _ _ _ ↦ rfl

end LO.FirstOrder.SetTheory
