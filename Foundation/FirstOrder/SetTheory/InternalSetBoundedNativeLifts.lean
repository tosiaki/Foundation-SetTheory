module

public import Foundation.FirstOrder.SetTheory.InternalSetNativeTermMaps

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Substitute one native term for the distinguished first bound variable,
leaving the arbitrary native tail and free context unchanged. -/
noncomputable def internalSetBoundedInstantiateBody (X n t p : V) : V :=
  internalSetSubst X n
    (internalSetTermCons X n n t (internalSetBoundIdentity n))
    (internalSetFreeIdentity X) p

theorem internalSetBoundedInstantiateBody_bounded {X n t p : V}
    (ht : IsInternalSetTerm X n t) (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula X n (internalSetBoundedInstantiateBody X n t p) :=
  hp.subst ht.1
    (internalSetTermCons_mem_function ht.1 (internalSetBoundIdentity_mem_function ht.1) ht)
    (internalSetFreeIdentity_mem_function ht.1)

theorem internalSetBoundedInstantiateBody_formula {X n t p : V}
    (ht : IsInternalSetTerm X n t) (hp : IsInternalSetFormula X (succ n) p) :
    IsInternalSetFormula X n (internalSetBoundedInstantiateBody X n t p) :=
  hp.subst ht.1
    (internalSetTermCons_mem_function ht.1 (internalSetBoundIdentity_mem_function ht.1) ht)
    (internalSetFreeIdentity_mem_function ht.1)

theorem internalSetEval_boundedInstantiateBody {A X n t p ε v : V}
    (ht : IsInternalSetTerm X n t) (hp : IsInternalSetFormula X (succ n) p)
    (hε : ε ∈ A ^ X) (hv : IsInternalAssignment A n v) :
    InternalSetEval A X ε v (internalSetBoundedInstantiateBody X n t p) ↔
      InternalSetEval A X ε
        (assignmentPrepend A n (internalSetTermValue ε v t) v) p := by
  have hb := internalSetBoundIdentity_mem_function (X := X) ht.1
  have hc := internalSetTermCons_mem_function ht.1 hb ht
  have hf := internalSetFreeIdentity_mem_function (X := X) ht.1
  rw [internalSetBoundedInstantiateBody,internalSetEval_subst hp ht.1 hc hf hε hv,
    internalSetSubstitutionValues_freeIdentityOn hε hv,
    internalSetSubstitutionValues_termCons ht.1 hb ht hε hv,
    internalSetSubstitutionValues_boundIdentity hε hv]

/-- Enlarging the native set of free names preserves the bounded fragment.
The induction ranges over native codes and native depths. -/
theorem IsInternalBoundedFormula.mono_free {X Y n p : V}
    (hp : IsInternalBoundedFormula X n p) (hXY : X ⊆ Y) :
    IsInternalBoundedFormula Y n p := by
  refine hp.induction (fun n p ↦ IsInternalBoundedFormula Y n p) (by definability)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro n r t u _hn hr ht hu
    exact IsInternalBoundedFormula.rel hr (ht.mono_free hXY) (hu.mono_free hXY)
  · intro n r t u _hn hr ht hu
    exact IsInternalBoundedFormula.nrel hr (ht.mono_free hXY) (hu.mono_free hXY)
  · intro n hn
    exact IsInternalBoundedFormula.verum hn
  · intro n hn
    exact IsInternalBoundedFormula.falsum hn
  · intro n p q _hp _hq ihp ihq
    exact ihp.and ihq
  · intro n p q _hp _hq ihp ihq
    exact ihp.or ihq
  · intro n t p ht _hp ihp
    exact IsInternalBoundedFormula.ball (ht.mono_free hXY) ihp
  · intro n t p ht _hp ihp
    exact IsInternalBoundedFormula.bex (ht.mono_free hXY) ihp

end LO.FirstOrder.SetTheory
