module

public import Foundation.FirstOrder.SetTheory.InternalSetTaitGuardPrefix
public import Foundation.FirstOrder.SetTheory.InternalSetTaitContextualTransport
public import Foundation.FirstOrder.SetTheory.InternalSetEqualityEnvironment
public import Foundation.FirstOrder.SetTheory.InternalSetSyntacticComposition

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Invert universal introduction in its actual eigenvariable context.
The old parameters and all side formulas are shifted before instantiation. -/
theorem InternalSetTaitProvable.all_open_context {T Γ p : V}
    (h : InternalSetTaitProvable T (insert (internalSetAll p) Γ))
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) :
    InternalSetTaitProvable T (insert (internalSetSyntacticFree p) (internalSetShiftSequent Γ)) := by
  have hs := h.shift
  rw [internalSetShiftSequent_insert,internalSetSyntacticShift_all] at hs
  have hb := (isInternalSetFormula_all_iff.mp (hs.sequent.2 _ (mem_insert.mpr (.inl rfl)))).2
  have ht : IsInternalSetTerm (ω : V) 0 (internalSetFvar (0 : V)) :=
    isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩
  rw [← internalSetSyntacticSubst_shiftBody_eq_free hp]
  exact hs.all_elim_context hb ht

/-- Opening a relativized universal creates the matching negative guard
for the fresh name. It does not require a proof that every name is in the domain. -/
theorem InternalSetTaitProvable.guarded_all_open_context {T Γ G p : V}
    (h : InternalSetTaitProvable T (insert (internalSetAll (internalSetOr (internalSetNeg G) p)) Γ))
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G)
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) :
    InternalSetTaitProvable T (insert (internalSetSyntacticFree p)
      (insert (internalSetGuardAt G 0) (internalSetShiftSequent Γ))) := by
  have hG' := hG.mono_free (empty_subset (ω : V))
  have hh := h.all_open_context (isInternalSetFormula_or_iff.mpr ⟨hG'.neg,hp⟩)
  have heq : internalSetSyntacticFree (internalSetOr (internalSetNeg G) p) =
      internalSetOr (internalSetSyntacticFree (internalSetNeg G)) (internalSetSyntacticFree p) :=
    internalSetSubstAt_or zero_mem_ω
  rw [heq,internalSetSyntacticFree_neg hG'] at hh
  have hx := hh.imp_expand_context hG'.syntacticFree
  rw [internalSetSyntacticFree_eq_subst_of_closed hG] at hx
  have hSwap (a b D : V) : insert a (insert b D) = insert b (insert a D) := by ext; simp [or_left_comm]
  rw [hSwap]
  exact hx

end LO.FirstOrder.SetTheory
