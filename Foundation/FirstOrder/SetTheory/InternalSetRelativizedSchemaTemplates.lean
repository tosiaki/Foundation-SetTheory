module

public import Foundation.FirstOrder.SetTheory.InternalSetRelativizationSubstitution
public import Foundation.FirstOrder.SetTheory.InternalSetAxiomSchemas

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Relativization commutes with the capture-avoiding tuple at a template
hole. The tuple is external; its operand may be an arbitrary native code. -/
theorem internalSetBoundRename_relativize {n m : ℕ} (σ : Fin n → Fin m) {G p : V}
    (hp : IsInternalSetFormula (ω : V) (n : V) p)
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) :
    internalSetBoundRename σ (internalSetRelativize G p) =
      internalSetRelativize G (internalSetBoundRename σ p) :=
  internalSetSubst_relativize hp hG (ofNat_mem_ω m) (ofNat_mem_ω n)
    (internalSetBoundRenamingMap_mem_function σ)

namespace InternalSetFormulaTemplate

/-- Interpret the fixed outer pattern with its binders restricted to G.
The already translated hole is passed separately: G is never recursively
applied inside it by this operation. -/
noncomputable def guardedValue {n : ℕ} (G : V) :
    {m : ℕ} → InternalSetFormulaTemplate n m → V → V
  | _, .rel r i j, _ => internalSetRel (SetSyntaxQuotation.setRelCode 2 r)
      (internalSetBvar (i.val : V)) (internalSetBvar (j.val : V))
  | _, .hole σ, p => internalSetBoundRename σ p
  | _, .neg a, p => internalSetNeg (guardedValue G a p)
  | _, .and a b, p => internalSetAnd (guardedValue G a p) (guardedValue G b p)
  | _, .or a b, p => internalSetOr (guardedValue G a p) (guardedValue G b p)
  | _, .all a, p => internalSetAll (internalSetOr (internalSetNeg G) (guardedValue G a p))
  | _, .exs a, p => internalSetExs (internalSetAnd G (guardedValue G a p))

/-- Literal code equality, not merely agreement under set-model evaluation.
In particular, negative occurrences of the hole use native negation. -/
theorem relativize_nativeValue {n m : ℕ} (a : InternalSetFormulaTemplate n m) {G p : V}
    (hp : IsInternalSetFormula (ω : V) (n : V) p)
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) :
    internalSetRelativize G (a.nativeValue p) = guardedValue G a (internalSetRelativize G p) := by
  induction a with
  | rel r i j => exact internalSetRelativize_rel _ _ _ _
  | hole σ => exact (internalSetBoundRename_relativize σ hp hG).symm
  | neg a ih =>
    exact (internalSetRelativize_neg (a.formula hp) (hG.mono_free (empty_subset _))).trans
      (congrArg internalSetNeg ih)
  | and a b ha hb =>
    exact (internalSetRelativize_and _ _ _).trans (congrArg₂ internalSetAnd ha hb)
  | or a b ha hb =>
    exact (internalSetRelativize_or _ _ _).trans (congrArg₂ internalSetOr ha hb)
  | all a ih =>
    exact (internalSetRelativize_all _ _).trans (congrArg (fun t ↦
      internalSetAll (internalSetOr (internalSetNeg G) t)) ih)
  | exs a ih =>
    exact (internalSetRelativize_exs _ _).trans (congrArg (fun t ↦
      internalSetExs (internalSetAnd G t)) ih)

end InternalSetFormulaTemplate

theorem internalSetRelativize_separationMatrix {G p : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) :
    internalSetRelativize G (internalSetSeparationMatrix p) =
      separationTemplate.guardedValue G (internalSetRelativize G p) :=
  separationTemplate.relativize_nativeValue hp hG

theorem internalSetRelativize_replacementMatrix {G p : V}
    (hp : IsInternalSetFormula (ω : V) (2 : V) p)
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) :
    internalSetRelativize G (internalSetReplacementMatrix p) =
      replacementTemplate.guardedValue G (internalSetRelativize G p) :=
  replacementTemplate.relativize_nativeValue hp hG

end LO.FirstOrder.SetTheory
