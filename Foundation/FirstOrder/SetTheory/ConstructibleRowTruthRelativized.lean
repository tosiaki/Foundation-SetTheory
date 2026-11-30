module

public import Foundation.FirstOrder.SetTheory.ConstructibleRowTruthFresh
public import Foundation.FirstOrder.SetTheory.InternalSetRelativizedBinderTransportStep
public import Foundation.FirstOrder.SetTheory.InternalSetExistentialTupleOpening

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Shifting an open specialization acts pointwise on *both* supplied maps.
The formula, depth and domain of source free names may all be nonstandard. -/
theorem internalSetSyntacticShift_subst_on {D n p b f : V} (hp : IsInternalSetFormula D n p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) (hf : f ∈ internalSetTerms (ω : V) (0 : V) ^ D) :
    internalSetSyntacticShift (internalSetSubst (ω : V) 0 b f p) =
      internalSetSubst (ω : V) 0 (internalSetFreeShiftTuple b) (internalSetFreeShiftTuple f) p := by
  apply internalSetSubst_comp (D₁ := D) (D₂ := (ω : V)) (D₃ := D) hp
  exact ⟨zero_mem_ω,zero_mem_ω,zero_mem_ω,hb,hf,(IsInternalAssignment.empty _).2,
    internalSetFreeShiftMap_mem_function,internalSetFreeShiftTuple_mem_function hb,
    internalSetFreeShiftTuple_mem_function hf,subset_refl _,subset_refl _,subset_refl _,
    fun _ hi ↦ (internalSetFreeShiftTuple_value hb hi).symm,fun _ hi ↦ (internalSetFreeShiftTuple_value hf hi).symm⟩

namespace SetSatisfactionNode
local notation "Term" => IsInternalSetTerm (ω : V) (0 : V)
local notation "EqIn" => InternalSetSignedEquivalenceIn (internalSetZFAxioms : V)
local notation "z" => internalSetFvar (0 : V)
local notation "sf" => internalSetTermFreeShift
local notation "sm" => internalSetFreeShiftTuple
local notation "sp" => internalSetSyntacticShift

/-- The binary case in a formula-induction proof. The recursive calls now
use the actual shifted free and bound maps, not a shift of an induction goal.
The native parent on the right is literally its specialized relativization. -/
theorem rowTruth_binary_relativized {Γ a ca ε A v p cp ct cu D n b f G x y : V} (disjunction : Bool)
    (ha : a ∈ (ω : V)) (hca : internalSetHFDecode ca = a)
    (hε : Term ε) (hA : Term A) (hv : Term v) (hp : Term p)
    (hNA : RowHFNameIn Γ A ca) (hNP : RowHFNameIn Γ p cp)
    (hr : rank (internalSetHFDecode cp) ∈ a)
    (he : internalSetHFDecode cp = (if disjunction then internalSetOr else internalSetAnd) x y)
    (hx : IsInternalSetFormula D n x) (hy : IsInternalSetFormula D n y)
    (hct : internalSetHFDecode ct = x) (hcu : internalSetHFDecode cu = y)
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) (hf : f ∈ internalSetTerms (ω : V) (0 : V) ^ D)
    (ih : let Δ := rowHFGuard cu (rowHFGuard ct Γ)
      RowHFNameIn Δ (sf (sf A)) ca → RowHFNameIn Δ (sf z) ct → RowHFNameIn Δ z cu →
      EqIn Δ (constructibleRowTruth a (sf (sf ε)) (sf (sf v)) (sf z))
        (internalSetSubst (ω : V) 0 (sm (sm b)) (sm (sm f)) (internalSetRelativize G x)) ∧
      EqIn Δ (constructibleRowTruth a (sf (sf ε)) (sf (sf v)) z)
        (internalSetSubst (ω : V) 0 (sm (sm b)) (sm (sm f)) (internalSetRelativize G y))) :
    EqIn Γ (constructibleRowTruth a ε v p) (internalSetSubst (ω : V) 0 b f (internalSetRelativize G (internalSetHFDecode cp))) := by
  have he' := he
  rw [← hct,← hcu] at he'
  have hg := hG.mono_free (empty_subset D)
  have hs {q : V} (hq : IsInternalSetFormula D n q) :
      sp (sp (internalSetSubst (ω : V) 0 b f (internalSetRelativize G q))) =
        internalSetSubst (ω : V) 0 (sm (sm b)) (sm (sm f)) (internalSetRelativize G q) :=
    (congrArg sp (internalSetSyntacticShift_subst_on (hq.relativize hg) hb hf)).trans
      (internalSetSyntacticShift_subst_on (hq.relativize hg) (internalSetFreeShiftTuple_mem_function hb) (internalSetFreeShiftTuple_mem_function hf))
  have H := rowTruth_binary disjunction ha hca hε hA hv hp hNA hNP hr he'
    ((hx.relativize hg).subst zero_mem_ω hb hf) ((hy.relativize hg).subst zero_mem_ω hb hf)
    (by dsimp only; intro hN hL hR; rw [hs hx,hs hy]; exact ih hN hL hR)
  rw [he]
  cases disjunction
  · rw [if_neg (by decide : ¬ (false = true)),internalSetRelativize_and,internalSetSubst,internalSetSubstAt_and zero_mem_ω]
    exact H
  · rw [if_pos rfl,internalSetRelativize_or,internalSetSubst,internalSetSubstAt_or zero_mem_ω]
    exact H

end SetSatisfactionNode
end LO.FirstOrder.SetTheory
