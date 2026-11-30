module

public import Foundation.FirstOrder.SetTheory.ConstructibleRankTaggedContextQuantifiers
public import Foundation.FirstOrder.SetTheory.InternalSetHFCodeNameRefinement

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Both derivations in the signed comparison are assertions of set theory;
in particular the comparison can be the invariant of native grammar induction. -/
def InternalSetSignedEquivalenceIn.dfn : Semisentence ℒₛₑₜ 4 :=
  f“T Γ p q. !InternalSetTaitProvable.dfn T (!insert.dfn (!internalSetNeg.dfn p) (!insert.dfn q Γ)) ∧
    !InternalSetTaitProvable.dfn T (!insert.dfn (!internalSetNeg.dfn q) (!insert.dfn p Γ))”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

instance InternalSetSignedEquivalenceIn.defined :
    ℒₛₑₜ-relation₄[V] InternalSetSignedEquivalenceIn via InternalSetSignedEquivalenceIn.dfn :=
  ⟨fun e ↦ by simp [InternalSetSignedEquivalenceIn.dfn]; exact ⟨fun ⟨h,j⟩ ↦ ⟨h,j⟩,fun h ↦ ⟨h.forward,h.backward⟩⟩⟩

namespace InternalSetSignedEquivalenceIn
variable {T Γ p q a : V}

private theorem remove_named_hypothesis
    (ex : InternalSetTaitProvable T ({internalSetExs a} : V))
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a) (hp : IsInternalSetOpenFormula p)
    (hq : IsInternalSetOpenFormula q) (hΓ : IsInternalSetSequent Γ)
    (h : InternalSetTaitProvable T (insert (internalSetNeg (internalSetSyntacticShift p))
      (insert (internalSetSyntacticShift q) (insert
        (internalSetNeg (internalSetSyntacticSubst (internalSetFvar 0) a)) (internalSetShiftSequent Γ))))) :
    InternalSetTaitProvable T (insert (internalSetNeg p) (insert q Γ)) := by
  apply ex.exists_name_elim_context ha ((hΓ.insert hq).insert hp.neg)
  rw [internalSetShiftSequent_insert,internalSetShiftSequent_insert,internalSetSyntacticShift_neg hp]
  convert h using 1
  ext x
  simp [or_left_comm]

/-- A fresh name can be opened in both proof directions, and then removed.
All side formulas and both compared formulas shift together. No soundness
of the ambient native theory is used. -/
theorem eliminateName
    (ex : InternalSetTaitProvable T ({internalSetExs a} : V))
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a) (hp : IsInternalSetOpenFormula p)
    (hq : IsInternalSetOpenFormula q) (hΓ : IsInternalSetSequent Γ)
    (h : InternalSetSignedEquivalenceIn T
      (insert (internalSetNeg (internalSetSyntacticSubst (internalSetFvar 0) a)) (internalSetShiftSequent Γ))
      (internalSetSyntacticShift p) (internalSetSyntacticShift q)) :
    InternalSetSignedEquivalenceIn T Γ p q :=
  ⟨remove_named_hypothesis ex ha hp hq hΓ h.forward,remove_named_hypothesis ex ha hq hp hΓ h.backward⟩

/-- In particular, an auxiliary parameter naming a child syntax code is
local to its comparison, even if its native HF presentation is nonstandard. -/
theorem eliminateHFName (c : V) (hp : IsInternalSetOpenFormula p) (hq : IsInternalSetOpenFormula q)
    (hΓ : IsInternalSetSequent Γ)
    (h : InternalSetSignedEquivalenceIn (internalSetZFAxioms : V)
      (insert (internalSetNeg (internalSetSyntacticSubst (internalSetFvar 0) (internalSetHFName c)))
        (internalSetShiftSequent Γ)) (internalSetSyntacticShift p) (internalSetSyntacticShift q)) :
    InternalSetSignedEquivalenceIn (internalSetZFAxioms : V) Γ p q :=
  eliminateName (internalSetZFProvable_hfName_exists c) (internalSetHFName_formula c) hp hq hΓ h

end InternalSetSignedEquivalenceIn
end LO.FirstOrder.SetTheory
