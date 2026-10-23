module

public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionDefinitions
public import Foundation.FirstOrder.SetTheory.InternalSetSequentQuantifiers

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Fixed graphs for the exact free-name operations of the Tait calculus.
Their substitution maps are explicit native sets, not external parameters. -/
def internalSetSyntacticShift.dfn : Semisentence ℒₛₑₜ 2 := f“y p.
  ∃ z, !isEmpty z ∧ !internalSetSubstPackedAt.dfn y
    (!kpair.dfn (!isω) (!kpair.dfn z (!kpair.dfn z (!internalSetFreeShiftMap.dfn)))) z p”

def internalSetSyntacticFree.dfn : Semisentence ℒₛₑₜ 2 := f“y p.
  ∃ z, !isEmpty z ∧ !internalSetSubstPackedAt.dfn y
    (!kpair.dfn (!isω) (!kpair.dfn z
      (!kpair.dfn (!internalSetBoundSingletonMap.dfn (!internalSetFvar.dfn z))
        (!internalSetFreeShiftMap.dfn)))) z p”

def internalSetSyntacticSubst.dfn : Semisentence ℒₛₑₜ 3 := f“y t p.
  ∃ z, !isEmpty z ∧ !internalSetSubstPackedAt.dfn y
    (!kpair.dfn (!isω) (!kpair.dfn z
      (!kpair.dfn (!internalSetBoundSingletonMap.dfn t) (!internalSetFreeIdentityMap.dfn)))) z p”

/-- Replacement image of a native sequent under the exact syntactic shift. -/
def internalSetShiftSequent.dfn : Semisentence ℒₛₑₜ 2 := f“Δ Γ.
  ∀ q, q ∈ Δ ↔ ∃ p ∈ Γ, !internalSetSyntacticShift.dfn q p”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

instance internalSetSyntacticShift.defined :
    ℒₛₑₜ-function₁[V] internalSetSyntacticShift via internalSetSyntacticShift.dfn :=
  ⟨fun v ↦ by simp [internalSetSyntacticShift.dfn, internalSetSyntacticShift,
    internalSetSubst, internalSetSubstAt, isEmpty_iff_eq_empty, zero_def]⟩

instance internalSetSyntacticFree.defined :
    ℒₛₑₜ-function₁[V] internalSetSyntacticFree via internalSetSyntacticFree.dfn :=
  ⟨fun v ↦ by simp [internalSetSyntacticFree.dfn, internalSetSyntacticFree,
    internalSetSubst, internalSetSubstAt, isEmpty_iff_eq_empty, zero_def]⟩

instance internalSetSyntacticSubst.defined :
    ℒₛₑₜ-function₂[V] internalSetSyntacticSubst via internalSetSyntacticSubst.dfn :=
  ⟨fun v ↦ by simp [internalSetSyntacticSubst.dfn, internalSetSyntacticSubst,
    internalSetSubst, internalSetSubstAt, isEmpty_iff_eq_empty, zero_def]⟩

instance internalSetShiftSequent.defined :
    ℒₛₑₜ-function₁[V] internalSetShiftSequent via internalSetShiftSequent.dfn :=
  ⟨fun v ↦ by
    simp [internalSetShiftSequent.dfn]
    simp [mem_ext_iff, mem_internalSetShiftSequent]⟩

end LO.FirstOrder.SetTheory
