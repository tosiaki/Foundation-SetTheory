module

public import Foundation.FirstOrder.SetTheory.SCH

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Parameter-free initial-ordinal cardinality. -/
def IsCardinal.dfn : Semisentence ℒₛₑₜ 1 := f“κ.
  !IsOrdinal.dfn κ ∧ ∀ α ∈ κ, ¬ !CardEQ.dfn α κ”

/-- The power-set formulation avoids assigning a cardinal representative
to a possibly non-well-orderable set. -/
def IsStrongLimitCardinal.dfn : Semisentence ℒₛₑₜ 1 := f“κ.
  !IsCardinal.dfn κ ∧ !isω ⊆ κ ∧
    ∀ μ ∈ κ, !IsCardinal.dfn μ → !CardLT.dfn (!power.dfn μ) κ”

/-- A fixed parameter-free formula, not an arbitrary witness to
parameter-bearing definability in a particular model. -/
def IsInaccessible.dfn : Semisentence ℒₛₑₜ 1 := f“κ.
  !IsStrongLimitCardinal.dfn κ ∧ !cofinality.dfn κ = κ ∧ κ ≠ !isω”

namespace Axiom

/-- No initial ordinal is strongly inaccessible in the injection sense. -/
def noInaccessible : Sentence ℒₛₑₜ := “∀ κ, ¬ !IsInaccessible.dfn κ”

end Axiom

def NoInaccessibleCardinals : Theory ℒₛₑₜ := {Axiom.noInaccessible}
abbrev ZermeloFraenkelNoInaccessible : Theory ℒₛₑₜ := 𝗭𝗙 + NoInaccessibleCardinals
abbrev ZermeloFraenkelChoiceNoInaccessible : Theory ℒₛₑₜ := 𝗭𝗙𝗖 + NoInaccessibleCardinals

instance : 𝗭𝗙 ⪯ ZermeloFraenkelNoInaccessible := inferInstance
instance : NoInaccessibleCardinals ⪯ ZermeloFraenkelNoInaccessible := inferInstance
instance : 𝗭𝗙𝗖 ⪯ ZermeloFraenkelChoiceNoInaccessible := inferInstance
instance : NoInaccessibleCardinals ⪯ ZermeloFraenkelChoiceNoInaccessible := inferInstance

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

instance IsCardinal.defined : ℒₛₑₜ-predicate[V] IsCardinal via IsCardinal.dfn :=
  ⟨fun v ↦ by simp [IsCardinal.dfn, IsCardinal]⟩

/-- Binary function powers and power sets give the same strong-limit
predicate, without an axiom of choice. -/
theorem isStrongLimitCardinal_iff_power {κ : V} :
    IsStrongLimitCardinal κ ↔ IsCardinal κ ∧ (ω : V) ⊆ κ ∧
      ∀ μ ∈ κ, IsCardinal μ → ℘ μ <# κ := by
  simp only [IsStrongLimitCardinal, binary_power_cardLT_iff_power]

instance IsStrongLimitCardinal.defined :
    ℒₛₑₜ-predicate[V] IsStrongLimitCardinal via IsStrongLimitCardinal.dfn :=
  ⟨fun v ↦ by
    simpa [IsStrongLimitCardinal.dfn] using
      (isStrongLimitCardinal_iff_power (κ := v 0)).symm⟩

variable [V ⊧ₘ* 𝗭𝗙]

instance IsInaccessible.defined : ℒₛₑₜ-predicate[V] IsInaccessible via IsInaccessible.dfn :=
  ⟨fun v ↦ by simp [IsInaccessible.dfn, IsInaccessible, IsRegular]⟩

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem models_noInaccessible_iff :
    V ⊧ₘ Axiom.noInaccessible ↔ ∀ κ : V, ¬ IsInaccessible κ := by
  simp [models_iff, Axiom.noInaccessible]

omit [V ⊧ₘ* 𝗭𝗙] in
@[simp] theorem models_NoInaccessibleCardinals_iff :
    V ⊧ₘ* NoInaccessibleCardinals ↔ ∀ κ : V, ¬ IsInaccessible κ := by
  simp [NoInaccessibleCardinals]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem models_zf_noInaccessible_iff :
    V ⊧ₘ* ZermeloFraenkelNoInaccessible ↔
      V ⊧ₘ* 𝗭𝗙 ∧ ∀ κ : V, ¬ IsInaccessible κ := by
  simp only [ZermeloFraenkelNoInaccessible, ModelsTheory.add_iff,
    models_NoInaccessibleCardinals_iff]

omit [V ⊧ₘ* 𝗭𝗙] in
theorem models_zfc_noInaccessible_iff :
    V ⊧ₘ* ZermeloFraenkelChoiceNoInaccessible ↔
      V ⊧ₘ* 𝗭𝗙𝗖 ∧ ∀ κ : V, ¬ IsInaccessible κ := by
  simp only [ZermeloFraenkelChoiceNoInaccessible, ModelsTheory.add_iff,
    models_NoInaccessibleCardinals_iff]

end LO.FirstOrder.SetTheory

