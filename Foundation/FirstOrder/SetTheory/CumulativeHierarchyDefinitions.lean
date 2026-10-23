module

public import Foundation.FirstOrder.SetTheory.RecursionDefinitions
public import Foundation.FirstOrder.SetTheory.CumulativeHierarchy

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Fixed output-first formula for hierarchy values at ordinal inputs.
The non-ordinal default of cumulativeHierarchy is deliberately excluded. -/
def IsCumulativeHierarchyValue.dfn : Semisentence ℒₛₑₜ 2 :=
  IsOrdinal.IsTransfiniteRecursionValue.dfn
    (IsOrdinal.SuccLimitRecursionStep.dfn isEmpty power.dfn)

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Hierarchy values are used only with the explicit ordinal guard. -/
def IsCumulativeHierarchyValue (y α : V) : Prop :=
  IsOrdinal α ∧ y = cumulativeHierarchy α

theorem IsCumulativeHierarchyValue.ordinal {y α : V}
    (h : IsCumulativeHierarchyValue y α) : IsOrdinal α := h.1

theorem IsCumulativeHierarchyValue.eq {y α : V}
    (h : IsCumulativeHierarchyValue y α) : y = cumulativeHierarchy α := h.2

variable [V ⊧ₘ* 𝗭𝗙]

instance IsCumulativeHierarchyValue.defined :
    ℒₛₑₜ-relation[V] IsCumulativeHierarchyValue via IsCumulativeHierarchyValue.dfn := by
  letI hEmpty : ℒₛₑₜ-function₀[V] (∅ : V) via isEmpty :=
    ⟨fun v ↦ by simp [isEmpty_iff_eq_empty]⟩
  have hDefined : ℒₛₑₜ-relation[V]
      (IsOrdinal.IsTransfiniteRecursionValue (IsOrdinal.SuccLimitRecursionStep (∅ : V) power))
      via IsCumulativeHierarchyValue.dfn := by
    unfold IsCumulativeHierarchyValue.dfn
    infer_instance
  exact ⟨fun v ↦ by
    simpa only [IsCumulativeHierarchyValue, IsOrdinal.IsTransfiniteRecursionValue,
      cumulativeHierarchy] using hDefined.iff v⟩

instance IsCumulativeHierarchyValue.definable :
    ℒₛₑₜ-relation[V] IsCumulativeHierarchyValue :=
  IsCumulativeHierarchyValue.defined.to_definable

omit [V ⊧ₘ* 𝗭𝗙] in
theorem existsUnique_isCumulativeHierarchyValue {α : V} (hα : IsOrdinal α) :
    ∃! y, IsCumulativeHierarchyValue y α :=
  ⟨cumulativeHierarchy α, ⟨hα, rfl⟩, fun _ hy ↦ hy.2⟩

end LO.FirstOrder.SetTheory
