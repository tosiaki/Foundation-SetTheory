module

public import Foundation.FirstOrder.SetTheory.CumulativeHierarchyDefinitions
public import Foundation.FirstOrder.SetTheory.Rank

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- A fixed rank predicate. Only ordinal hierarchy values occur, so the
arbitrary off-ordinal default of the old recursion is not named. -/
def IsRank.dfn : Semisentence ℒₛₑₜ 2 := f“X α.
  !IsOrdinal.dfn α ∧
    (∃ A, !IsCumulativeHierarchyValue.dfn A α ∧ X ⊆ A) ∧
    ∀ β, !IsOrdinal.dfn β →
      (∃ B, !IsCumulativeHierarchyValue.dfn B β ∧ X ⊆ B) → α ⊆ β”

/-- Output-first graph of rank, uniform in every ambient ZF model. -/
def rank.dfn : Semisentence ℒₛₑₜ 2 := f“α X. !IsRank.dfn X α”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

instance IsRank.defined : ℒₛₑₜ-relation[V] IsRank via IsRank.dfn :=
  ⟨fun v ↦ by
    simp [IsRank.dfn, IsCumulativeHierarchyValue, IsRank, and_assoc]⟩

instance rank.defined : ℒₛₑₜ-function₁[V] rank via rank.dfn :=
  ⟨fun v ↦ by
    simpa [rank.dfn] using (rank_eq_iff (X := v 1) (α := v 0)).symm⟩

end LO.FirstOrder.SetTheory
