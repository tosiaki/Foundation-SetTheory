module

public import Foundation.FirstOrder.SetTheory.RankDefinitions
public import Foundation.FirstOrder.SetTheory.RankRecursion

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- A formula for rank-recursion certificates, built from the fixed
output-first step formula. The history is restricted to all lower-rank
sets, exactly as in the existing native recursion. -/
def IsRankRecursionGraph.dfn (φ : Semisentence ℒₛₑₜ 3) : Semisentence ℒₛₑₜ 1 := f“f.
  !IsFunction.dfn f ∧
    ∀ x ∈ !domain.dfn f, ∃ A,
      !IsCumulativeHierarchyValue.dfn A (!rank.dfn x) ∧
      A ⊆ !domain.dfn f ∧
      !kpair.dfn x (!φ x (!restrict.dfn f A)) ∈ f”

/-- A uniform formula for the native rank-recursive function. No external
well-foundedness or standardness of the ambient model is assumed. -/
def rankRecursion.dfn (φ : Semisentence ℒₛₑₜ 3) : Semisentence ℒₛₑₜ 2 := f“y x.
  ∃ f, !(IsRankRecursionGraph.dfn φ) f ∧ !kpair.dfn x y ∈ f”

/-- Parameterized certificates: the parameter varies inside the same
fixed formula, rather than being encoded as an external model constant. -/
def IsRankRecursionGraph.parameterDfn (φ : Semisentence ℒₛₑₜ 4) :
    Semisentence ℒₛₑₜ 2 := f“q f.
  !IsFunction.dfn f ∧
    ∀ x ∈ !domain.dfn f, ∃ A,
      !IsCumulativeHierarchyValue.dfn A (!rank.dfn x) ∧
      A ⊆ !domain.dfn f ∧
      !kpair.dfn x (!φ q x (!restrict.dfn f A)) ∈ f”

def rankRecursion.parameterDfn (φ : Semisentence ℒₛₑₜ 4) :
    Semisentence ℒₛₑₜ 3 := f“y q x.
  ∃ f, !(IsRankRecursionGraph.parameterDfn φ) q f ∧ !kpair.dfn x y ∈ f”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

instance IsRankRecursionGraph.defined (F : V → V → V) (φ : Semisentence ℒₛₑₜ 3)
    [hF : ℒₛₑₜ-function₂[V] F via φ] :
    ℒₛₑₜ-predicate[V] (IsRankRecursionGraph F) via IsRankRecursionGraph.dfn φ :=
  ⟨fun v ↦ by
    simp [IsRankRecursionGraph.dfn, IsCumulativeHierarchyValue, rank_isOrdinal,
      IsRankRecursionGraph, forall_and]⟩

instance rankRecursion.defined (F : V → V → V) (φ : Semisentence ℒₛₑₜ 3)
    [hF : ℒₛₑₜ-function₂[V] F via φ] :
    ℒₛₑₜ-function₁[V] (rankRecursion F hF.to_definable) via rankRecursion.dfn φ :=
  ⟨fun v ↦ by
    simpa [rankRecursion.dfn] using
      (rankRecursion_eq_iff F hF.to_definable (v 1) (v 0)).symm⟩

instance IsRankRecursionGraph.parameter_defined (F : V → V → V → V)
    (φ : Semisentence ℒₛₑₜ 4) [hF : ℒₛₑₜ-function₃[V] F via φ] :
    ℒₛₑₜ-relation[V] (fun q f ↦ IsRankRecursionGraph (F q) f)
      via IsRankRecursionGraph.parameterDfn φ :=
  ⟨fun v ↦ by
    simp [IsRankRecursionGraph.parameterDfn, IsCumulativeHierarchyValue, rank_isOrdinal,
      IsRankRecursionGraph, forall_and]⟩

instance rankRecursion.parameter_defined (F : V → V → V → V)
    (φ : Semisentence ℒₛₑₜ 4) [hF : ℒₛₑₜ-function₃[V] F via φ] :
    ℒₛₑₜ-function₂[V]
      (fun q x ↦ rankRecursion (F q) (by letI := hF.to_definable; definability) x)
      via rankRecursion.parameterDfn φ :=
  ⟨fun v ↦ by
    simpa [rankRecursion.parameterDfn] using
      (rankRecursion_eq_iff (F (v 1)) (by letI := hF.to_definable; definability)
        (v 2) (v 0)).symm⟩

end LO.FirstOrder.SetTheory
