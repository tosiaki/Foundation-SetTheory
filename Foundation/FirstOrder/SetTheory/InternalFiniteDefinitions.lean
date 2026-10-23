module

public import Foundation.FirstOrder.SetTheory.Cardinal

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- A fixed parameter-free formula for internal finiteness: a bijection
with an internal natural ordinal, not merely Dedekind finiteness. -/
def IsFinite.dfn : Semisentence ℒₛₑₜ 1 := f“X.
  ∃ n ∈ !isω, !CardEQ.dfn X n”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

instance IsFinite.defined : ℒₛₑₜ-predicate[V] IsFinite via IsFinite.dfn :=
  ⟨fun v ↦ by simp [IsFinite.dfn, IsFinite]⟩

end LO.FirstOrder.SetTheory
