module

public import Foundation.FirstOrder.SetTheory.InternalFiniteAssignments
public import Foundation.FirstOrder.SetTheory.SetCodeNames

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- A parameter-free description of native variables. The two finite
tags are formula-named sets, not nonexistent closed terms of the language. -/
def IsInternalSetTerm.dfn : Semisentence ℒₛₑₜ 3 := f“X n t.
  n ∈ !isω ∧
    ((∃ i ∈ n, ∃ z, !((SetCodeExpr.nat 0).name) z ∧ !kpair.dfn t z i) ∨
      ∃ x ∈ X, ∃ z, !((SetCodeExpr.nat 1).name) z ∧ !kpair.dfn t z x)”

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

instance IsInternalSetTerm.defined :
    ℒₛₑₜ-relation₃[V] IsInternalSetTerm via IsInternalSetTerm.dfn :=
  ⟨fun v ↦ by simp [IsInternalSetTerm.dfn, IsInternalSetTerm,
    internalSetBvar, internalSetFvar]⟩

/-- All native terms of a specified free-name set and internally finite
bound context. The finite tags and the supplied name sets bound the set. -/
noncomputable def internalSetTerms (X n : V) : V :=
  {t ∈ (2 : V) ×ˢ (n ∪ X); IsInternalSetTerm X n t}

instance internalSetTerms.definable : ℒₛₑₜ-function₂[V] internalSetTerms := by
  have hd : ℒₛₑₜ-relation₃[V] (fun T X n ↦ ∀ t,
      t ∈ T ↔ t ∈ (2 : V) ×ˢ (n ∪ X) ∧ IsInternalSetTerm X n t) := by
    definability
  apply hd.of_iff
  intro v
  simp only [mem_ext_iff, internalSetTerms, mem_sep_iff]
  rfl

@[simp] theorem mem_internalSetTerms {X n t : V} :
    t ∈ internalSetTerms X n ↔ IsInternalSetTerm X n t := by
  constructor
  · intro h
    exact (mem_sep_iff.mp h).2
  · intro h
    apply mem_sep_iff.mpr
    refine ⟨?_, h⟩
    rcases h.2 with ⟨i, hi, rfl⟩ | ⟨x, hx, rfl⟩
    · exact kpair_mem_iff.mpr ⟨by simp, mem_union_iff.mpr (Or.inl hi)⟩
    · exact kpair_mem_iff.mpr ⟨by simp, mem_union_iff.mpr (Or.inr hx)⟩

end LO.FirstOrder.SetTheory
