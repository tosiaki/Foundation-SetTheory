module

public import Foundation.FirstOrder.SetTheory.InternalSetEnumeratorProductionCertificates

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Production data for an explicit native syntax function on bounded
source bodies. The matrix has arguments y,X,n,t,p,C. Raw soundness and
outer-support monotonicity have no input guard. HF completeness retains
whole-X HF and actual mapHF, even when the native arity is arbitrary.
No semantic operation, output grammar or definability is part of the data. -/
structure IsInternalSetBoundedSourceProduction (k : V)
    (B : V → V → V → V → V) (φ : Semisentence ℒₛₑₜ 6) : Prop where
  bounded : IsMembershipBounded φ
  sound : ∀ {y X n t p C : V}, (V ⊧/![y,X,n,t,p,C] φ) → y = B X n t p
  mono : ∀ {y X n t p C D : V}, C ⊆ D →
    (V ⊧/![y,X,n,t,p,C] φ) → (V ⊧/![y,X,n,t,p,D] φ)
  complete : ∀ {X n t p : V}, X ∈ cumulativeHierarchy (ω : V) →
    t ∈ internalSetTerms X n ^ k → t ∈ cumulativeHierarchy (ω : V) →
    IsInternalBoundedFormula X (succ n) p →
    B X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V), V ⊧/![B X n t p,X,n,t,p,C] φ

namespace IsInternalSetBoundedSourceProduction
variable {k : V} {B : V → V → V → V → V} {φ : Semisentence ℒₛₑₜ 6}

theorem value_mem (hB : IsInternalSetBoundedSourceProduction k B φ)
    {X n t p : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (htHF : t ∈ cumulativeHierarchy (ω : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    B X n t p ∈ cumulativeHierarchy (ω : V) :=
  (hB.complete hX ht htHF hp).1

theorem exists_hf (hB : IsInternalSetBoundedSourceProduction k B φ)
    {X n t p : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (htHF : t ∈ cumulativeHierarchy (ω : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    ∃ C ∈ cumulativeHierarchy (ω : V), V ⊧/![B X n t p,X,n,t,p,C] φ :=
  (hB.complete hX ht htHF hp).2

theorem eq_iff_hf_certificate (hB : IsInternalSetBoundedSourceProduction k B φ)
    {X n t p : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (htHF : t ∈ cumulativeHierarchy (ω : V))
    (hp : IsInternalBoundedFormula X (succ n) p) (y : V) :
    y = B X n t p ↔
      ∃ C ∈ cumulativeHierarchy (ω : V), V ⊧/![y,X,n,t,p,C] φ := by
  constructor
  · rintro rfl
    exact hB.exists_hf hX ht htHF hp
  · rintro ⟨C,_hC,h⟩
    exact hB.sound h

/-- Native finite arity supplies the extra actual-map HF bound. This is
a convenience, not a restriction of the underlying production contract
to externally standard arities or a claim about arbitrary typed maps. -/
theorem complete_of_native_arity (hB : IsInternalSetBoundedSourceProduction k B φ)
    (hk : k ∈ (ω : V)) {X n t p : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k)
    (hp : IsInternalBoundedFormula X (succ n) p) :
    B X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V), V ⊧/![B X n t p,X,n,t,p,C] φ :=
  hB.complete hX ht (internalSetTypedTermMap_mem_cumulativeHierarchy_omega hX hk ht) hp

/-- The existing full-source contract implies this bounded-source one.
The converse is not asserted, and the supplied syntax function and matrix
are unchanged. The stronger producer does not need the extra mapHF guard. -/
theorem of_enumerator (hB : IsInternalSetEnumeratorProduction k B φ) :
    IsInternalSetBoundedSourceProduction k B φ := by
  refine ⟨hB.bounded,hB.sound,hB.mono,?_⟩
  intro X n t p hX ht _htHF hp
  exact hB.complete hX ht hp.formula

end IsInternalSetBoundedSourceProduction
end LO.FirstOrder.SetTheory

