module

public import Foundation.FirstOrder.SetTheory.InternalGodelBasicEnumerationCertificates
public import Foundation.FirstOrder.SetTheory.InternalGodelLiftedEnumerationCertificates
public import Foundation.FirstOrder.SetTheory.InternalSetHFFunctionBounds

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A supplied native term map with native finite arity is HF from
pointwise term-code bounds. No whole term carrier, external enumeration
of the native domain, or family of chosen rank witnesses is needed.
This also handles arity zero without requiring a valid context. -/
theorem internalSetTypedTermMap_mem_cumulativeHierarchy_omega
    {X n k t : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (hk : k ∈ (ω : V)) (ht : t ∈ internalSetTerms X n ^ k) :
    t ∈ cumulativeHierarchy (ω : V) := by
  have hDomain : domain t ∈ cumulativeHierarchy (ω : V) := by
    rw [domain_eq_of_mem_function ht]
    exact mem_cumulativeHierarchy_omega_of_mem_omega hk
  apply (IsFunction.of_mem ht).mem_cumulativeHierarchy_of_finite_domain
    isLimitOrdinal_omega hDomain (isFinite_of_mem_cumulativeHierarchy_omega hDomain)
  intro i hi
  have hik : i ∈ k := by simpa only [domain_eq_of_mem_function ht] using hi
  have hTerm : IsInternalSetTerm X n (t ‘ i) :=
    mem_internalSetTerms.mp
      (range_subset_of_mem_function ht _ (value_mem_range ht hik))
  exact hTerm.mem_cumulativeHierarchy_omega_of_free_codes
    (fun x hx ↦ (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive X hX x hx)

/-- A finite syntax-production contract for an explicit element
enumerator. The matrix is data, in the order y,X,n,t,p,C.
Raw soundness and outer-support monotonicity have no typing guard.
Actual HF completeness retains the inherited whole-X HF premise and
full native source grammar; no semantic operation F is part of the data. -/
structure IsInternalSetEnumeratorProduction (k : V)
    (E : V → V → V → V → V) (φ : Semisentence ℒₛₑₜ 6) : Prop where
  bounded : IsMembershipBounded φ
  sound : ∀ {y X n t p C : V}, (V ⊧/![y,X,n,t,p,C] φ) → y = E X n t p
  mono : ∀ {y X n t p C D : V}, C ⊆ D →
    (V ⊧/![y,X,n,t,p,C] φ) → (V ⊧/![y,X,n,t,p,D] φ)
  complete : ∀ {X n t p : V}, X ∈ cumulativeHierarchy (ω : V) →
    t ∈ internalSetTerms X n ^ k → IsInternalSetFormula X (succ n) p →
    E X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V), V ⊧/![E X n t p,X,n,t,p,C] φ

namespace IsInternalSetEnumeratorProduction
variable {k : V} {E : V → V → V → V → V} {φ : Semisentence ℒₛₑₜ 6}

theorem value_mem (hE : IsInternalSetEnumeratorProduction k E φ)
    {X n t p : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (hp : IsInternalSetFormula X (succ n) p) :
    E X n t p ∈ cumulativeHierarchy (ω : V) :=
  (hE.complete hX ht hp).1

theorem exists_hf (hE : IsInternalSetEnumeratorProduction k E φ)
    {X n t p : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (hp : IsInternalSetFormula X (succ n) p) :
    ∃ C ∈ cumulativeHierarchy (ω : V), V ⊧/![E X n t p,X,n,t,p,C] φ :=
  (hE.complete hX ht hp).2

theorem eq_iff_hf_certificate (hE : IsInternalSetEnumeratorProduction k E φ)
    {X n t p : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (hp : IsInternalSetFormula X (succ n) p)
    (y : V) :
    y = E X n t p ↔
      ∃ C ∈ cumulativeHierarchy (ω : V), V ⊧/![y,X,n,t,p,C] φ := by
  constructor
  · rintro rfl
    exact hE.exists_hf hX ht hp
  · rintro ⟨C,_hC,h⟩
    exact hE.sound h

end IsInternalSetEnumeratorProduction

theorem internalGodelDoubletonEnumeration_production :
    IsInternalSetEnumeratorProduction (2 : V) internalGodelDoubletonEnumeration
      boundedInternalGodelDoubletonEnumerationWitness := by
  refine ⟨boundedInternalGodelDoubletonEnumerationWitness_membershipBounded,
    fun h ↦ boundedInternalGodelDoubletonEnumerationWitness_sound h,
    fun hCD h ↦ boundedInternalGodelDoubletonEnumerationWitness_mono_support hCD h,?_⟩
  intro X n t p hX ht hp
  exact ⟨internalGodelDoubletonEnumeration_mem_cumulativeHierarchy_omega hX ht hp,
    exists_hf_boundedInternalGodelDoubletonEnumerationWitness hX ht hp⟩

/-- The shared polarity template gives both clipping instances. -/
theorem internalGodelSubsetEnumeration_production (positive : Bool) :
    IsInternalSetEnumeratorProduction (2 : V) (internalGodelSubsetEnumeration positive)
      (boundedInternalGodelSubsetEnumerationWitness positive) := by
  refine ⟨boundedInternalGodelSubsetEnumerationWitness_membershipBounded positive,
    fun h ↦ boundedInternalGodelSubsetEnumerationWitness_sound positive h,
    fun hCD h ↦ boundedInternalGodelSubsetEnumerationWitness_mono_support positive hCD h,?_⟩
  intro X n t p hX ht hp
  have htHF := internalSetTypedTermMap_mem_cumulativeHierarchy_omega hX (ofNat_mem_ω 2) ht
  have hpHF := hp.mem_cumulativeHierarchy_omega_of_free_codes
    (fun x hx ↦ (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive X hX x hx)
  exact ⟨internalGodelSubsetEnumeration_mem_cumulativeHierarchy_omega positive htHF hpHF,
    exists_hf_boundedInternalGodelSubsetEnumerationWitness positive htHF hpHF⟩

theorem internalGodelDiffEnumeration_production :
    IsInternalSetEnumeratorProduction (2 : V) internalGodelDiffEnumeration
      (boundedInternalGodelSubsetEnumerationWitness false) :=
  internalGodelSubsetEnumeration_production false

theorem internalGodelInterEnumeration_production :
    IsInternalSetEnumeratorProduction (2 : V) internalGodelInterEnumeration
      (boundedInternalGodelSubsetEnumerationWitness true) :=
  internalGodelSubsetEnumeration_production true

theorem internalGodelSUnionEnumeration_production :
    IsInternalSetEnumeratorProduction (1 : V) internalGodelSUnionEnumeration
      boundedInternalGodelSUnionEnumerationWitness := by
  refine ⟨boundedInternalGodelSUnionEnumerationWitness_membershipBounded,
    fun h ↦ boundedInternalGodelSUnionEnumerationWitness_sound h,
    fun hCD h ↦ boundedInternalGodelSUnionEnumerationWitness_mono_support hCD h,?_⟩
  intro X n t p hX ht hp
  exact ⟨internalGodelSUnionEnumeration_mem_cumulativeHierarchy_omega hX ht hp,
    exists_hf_boundedInternalGodelSUnionEnumerationWitness hX ht hp⟩

theorem internalGodelDomainEnumeration_production :
    IsInternalSetEnumeratorProduction (1 : V) internalGodelDomainEnumeration
      boundedInternalGodelDomainEnumerationWitness := by
  refine ⟨boundedInternalGodelDomainEnumerationWitness_membershipBounded,
    fun h ↦ boundedInternalGodelDomainEnumerationWitness_sound h,
    fun hCD h ↦ boundedInternalGodelDomainEnumerationWitness_mono_support hCD h,?_⟩
  intro X n t p hX ht hp
  exact ⟨internalGodelDomainEnumeration_mem_cumulativeHierarchy_omega hX ht hp,
    exists_hf_boundedInternalGodelDomainEnumerationWitness hX ht hp⟩

end LO.FirstOrder.SetTheory
