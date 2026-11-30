module

public import Foundation.FirstOrder.SetTheory.InternalSetPrefixSubstitutionCertificates

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- The unchanged body-lift program is the fixed prefix substitution
which keeps the distinguished variable and inserts k variables after it.
Arguments are output, free names, native tail context, source, support. -/
def boundedInternalSetBodyLiftWitness (k : ℕ) : Semisentence ℒₛₑₜ 5 :=
  boundedInternalSetPrefixSubstitutionWitness (fun _ : Fin 1 ↦ (0 : Fin (k+1)))

theorem boundedInternalSetBodyLiftWitness_membershipBounded (k : ℕ) :
    IsMembershipBounded (boundedInternalSetBodyLiftWitness k) :=
  boundedInternalSetPrefixSubstitutionWitness_membershipBounded _

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Enlarging the outer support leaves the actual prefix map, source
parse and sparse substitution witnesses unchanged. -/
theorem boundedInternalSetBodyLiftWitness_mono_support (k : ℕ)
    {y X n p C D : V} (hCD : C ⊆ D)
    (h : V ⊧/![y,X,n,p,C] (boundedInternalSetBodyLiftWitness k)) :
    V ⊧/![y,X,n,p,D] (boundedInternalSetBodyLiftWitness k) :=
  boundedInternalSetPrefixSubstitutionWitness_mono_support _ hCD h

variable [V ⊧ₘ* 𝗭𝗙]

/-- Raw acceptance determines the full unchanged syntax, not only its
evaluation or a trace on a carrier. The inherited whole-name-set HF
condition is a consequence of acceptance, not silently discarded. -/
theorem boundedInternalSetBodyLiftWitness_sound (k : ℕ)
    {y X n p C : V}
    (h : V ⊧/![y,X,n,p,C] (boundedInternalSetBodyLiftWitness k)) :
    X ∈ cumulativeHierarchy (ω : V) ∧ n ∈ (ω : V) ∧
      IsInternalSetFormula X (succ n) p ∧ y = internalSetBoundedBodyLift k X n p := by
  simpa only [internalSetNativeContext,internalSetBoundedBodyLift] using
    boundedInternalSetPrefixSubstitutionWitness_sound
      (fun _ : Fin 1 ↦ (0 : Fin (k+1))) h

theorem boundedInternalSetBodyLiftWitness_output_formula (k : ℕ)
    {y X n p C : V}
    (h : V ⊧/![y,X,n,p,C] (boundedInternalSetBodyLiftWitness k)) :
    IsInternalSetFormula X (succ (internalSetNativeContext k n)) y := by
  simpa only [internalSetNativeContext] using
    boundedInternalSetPrefixSubstitutionWitness_output_formula
      (fun _ : Fin 1 ↦ (0 : Fin (k+1))) h

theorem boundedInternalSetBodyLiftWitness_output_bounded (k : ℕ)
    {y X n p C : V}
    (h : V ⊧/![y,X,n,p,C] (boundedInternalSetBodyLiftWitness k))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula X (succ (internalSetNativeContext k n)) y := by
  obtain ⟨_hX,hn,_hp,rfl⟩ := boundedInternalSetBodyLiftWitness_sound k h
  exact internalSetBoundedBodyLift_bounded hn hp k

/-- HF output for arbitrary native source grammar, including unbounded
quantifiers. No external induction over native source depth is used. -/
theorem internalSetBoundedBodyLift_mem_cumulativeHierarchy_omega
    (k : ℕ) {X n p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hn : n ∈ (ω : V))
    (hp : IsInternalSetFormula X (succ n) p) :
    internalSetBoundedBodyLift k X n p ∈ cumulativeHierarchy (ω : V) :=
  internalSetBoundedPrefixSubst_mem_cumulativeHierarchy_omega
    (fun _ : Fin 1 ↦ (0 : Fin (k+1))) hX hn hp

theorem exists_hf_boundedInternalSetBodyLiftWitness (k : ℕ)
    {X n p : V} (hX : X ∈ cumulativeHierarchy (ω : V)) (hn : n ∈ (ω : V))
    (hp : IsInternalSetFormula X (succ n) p) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetBoundedBodyLift k X n p,X,n,p,C]
        (boundedInternalSetBodyLiftWitness k) :=
  exists_hf_boundedInternalSetPrefixSubstitutionWitness
    (fun _ : Fin 1 ↦ (0 : Fin (k+1))) hX hn hp

theorem internalSetBoundedBodyLift_eq_iff_hf_bounded_certificate (k : ℕ)
    {X n p : V} (hX : X ∈ cumulativeHierarchy (ω : V)) (hn : n ∈ (ω : V))
    (hp : IsInternalSetFormula X (succ n) p) (y : V) :
    y = internalSetBoundedBodyLift k X n p ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y,X,n,p,C] (boundedInternalSetBodyLiftWitness k) := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetBodyLiftWitness k hX hn hp
  · rintro ⟨C,_hC,h⟩
    exact (boundedInternalSetBodyLiftWitness_sound k h).2.2.2

end LO.FirstOrder.SetTheory
