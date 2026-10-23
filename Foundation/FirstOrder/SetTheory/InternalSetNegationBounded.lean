module

public import Foundation.FirstOrder.SetTheory.BoundedHFRecursion
public import Foundation.FirstOrder.SetTheory.InternalSetNegationBoundedStep

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- A literal bounded verifier for the unchanged native negation
computation on certified HF support. Root arguments are
y,p,U,A,B,f,c,D,E,g. No grammar or external standardness is assumed. -/
def boundedInternalSetNegWitness : Semisentence ℒₛₑₜ 10 :=
  boundedHFRecursionWitness boundedInternalSetNegStep boundedInternalSetNegSupport

theorem boundedInternalSetNegWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetNegWitness :=
  boundedHFRecursionWitness_membershipBounded boundedInternalSetNegStep_membershipBounded
    boundedInternalSetNegSupport_membershipBounded

/-- The new certificate graph deliberately has HF input domain. It does
not replace the original total negation operation on infinite raw sets.
Only its matrix, not its leading existential prefix, is bounded. -/
def internalSetNegCertificateGraph : Semisentence ℒₛₑₜ 2 :=
  hfRecursionCertificateGraph boundedInternalSetNegStep boundedInternalSetNegSupport

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem boundedInternalSetNegWitness_sound {y p U A B f c D E g : V}
    (h : V ⊧/![y,p,U,A,B,f,c,D,E,g] boundedInternalSetNegWitness) :
    p ∈ cumulativeHierarchy (ω : V) ∧ y = internalSetNeg p :=
  boundedHFRecursionWitness_sound boundedInternalSetNegStep boundedInternalSetNegSupport
    internalSetNegChild internalSetNegStep internalSetNegStep.definable
    (fun _ hp _ hChild ↦ internalSetNegChild_rank_lt_of_hf hp hChild)
    internalSetNegStep_isPredecessorLocal
    (fun U A B f p y _hUHF hU hAU hBU hSupport hf hp hy hStep ↦
      (eval_boundedInternalSetNegStep_iff U A B f p y hU hAU hBU hSupport hf hp hy).mp hStep) h

/-- Every native HF input, including malformed formulas or nonstandard
finite ranks, admits HF witnesses for the bounded negation checker. -/
theorem exists_hf_boundedInternalSetNegWitness {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ U ∈ cumulativeHierarchy (ω : V), ∃ A ∈ cumulativeHierarchy (ω : V),
      ∃ B ∈ cumulativeHierarchy (ω : V), ∃ f ∈ cumulativeHierarchy (ω : V),
        ∃ c ∈ cumulativeHierarchy (ω : V), ∃ D ∈ cumulativeHierarchy (ω : V),
          ∃ E ∈ cumulativeHierarchy (ω : V), ∃ g ∈ cumulativeHierarchy (ω : V),
            V ⊧/![internalSetNeg p,p,U,A,B,f,c,D,E,g] boundedInternalSetNegWitness := by
  apply exists_hf_boundedHFRecursionWitness boundedInternalSetNegStep boundedInternalSetNegSupport
    internalSetNegChild internalSetNegStep internalSetNegStep.definable
    (fun _ hx _ hChild ↦ internalSetNegChild_rank_lt_of_hf hx hChild)
    internalSetNegStep_isPredecessorLocal
    (fun _ hx ↦ internalSetNeg_mem_cumulativeHierarchy_omega hx)
    (7 : V) (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 7))
    (fun _ hn hSeed ↦ boundedInternalSetNegSupport_stage hn hSeed) ?_ hp
  intro U A B f x y _hUHF hU hAU hBU hSupport hf hLocal hx hy hxy
  apply (eval_boundedInternalSetNegStep_iff U A B f x y hU hAU hBU hSupport hf hx hy).mpr
  have hxDom : x ∈ domain f := mem_domain_of_kpair_mem hxy
  have hDomain : domain f = A := domain_eq_of_mem_function hf
  refine ⟨(value_eq_of_kpair_mem hf hxy).symm.trans
    (value_eq_of_kpair_mem hf (hLocal.2.2 x hxDom)),?_⟩
  intro q hChild
  exact hDomain ▸ hLocal.2.1 x hxDom q hChild

theorem internalSetNeg_eq_iff_hf_bounded_certificate {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (y : V) :
    y = internalSetNeg p ↔
      ∃ U ∈ cumulativeHierarchy (ω : V), ∃ A ∈ cumulativeHierarchy (ω : V),
        ∃ B ∈ cumulativeHierarchy (ω : V), ∃ f ∈ cumulativeHierarchy (ω : V),
          ∃ c ∈ cumulativeHierarchy (ω : V), ∃ D ∈ cumulativeHierarchy (ω : V),
            ∃ E ∈ cumulativeHierarchy (ω : V), ∃ g ∈ cumulativeHierarchy (ω : V),
              V ⊧/![y,p,U,A,B,f,c,D,E,g] boundedInternalSetNegWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetNegWitness hp
  · rintro ⟨U,_hU,A,_hA,B,_hB,f,_hf,c,_hc,D,_hD,E,_hE,g,_hg,h⟩
    exact (boundedInternalSetNegWitness_sound h).2

theorem eval_internalSetNeg_dfn_iff_hf_bounded_certificate {p y : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    V ⊧/![y,p] internalSetNeg.dfn ↔
      ∃ U ∈ cumulativeHierarchy (ω : V), ∃ A ∈ cumulativeHierarchy (ω : V),
        ∃ B ∈ cumulativeHierarchy (ω : V), ∃ f ∈ cumulativeHierarchy (ω : V),
          ∃ c ∈ cumulativeHierarchy (ω : V), ∃ D ∈ cumulativeHierarchy (ω : V),
            ∃ E ∈ cumulativeHierarchy (ω : V), ∃ g ∈ cumulativeHierarchy (ω : V),
              V ⊧/![y,p,U,A,B,f,c,D,E,g] boundedInternalSetNegWitness := by
  simpa using internalSetNeg_eq_iff_hf_bounded_certificate hp y

@[simp] theorem eval_internalSetNegCertificateGraph_iff (e : Fin 2 → V) :
    V ⊧/e internalSetNegCertificateGraph ↔
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ e 0 = internalSetNeg (e 1) := by
  rw [internalSetNegCertificateGraph,eval_hfRecursionCertificateGraph_iff]
  constructor
  · rintro ⟨U,A,B,f,c,D,E,g,h⟩
    exact boundedInternalSetNegWitness_sound h
  · rintro ⟨hp,hy⟩
    obtain ⟨U,_hU,A,_hA,B,_hB,f,_hf,c,_hc,D,_hD,E,_hE,g,_hg,h⟩ :=
      exists_hf_boundedInternalSetNegWitness hp
    exact ⟨U,A,B,f,c,D,E,g,hy.symm ▸ h⟩

/-- This defines a relation with an explicit HF-domain conjunct, not a
new total function on all raw native sets. -/
instance internalSetNegCertificateGraph.defined :
    ℒₛₑₜ-relation[V] (fun y p ↦ p ∈ cumulativeHierarchy (ω : V) ∧ y = internalSetNeg p)
      via internalSetNegCertificateGraph :=
  ⟨eval_internalSetNegCertificateGraph_iff⟩

theorem eval_internalSetNegCertificateGraph_iff_original {p y : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    V ⊧/![y,p] internalSetNegCertificateGraph ↔ V ⊧/![y,p] internalSetNeg.dfn := by
  simp [hp]

end LO.FirstOrder.SetTheory
