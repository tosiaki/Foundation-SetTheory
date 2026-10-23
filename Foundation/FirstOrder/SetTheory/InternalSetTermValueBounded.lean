module

public import Foundation.FirstOrder.SetTheory.BoundedSetNaturals
public import Foundation.FirstOrder.SetTheory.BoundedSetOperations
public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionBasicDefinitions
public import Foundation.FirstOrder.SetTheory.RankStageFunctionBounds

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Literal bounded checking matrix for the unchanged total term-value
operation. The final two arguments are its raw projections, not grammar
certificates or external numeral codes. Arguments: y,ε,v,t,a,b. -/
def boundedInternalSetTermValueWitness : Semisentence ℒₛₑₜ 6 :=
  boundedPi1Graph #4 #3 ⋏ (boundedPi2Graph #5 #3 ⋏
    ((boundedNumeralGraph 0 #4 ⋏ boundedValueGraph #0 #2 #5) ⋎
      (∼(boundedNumeralGraph 0 #4) ⋏ boundedValueGraph #0 #1 #5)))

theorem boundedInternalSetTermValueWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetTermValueWitness :=
  .and (boundedPi1Graph_membershipBounded _ _)
    (.and (boundedPi2Graph_membershipBounded _ _)
      (.or (.and (boundedNumeralGraph_membershipBounded _ _)
        (boundedValueGraph_membershipBounded _ _ _))
        (.and (boundedNumeralGraph_membershipBounded _ _).neg
          (boundedValueGraph_membershipBounded _ _ _))))

/-- Two existential intermediate sets; only the matrix is declared
membership-bounded. No support, functionhood, or HF premise is needed. -/
def internalSetTermValueCertificateGraph : Semisentence ℒₛₑₜ 4 :=
  ∃⁰ ∃⁰ boundedInternalSetTermValueWitness.subst ![#2,#3,#4,#5,#1,#0]

/-- Term substitution is the same total operation with its two maps in
the opposite argument order. Arguments: y,b,f,t,a,c. -/
def boundedInternalSetTermSubstWitness : Semisentence ℒₛₑₜ 6 :=
  boundedInternalSetTermValueWitness.subst ![#0,#2,#1,#3,#4,#5]

theorem boundedInternalSetTermSubstWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetTermSubstWitness :=
  boundedInternalSetTermValueWitness_membershipBounded.subst _

def internalSetTermSubstCertificateGraph : Semisentence ℒₛₑₜ 4 :=
  internalSetTermValueCertificateGraph.subst ![#0,#2,#1,#3]

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

@[simp] theorem eval_boundedInternalSetTermValueWitness_iff (e : Fin 6 → V) :
    V ⊧/e boundedInternalSetTermValueWitness ↔
      e 4 = kpair.π₁ (e 3) ∧ e 5 = kpair.π₂ (e 3) ∧
        e 0 = internalSetTermValue (e 1) (e 2) (e 3) := by
  classical
  have hEval : V ⊧/e boundedInternalSetTermValueWitness ↔
      e 4 = kpair.π₁ (e 3) ∧ e 5 = kpair.π₂ (e 3) ∧
        ((e 4 = (0 : V) ∧ e 0 = (e 2) ‘ (e 5)) ∨
          (e 4 ≠ (0 : V) ∧ e 0 = (e 1) ‘ (e 5))) := by
    simp [boundedInternalSetTermValueWitness,eval_boundedPi1Graph_iff,
      eval_boundedPi2Graph_iff,eval_boundedNumeralGraph_iff,eval_boundedValueGraph_iff]
  rw [hEval]
  unfold internalSetTermValue
  split_ifs <;> simp_all

@[simp] theorem eval_boundedInternalSetTermSubstWitness_iff (e : Fin 6 → V) :
    V ⊧/e boundedInternalSetTermSubstWitness ↔
      e 4 = kpair.π₁ (e 3) ∧ e 5 = kpair.π₂ (e 3) ∧
        e 0 = internalSetTermSubst (e 1) (e 2) (e 3) := by
  simp [boundedInternalSetTermSubstWitness,internalSetTermSubst]

@[simp] theorem eval_internalSetTermValueCertificateGraph_iff (e : Fin 4 → V) :
    V ⊧/e internalSetTermValueCertificateGraph ↔
      e 0 = internalSetTermValue (e 1) (e 2) (e 3) := by
  simp [internalSetTermValueCertificateGraph]

@[simp] theorem eval_internalSetTermSubstCertificateGraph_iff (e : Fin 4 → V) :
    V ⊧/e internalSetTermSubstCertificateGraph ↔
      e 0 = internalSetTermSubst (e 1) (e 2) (e 3) := by
  simp [internalSetTermSubstCertificateGraph,internalSetTermSubst]

instance internalSetTermValueCertificateGraph.defined :
    ℒₛₑₜ-function₃[V] internalSetTermValue via internalSetTermValueCertificateGraph :=
  ⟨eval_internalSetTermValueCertificateGraph_iff⟩

instance internalSetTermSubstCertificateGraph.defined :
    ℒₛₑₜ-function₃[V] internalSetTermSubst via internalSetTermSubstCertificateGraph :=
  ⟨eval_internalSetTermSubstCertificateGraph_iff⟩

theorem eval_internalSetTermValueCertificateGraph_iff_original (e : Fin 4 → V) :
    V ⊧/e internalSetTermValueCertificateGraph ↔ V ⊧/e internalSetTermValue.dfn := by
  simp

theorem eval_internalSetTermSubstCertificateGraph_iff_original (e : Fin 4 → V) :
    V ⊧/e internalSetTermSubstCertificateGraph ↔ V ⊧/e internalSetTermSubst.dfn := by
  simp

variable [V ⊧ₘ* 𝗭𝗙]

/-- Raw lookup stays in the same rank stage even when its index is
arbitrary or its history is malformed/nonfunctional. -/
theorem IsOrdinal.internalSetTermValue_mem_cumulativeHierarchy {κ ε v : V}
    (hκ : IsOrdinal κ) (hε : ε ∈ cumulativeHierarchy κ)
    (hv : v ∈ cumulativeHierarchy κ) (t : V) :
    internalSetTermValue ε v t ∈ cumulativeHierarchy κ := by
  classical
  unfold internalSetTermValue
  split_ifs
  · exact hκ.value_mem_cumulativeHierarchy hv _
  · exact hκ.value_mem_cumulativeHierarchy hε _

theorem IsOrdinal.internalSetTermSubst_mem_cumulativeHierarchy {κ b f : V}
    (hκ : IsOrdinal κ) (hb : b ∈ cumulativeHierarchy κ)
    (hf : f ∈ cumulativeHierarchy κ) (t : V) :
    internalSetTermSubst b f t ∈ cumulativeHierarchy κ :=
  hκ.internalSetTermValue_mem_cumulativeHierarchy hf hb t

/-- Only the raw term must be HF for these two intermediate witnesses to
be HF. The two maps and the output may still be arbitrary native sets. -/
theorem exists_hf_boundedInternalSetTermValueWitness {t : V}
    (ht : t ∈ cumulativeHierarchy (ω : V)) (ε v : V) :
    ∃ a ∈ cumulativeHierarchy (ω : V), ∃ b ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetTermValue ε v t,ε,v,t,a,b] boundedInternalSetTermValueWitness :=
  ⟨kpair.π₁ t,IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy ht,
    kpair.π₂ t,IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy ht,
    (eval_boundedInternalSetTermValueWitness_iff _).mpr ⟨rfl,rfl,rfl⟩⟩

theorem exists_hf_boundedInternalSetTermSubstWitness {t : V}
    (ht : t ∈ cumulativeHierarchy (ω : V)) (b f : V) :
    ∃ a ∈ cumulativeHierarchy (ω : V), ∃ c ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetTermSubst b f t,b,f,t,a,c] boundedInternalSetTermSubstWitness :=
  ⟨kpair.π₁ t,IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy ht,
    kpair.π₂ t,IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy ht,
    (eval_boundedInternalSetTermSubstWitness_iff _).mpr ⟨rfl,rfl,rfl⟩⟩

theorem internalSetTermValue_eq_iff_hf_bounded_certificate {t : V}
    (ht : t ∈ cumulativeHierarchy (ω : V)) (y ε v : V) :
    y = internalSetTermValue ε v t ↔
      ∃ a ∈ cumulativeHierarchy (ω : V), ∃ b ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y,ε,v,t,a,b] boundedInternalSetTermValueWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetTermValueWitness ht ε v
  · rintro ⟨a,_ha,b,_hb,h⟩
    exact ((eval_boundedInternalSetTermValueWitness_iff _).mp h).2.2

theorem internalSetTermSubst_eq_iff_hf_bounded_certificate {t : V}
    (ht : t ∈ cumulativeHierarchy (ω : V)) (y b f : V) :
    y = internalSetTermSubst b f t ↔
      ∃ a ∈ cumulativeHierarchy (ω : V), ∃ c ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y,b,f,t,a,c] boundedInternalSetTermSubstWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetTermSubstWitness ht b f
  · rintro ⟨a,_ha,c,_hc,h⟩
    exact ((eval_boundedInternalSetTermSubstWitness_iff _).mp h).2.2

end LO.FirstOrder.SetTheory
