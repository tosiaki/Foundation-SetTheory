module

public import Foundation.FirstOrder.SetTheory.InternalSetHFDecodeBounded

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- An existential bounded-matrix presentation of native hereditary
finiteness, obtained from the verified adjunction decoder. The four
leading existential quantifiers are not themselves membership bounds. -/
def internalSetHFMembershipCertificateGraph : Semisentence ℒₛₑₜ 1 :=
  ∃⁰ ∃⁰ ∃⁰ ∃⁰ boundedHFDecodeWitness.subst ![#4,#3,#2,#1,#0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Every native HF object has a presentation and computation witnesses
which are themselves HF. Only pointwise existential witnesses are used. -/
theorem exists_hf_boundedHFMembershipWitness {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ c ∈ cumulativeHierarchy (ω : V), ∃ A ∈ cumulativeHierarchy (ω : V),
      ∃ B ∈ cumulativeHierarchy (ω : V), ∃ f ∈ cumulativeHierarchy (ω : V),
        V ⊧/![p,c,A,B,f] boundedHFDecodeWitness := by
  obtain ⟨c,hc,hDecode⟩ := exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega hp
  obtain ⟨A,hA,B,hB,f,hf,hWitness⟩ :=
    exists_hf_boundedHFDecodeWitness hc.mem_cumulativeHierarchy_omega
  exact ⟨c,hc.mem_cumulativeHierarchy_omega,A,hA,B,hB,f,hf,hDecode ▸ hWitness⟩

/-- An accepted decoder witness forces its output to be HF even if its
input or its witness sets were arbitrary native sets. -/
theorem boundedHFDecodeWitness_output_mem_cumulativeHierarchy_omega {p c A B f : V}
    (h : V ⊧/![p,c,A,B,f] boundedHFDecodeWitness) :
    p ∈ cumulativeHierarchy (ω : V) :=
  (boundedHFDecodeWitness_sound h).symm ▸ internalSetHFDecode_mem_cumulativeHierarchy_omega c

theorem mem_cumulativeHierarchy_omega_iff_boundedHFMembershipWitness (p : V) :
    p ∈ cumulativeHierarchy (ω : V) ↔
      ∃ c A B f, V ⊧/![p,c,A,B,f] boundedHFDecodeWitness := by
  constructor
  · intro hp
    obtain ⟨c,_hc,A,_hA,B,_hB,f,_hf,h⟩ := exists_hf_boundedHFMembershipWitness hp
    exact ⟨c,A,B,f,h⟩
  · rintro ⟨c,A,B,f,h⟩
    exact boundedHFDecodeWitness_output_mem_cumulativeHierarchy_omega h

@[simp] theorem eval_internalSetHFMembershipCertificateGraph_iff (e : Fin 1 → V) :
    V ⊧/e internalSetHFMembershipCertificateGraph ↔ e 0 ∈ cumulativeHierarchy (ω : V) := by
  have hEval : V ⊧/e internalSetHFMembershipCertificateGraph ↔
      ∃ c A B f, V ⊧/![e 0,c,A,B,f] boundedHFDecodeWitness := by
    simp [internalSetHFMembershipCertificateGraph]
  rw [hEval]
  exact (mem_cumulativeHierarchy_omega_iff_boundedHFMembershipWitness (e 0)).symm

instance internalSetHFMembershipCertificateGraph.defined :
    ℒₛₑₜ-predicate[V] (fun p ↦ p ∈ cumulativeHierarchy (ω : V))
      via internalSetHFMembershipCertificateGraph :=
  ⟨eval_internalSetHFMembershipCertificateGraph_iff⟩

/-- A certified support makes all its members HF. This is
useful for computations whose raw dependencies decrease rank only at
HF inputs, rather than at arbitrary malformed infinite inputs. -/
theorem boundedHFDecodeWitness_mem_support {U c A B f p : V}
    (h : V ⊧/![U,c,A,B,f] boundedHFDecodeWitness)
    (hp : p ∈ U) :
    p ∈ cumulativeHierarchy (ω : V) :=
  (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive U
    (boundedHFDecodeWitness_output_mem_cumulativeHierarchy_omega h) p hp

/-- Canonical transitive HF supports exist pointwise without a global
choice of presentations, enumerations, or support sizes. -/
theorem exists_hf_transitive_support {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ U ∈ cumulativeHierarchy (ω : V), IsTransitive U ∧ p ∈ U := by
  refine ⟨cumulativeHierarchy (succ (rank p)),?_,
    cumulativeHierarchy_isTransitive (IsOrdinal.succ (h := rank_isOrdinal p)),mem_cumulativeHierarchy_succ_rank p⟩
  exact cumulativeHierarchy_mem_cumulativeHierarchy_omega_of_mem_omega
    (ω_succ_closed (rank_mem_omega_of_mem_cumulativeHierarchy_omega hp))

end LO.FirstOrder.SetTheory
