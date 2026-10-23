module

public import Foundation.FirstOrder.SetTheory.InternalSetSubstHistoryBounds
public import Foundation.FirstOrder.SetTheory.InternalSetHFCertifiedSupport

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Fully bounded sparse substitution verification, including an actual
decoder certificate that the transitive support is HF. Root arguments:
y,s,p,k,h,A,B,C,c,D,E,g. Only requested formula/depth rows are stored. -/
def boundedInternalSetSubstWitness : Semisentence ℒₛₑₜ 12 :=
  boundedHFDecodeWitness.subst ![#7,#8,#9,#10,#11] ⋏
    boundedInternalSetSubstHistory.subst ![#4,#1,#5,#6,#7] ⋏
    membershipBex #7 (boundedPairMemGraph #5 #3 #0 ⋏ boundedPairMemGraph #0 #4 #1)

theorem boundedInternalSetSubstWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetSubstWitness :=
  .and (boundedHFDecodeWitness_membershipBounded.subst _)
    (.and (boundedInternalSetSubstHistory_membershipBounded.subst _)
      (.bex #7 (.and (boundedPairMemGraph_membershipBounded _ _ _)
        (boundedPairMemGraph_membershipBounded _ _ _))))

/-- The graph has certified HF seed/formula domain and native-natural
depth. It does not redefine the old total substitution off that domain.
Its eight leading unrestricted existentials are not membership bounds. -/
def internalSetSubstCertificateGraph : Semisentence ℒₛₑₜ 4 :=
  ∃⁰ ∃⁰ ∃⁰ ∃⁰ ∃⁰ ∃⁰ ∃⁰ ∃⁰
    boundedInternalSetSubstWitness.subst ![#8,#9,#10,#11,#7,#6,#5,#4,#3,#2,#1,#0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_cons (t : Semiterm ℒₛₑₜ ξ n)
    (v : Fin j → Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((t :> v) i).valm V e ε) =
      (t.valm V e ε :> fun i ↦ (v i).valm V e ε) := by
  funext i
  cases i using Fin.cases <;> rfl

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_empty (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((![] : Fin 0 → Semiterm ℒₛₑₜ ξ n) i).valm V e ε) = ![] :=
  Subsingleton.elim _ _

theorem eval_boundedInternalSetSubstWitness_iff (e : Fin 12 → V) :
    V ⊧/e boundedInternalSetSubstWitness ↔
      (V ⊧/![e 7,e 8,e 9,e 10,e 11] boundedHFDecodeWitness) ∧
        (V ⊧/![e 4,e 1,e 5,e 6,e 7] boundedInternalSetSubstHistory) ∧
          ∃ r ∈ e 7, ⟨e 2,r⟩ₖ ∈ e 4 ∧ ⟨e 3,e 0⟩ₖ ∈ r := by
  simp [boundedInternalSetSubstWitness,Matrix.constant_eq_singleton]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
theorem eval_internalSetSubstCertificateGraph_iff_witness (e : Fin 4 → V) :
    V ⊧/e internalSetSubstCertificateGraph ↔
      ∃ h A B C c D E g, V ⊧/![e 0,e 1,e 2,e 3,h,A,B,C,c,D,E,g]
        boundedInternalSetSubstWitness := by
  simp [internalSetSubstCertificateGraph,Matrix.constant_eq_singleton]

variable [V ⊧ₘ* 𝗭𝗙]

/-- Soundness uses only the finite support certificate actually present
in the bounded matrix. Inputs and auxiliary graphs may otherwise be raw. -/
theorem boundedInternalSetSubstWitness_sound {y s p k h A B C c D E g : V}
    (hAccept : V ⊧/![y,s,p,k,h,A,B,C,c,D,E,g] boundedInternalSetSubstWitness) :
    s ∈ cumulativeHierarchy (ω : V) ∧ p ∈ cumulativeHierarchy (ω : V) ∧
      k ∈ (ω : V) ∧ y = internalSetSubstPackedAt s k p := by
  obtain ⟨hDecode,hHistory,r,_hr,hpr,hky⟩ :=
    (eval_boundedInternalSetSubstWitness_iff _).mp hAccept
  have hCHF := boundedHFDecodeWitness_output_mem_cumulativeHierarchy_omega hDecode
  have hGraph := boundedInternalSetSubstHistory_sound hCHF hHistory
  have hsC : s ∈ C := ((eval_boundedInternalSetSubstHistory_iff _).mp hHistory).2.2.2.1
  have hp : p ∈ domain h := mem_domain_of_kpair_mem hpr
  have hr : h ‘ p = r := value_eq_of_kpair_mem hGraph.1.1.mem_function hpr
  have hk : k ∈ domain (h ‘ p) := mem_domain_of_kpair_mem (hr.symm ▸ hky)
  exact ⟨(cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive C hCHF s hsC,
    hGraph.2.1 p hp,hGraph.2.2 p hp k hk,hGraph.row_pair_eq hpr hky⟩

/-- Every HF seed/formula and native finite depth has HF witnesses for
all eight auxiliaries of the literal bounded substitution checker.
The proof never constructs an entire omega-indexed substitution table. -/
theorem exists_hf_boundedInternalSetSubstWitness {s p k : V}
    (hs : s ∈ cumulativeHierarchy (ω : V))
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V)) :
    ∃ h ∈ cumulativeHierarchy (ω : V), ∃ A ∈ cumulativeHierarchy (ω : V),
      ∃ B ∈ cumulativeHierarchy (ω : V), ∃ C ∈ cumulativeHierarchy (ω : V),
        ∃ c ∈ cumulativeHierarchy (ω : V), ∃ D ∈ cumulativeHierarchy (ω : V),
          ∃ E ∈ cumulativeHierarchy (ω : V), ∃ g ∈ cumulativeHierarchy (ω : V),
            V ⊧/![internalSetSubstPackedAt s k p,s,p,k,h,A,B,C,c,D,E,g]
              boundedInternalSetSubstWitness := by
  obtain ⟨h,hhHF,hh,r,hpr,hky⟩ := exists_hf_internalSetSubstSparseGraph hs hp hk
  obtain ⟨A,hA,B,hB,C,hC,hHistory⟩ := exists_hf_boundedInternalSetSubstHistory hs hh hhHF
  obtain ⟨c,hc,D,hD,E,hE,g,hg,hDecode⟩ := exists_hf_boundedHFMembershipWitness hC
  have hIndexed : V ⊧/![h,A,B,C] boundedIndexedFunction :=
    ((eval_boundedInternalSetSubstHistory_iff _).mp hHistory).2.2.2.2.1
  have hrC : r ∈ C := (boundedIndexedFunction_actual_row hIndexed hpr).2.1
  refine ⟨h,hhHF,A,hA,B,hB,C,hC,c,hc,D,hD,E,hE,g,hg,?_⟩
  exact (eval_boundedInternalSetSubstWitness_iff _).mpr
    ⟨hDecode,hHistory,r,hrC,hpr,hky⟩

theorem internalSetSubstPackedAt_eq_iff_hf_bounded_certificate {s p k : V}
    (hs : s ∈ cumulativeHierarchy (ω : V))
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V)) (y : V) :
    y = internalSetSubstPackedAt s k p ↔
      ∃ h ∈ cumulativeHierarchy (ω : V), ∃ A ∈ cumulativeHierarchy (ω : V),
        ∃ B ∈ cumulativeHierarchy (ω : V), ∃ C ∈ cumulativeHierarchy (ω : V),
          ∃ c ∈ cumulativeHierarchy (ω : V), ∃ D ∈ cumulativeHierarchy (ω : V),
            ∃ E ∈ cumulativeHierarchy (ω : V), ∃ g ∈ cumulativeHierarchy (ω : V),
              V ⊧/![y,s,p,k,h,A,B,C,c,D,E,g] boundedInternalSetSubstWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetSubstWitness hs hp hk
  · rintro ⟨h,_hh,A,_hA,B,_hB,C,_hC,c,_hc,D,_hD,E,_hE,g,_hg,hAccept⟩
    exact (boundedInternalSetSubstWitness_sound hAccept).2.2.2

@[simp] theorem eval_internalSetSubstCertificateGraph_iff (e : Fin 4 → V) :
    V ⊧/e internalSetSubstCertificateGraph ↔
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ e 2 ∈ cumulativeHierarchy (ω : V) ∧
        e 3 ∈ (ω : V) ∧ e 0 = internalSetSubstPackedAt (e 1) (e 3) (e 2) := by
  rw [eval_internalSetSubstCertificateGraph_iff_witness]
  constructor
  · rintro ⟨h,A,B,C,c,D,E,g,hAccept⟩
    exact boundedInternalSetSubstWitness_sound hAccept
  · rintro ⟨hs,hp,hk,hy⟩
    obtain ⟨h,_hh,A,_hA,B,_hB,C,_hC,c,_hc,D,_hD,E,_hE,g,_hg,hAccept⟩ :=
      exists_hf_boundedInternalSetSubstWitness hs hp hk
    exact ⟨h,A,B,C,c,D,E,g,hy.symm ▸ hAccept⟩

/-- A guarded relation, not a total replacement for the old fixed graph. -/
instance internalSetSubstCertificateGraph.defined :
    ℒₛₑₜ-relation₄[V] (fun y s p k ↦
      s ∈ cumulativeHierarchy (ω : V) ∧ p ∈ cumulativeHierarchy (ω : V) ∧
        k ∈ (ω : V) ∧ y = internalSetSubstPackedAt s k p) via internalSetSubstCertificateGraph :=
  ⟨eval_internalSetSubstCertificateGraph_iff⟩

theorem eval_internalSetSubstCertificateGraph_iff_original {y s p k : V}
    (hs : s ∈ cumulativeHierarchy (ω : V))
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V)) :
    V ⊧/![y,s,p,k] internalSetSubstCertificateGraph ↔
      V ⊧/![y,s,k,p] internalSetSubstPackedAt.dfn := by
  simp [hs,hp,hk]

end LO.FirstOrder.SetTheory

