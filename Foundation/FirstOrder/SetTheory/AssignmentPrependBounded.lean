module

public import Foundation.FirstOrder.SetTheory.BoundedSetNaturals
public import Foundation.FirstOrder.SetTheory.BoundedSetOperations
public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionBasicDefinitions
public import Foundation.FirstOrder.SetTheory.InternalSetFiniteWitnessBounds

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Literal bounded checking matrix for the unchanged raw prepend.
Arguments are g,A,n,a,v,N. N is the supplied successor of n; output
rows are restricted to N×A even when n or v is malformed. -/
def boundedAssignmentPrependWitness : Semisentence ℒₛₑₜ 6 :=
  boundedInsertGraph #5 #2 #2 ⋏
    (membershipBall #0
      (membershipBex #6 (membershipBex #3 (boundedKPairGraph #2 #1 #0))) ⋏
      membershipBall #5 (membershipBall #2
        (boundedPairMemGraph #2 #1 #0 ⭤
          ((boundedNumeralGraph 0 #1 ⋏
              Semiformula.rel Language.Set.Rel.eq ![#0,#5]) ⋎
            membershipBex #4
              (boundedInsertGraph #2 #0 #0 ⋏ boundedValueGraph #1 #7 #0)))))

theorem boundedAssignmentPrependWitness_membershipBounded :
    IsMembershipBounded boundedAssignmentPrependWitness :=
  .and (boundedInsertGraph_membershipBounded _ _ _)
    (.and (.ball #0 (.bex #6 (.bex #3 (boundedKPairGraph_membershipBounded _ _ _))))
      (.ball #5 (.ball #2
        ((boundedPairMemGraph_membershipBounded _ _ _).iff
          (.or (.and (boundedNumeralGraph_membershipBounded _ _) (.rel _ _))
            (.bex #4 (.and (boundedInsertGraph_membershipBounded _ _ _)
              (boundedValueGraph_membershipBounded _ _ _))))))))

/-- The successor bound is existentially supplied. Only the checking
matrix, not this leading existential quantifier, is membership-bounded. -/
def assignmentPrependCertificateGraph : Semisentence ℒₛₑₜ 5 :=
  ∃⁰ boundedAssignmentPrependWitness.subst ![#1,#2,#3,#4,#5,#0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

@[simp] theorem eval_boundedAssignmentPrependWitness_iff (e : Fin 6 → V) :
    V ⊧/e boundedAssignmentPrependWitness ↔
      e 5 = succ (e 2) ∧ e 0 = assignmentPrepend (e 1) (e 2) (e 3) (e 4) := by
  have hEval : V ⊧/e boundedAssignmentPrependWitness ↔
      e 5 = succ (e 2) ∧
        (∀ p ∈ e 0, ∃ i ∈ e 5, ∃ y ∈ e 1, p = ⟨i,y⟩ₖ) ∧
        (∀ i ∈ e 5, ∀ y ∈ e 1,
          ⟨i,y⟩ₖ ∈ e 0 ↔
            ((i = (0 : V) ∧ y = e 3) ∨ ∃ j ∈ e 2, i = succ j ∧ y = (e 4) ‘ j)) := by
    simp [boundedAssignmentPrependWitness,eval_boundedInsertGraph_iff,
      eval_boundedKPairGraph_iff,eval_boundedNumeralGraph_iff,eval_boundedValueGraph_iff,
      SetTheory.succ]
    intros
    rfl
  rw [hEval]
  constructor
  · rintro ⟨hN,hRows,hPairs⟩
    refine ⟨hN,mem_ext_iff.mpr ?_⟩
    intro p
    constructor
    · intro hp
      obtain ⟨i,hi,y,hy,rfl⟩ := hRows p hp
      exact pair_mem_assignmentPrepend.mpr ⟨⟨hN ▸ hi,hy⟩,(hPairs i hi y hy).mp hp⟩
    · intro hp
      obtain ⟨i,hi,y,hy,rfl⟩ := mem_prod_iff.mp ((mem_sep_iff.mp hp).1)
      apply (hPairs i (hN.symm ▸ hi) y hy).mpr
      exact (pair_mem_assignmentPrepend.mp hp).2
  · rintro ⟨hN,hg⟩
    refine ⟨hN,?_,?_⟩
    · intro p hp
      rw [hg] at hp
      obtain ⟨i,hi,y,hy,he⟩ := mem_prod_iff.mp ((mem_sep_iff.mp hp).1)
      exact ⟨i,hN.symm ▸ hi,y,hy,he⟩
    · intro i hi y hy
      rw [hg,pair_mem_assignmentPrepend]
      have hiN : i ∈ succ (e 2) := hN ▸ hi
      simp only [hiN,hy,true_and]

@[simp] theorem eval_assignmentPrependCertificateGraph_iff (e : Fin 5 → V) :
    V ⊧/e assignmentPrependCertificateGraph ↔
      e 0 = assignmentPrepend (e 1) (e 2) (e 3) (e 4) := by
  simp [assignmentPrependCertificateGraph]

instance assignmentPrependCertificateGraph.defined :
    ℒₛₑₜ-function₄[V] assignmentPrepend via assignmentPrependCertificateGraph :=
  ⟨eval_assignmentPrependCertificateGraph_iff⟩

theorem eval_assignmentPrependCertificateGraph_iff_original (e : Fin 5 → V) :
    V ⊧/e assignmentPrependCertificateGraph ↔ V ⊧/e assignmentPrepend.dfn := by
  simp

variable [V ⊧ₘ* 𝗭𝗙]

/-- Only n must be HF for the sole auxiliary witness N to be HF.
The carrier, inserted value, old graph and output remain arbitrary. -/
theorem exists_hf_boundedAssignmentPrependWitness {n : V}
    (hn : n ∈ cumulativeHierarchy (ω : V)) (A a v : V) :
    ∃ N ∈ cumulativeHierarchy (ω : V),
      V ⊧/![assignmentPrepend A n a v,A,n,a,v,N] boundedAssignmentPrependWitness :=
  ⟨succ n,isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hn hn,
    (eval_boundedAssignmentPrependWitness_iff _).mpr ⟨rfl,rfl⟩⟩

theorem assignmentPrepend_eq_iff_hf_bounded_certificate {n : V}
    (hn : n ∈ cumulativeHierarchy (ω : V)) (g A a v : V) :
    g = assignmentPrepend A n a v ↔
      ∃ N ∈ cumulativeHierarchy (ω : V),
        V ⊧/![g,A,n,a,v,N] boundedAssignmentPrependWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedAssignmentPrependWitness hn A a v
  · rintro ⟨N,_hN,h⟩
    exact ((eval_boundedAssignmentPrependWitness_iff _).mp h).2

theorem eval_assignmentPrepend_dfn_iff_hf_bounded_certificate {g A n a v : V}
    (hn : n ∈ cumulativeHierarchy (ω : V)) :
    V ⊧/![g,A,n,a,v] assignmentPrepend.dfn ↔
      ∃ N ∈ cumulativeHierarchy (ω : V),
        V ⊧/![g,A,n,a,v,N] boundedAssignmentPrependWitness := by
  simpa using assignmentPrepend_eq_iff_hf_bounded_certificate hn g A a v

end LO.FirstOrder.SetTheory

