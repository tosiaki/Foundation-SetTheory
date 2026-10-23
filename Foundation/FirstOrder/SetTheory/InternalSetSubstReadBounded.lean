module

public import Foundation.FirstOrder.SetTheory.InternalSetSubstitutionLocal
public import Foundation.FirstOrder.SetTheory.BoundedSetNaturals
public import Foundation.FirstOrder.SetTheory.BoundedSetOperations
public import Foundation.FirstOrder.SetTheory.FiniteSetQuotation

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Flat literal verifier for the actual two-level substitution reads.
Arguments: q,l,p,k,tag,payload,left,right,nextDepth. No grammar is assumed. -/
def boundedInternalSetSubstReadCore : Semisentence ℒₛₑₜ 9 :=
  boundedPi1Graph #4 #2 ⋏
    boundedPi2Graph #5 #2 ⋏
    boundedPi1Graph #6 #5 ⋏
    boundedPi2Graph #7 #5 ⋏
    boundedInsertGraph #8 #3 #3 ⋏
    (((boundedNumeralGraph 4 #4 ⋎ boundedNumeralGraph 5 #4) ⋏
        ((Semiformula.rel Language.Set.Rel.eq ![#0,#6] ⋎
          Semiformula.rel Language.Set.Rel.eq ![#0,#7]) ⋏
          Semiformula.rel Language.Set.Rel.eq ![#1,#3])) ⋎
      ((boundedNumeralGraph 6 #4 ⋎ boundedNumeralGraph 7 #4) ⋏
        (Semiformula.rel Language.Set.Rel.eq ![#0,#5] ⋏
          Semiformula.rel Language.Set.Rel.eq ![#1,#8])))

theorem boundedInternalSetSubstReadCore_membershipBounded :
    IsMembershipBounded boundedInternalSetSubstReadCore :=
  .and (boundedPi1Graph_membershipBounded _ _)
    (.and (boundedPi2Graph_membershipBounded _ _)
      (.and (boundedPi1Graph_membershipBounded _ _)
        (.and (boundedPi2Graph_membershipBounded _ _)
          (.and (boundedInsertGraph_membershipBounded _ _ _)
            (.or (.and (.or (boundedNumeralGraph_membershipBounded _ _)
              (boundedNumeralGraph_membershipBounded _ _))
              (.and (.or (.rel _ _) (.rel _ _)) (.rel _ _)))
              (.and (.or (boundedNumeralGraph_membershipBounded _ _)
                (boundedNumeralGraph_membershipBounded _ _))
                (.and (.rel _ _) (.rel _ _))))))))

/-- All five local intermediates are bounded by the supplied set U.
Arguments q,l,p,k,U. The formula/depth pair is never used as a rank. -/
def boundedInternalSetSubstReadWitness : Semisentence ℒₛₑₜ 5 :=
  membershipBex #4 (membershipBex #5 (membershipBex #6
    (membershipBex #7 (membershipBex #8
      (boundedInternalSetSubstReadCore.subst ![#5,#6,#7,#8,#4,#3,#2,#1,#0])))))

theorem boundedInternalSetSubstReadWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetSubstReadWitness :=
  .bex #4 (.bex #5 (.bex #6 (.bex #7 (.bex #8
    (boundedInternalSetSubstReadCore_membershipBounded.subst _)))))

/-- Exact existential graph of the unchanged read relation. Only the
matrix, not this leading unrestricted existential, is declared bounded. -/
def internalSetSubstReadCertificateGraph : Semisentence ℒₛₑₜ 4 :=
  ∃⁰ boundedInternalSetSubstReadWitness.subst ![#1,#2,#3,#4,#0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_cons {ξ : Type*} {n j : ℕ}
    (t : Semiterm ℒₛₑₜ ξ n) (v : Fin j → Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((t :> v) i).valm V e ε) =
      (t.valm V e ε :> fun i ↦ (v i).valm V e ε) := by
  funext i
  cases i using Fin.cases <;> rfl

omit [Nonempty V] [V ⊧ₘ* 𝗭] in
@[simp] private theorem val_terms_nil {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) :
    (fun i : Fin 0 ↦ ((![] : Fin 0 → Semiterm ℒₛₑₜ ξ n) i).valm V e ε) = ![] := by
  funext i
  exact Fin.elim0 i

@[simp] theorem eval_boundedInternalSetSubstReadCore_iff (e : Fin 9 → V) :
    V ⊧/e boundedInternalSetSubstReadCore ↔
      e 4 = kpair.π₁ (e 2) ∧ e 5 = kpair.π₂ (e 2) ∧
        e 6 = kpair.π₁ (e 5) ∧ e 7 = kpair.π₂ (e 5) ∧
          e 8 = succ (e 3) ∧ internalSetSubstRead (e 0) (e 1) (e 2) (e 3) := by
  have hEval : V ⊧/e boundedInternalSetSubstReadCore ↔
      e 4 = kpair.π₁ (e 2) ∧ e 5 = kpair.π₂ (e 2) ∧
        e 6 = kpair.π₁ (e 5) ∧ e 7 = kpair.π₂ (e 5) ∧ e 8 = succ (e 3) ∧
          (((e 4 = (4 : V) ∨ e 4 = (5 : V)) ∧
            (e 0 = e 6 ∨ e 0 = e 7) ∧ e 1 = e 3) ∨
            ((e 4 = (6 : V) ∨ e 4 = (7 : V)) ∧ e 0 = e 5 ∧ e 1 = e 8)) := by
    simp [boundedInternalSetSubstReadCore,eval_boundedPi1Graph_iff,
      eval_boundedPi2Graph_iff,eval_boundedInsertGraph_iff,eval_boundedNumeralGraph_iff,
      SetTheory.succ]
    intro _ _ _ _ _
    rfl
  rw [hEval]
  constructor <;> rintro ⟨ht,ha,hb,hc,hn,hRead⟩ <;>
    refine ⟨ht,ha,hb,hc,hn,?_⟩ <;>
    simpa only [internalSetSubstRead,ht,ha,hb,hc,hn] using hRead

@[simp] theorem eval_boundedInternalSetSubstReadWitness_iff (e : Fin 5 → V) :
    V ⊧/e boundedInternalSetSubstReadWitness ↔
      kpair.π₁ (e 2) ∈ e 4 ∧ kpair.π₂ (e 2) ∈ e 4 ∧
        kpair.π₁ (kpair.π₂ (e 2)) ∈ e 4 ∧
          kpair.π₂ (kpair.π₂ (e 2)) ∈ e 4 ∧
            succ (e 3) ∈ e 4 ∧ internalSetSubstRead (e 0) (e 1) (e 2) (e 3) := by
  simp [boundedInternalSetSubstReadWitness,Matrix.constant_eq_singleton]

theorem boundedInternalSetSubstReadWitness_sound {q l p k U : V}
    (h : V ⊧/![q,l,p,k,U] boundedInternalSetSubstReadWitness) :
    internalSetSubstRead q l p k :=
  ((eval_boundedInternalSetSubstReadWitness_iff _).mp h).2.2.2.2.2

/-- Enlarging the common container never changes the actual read. -/
theorem boundedInternalSetSubstReadWitness_mono_support {q l p k U W : V}
    (hUW : U ⊆ W) (h : V ⊧/![q,l,p,k,U] boundedInternalSetSubstReadWitness) :
    V ⊧/![q,l,p,k,W] boundedInternalSetSubstReadWitness := by
  obtain ⟨ht,ha,hb,hc,hn,hRead⟩ := (eval_boundedInternalSetSubstReadWitness_iff _).mp h
  exact (eval_boundedInternalSetSubstReadWitness_iff _).mpr
    ⟨hUW _ ht,hUW _ ha,hUW _ hb,hUW _ hc,hUW _ hn,hRead⟩

theorem exists_boundedInternalSetSubstReadWitness {q l p k : V}
    (hRead : internalSetSubstRead q l p k) :
    ∃ U, V ⊧/![q,l,p,k,U] boundedInternalSetSubstReadWitness := by
  let a : Fin 5 → V :=
    ![kpair.π₁ p,kpair.π₂ p,kpair.π₁ (kpair.π₂ p),kpair.π₂ (kpair.π₂ p),succ k]
  let U := quoteInternalFiniteSet a Finset.univ
  have hMem (i : Fin 5) : a i ∈ U :=
    mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩
  exact ⟨U,(eval_boundedInternalSetSubstReadWitness_iff _).mpr
    ⟨hMem 0,hMem 1,hMem 2,hMem 3,hMem 4,hRead⟩⟩

@[simp] theorem eval_internalSetSubstReadCertificateGraph_iff (e : Fin 4 → V) :
    V ⊧/e internalSetSubstReadCertificateGraph ↔
      internalSetSubstRead (e 0) (e 1) (e 2) (e 3) := by
  have hEval : V ⊧/e internalSetSubstReadCertificateGraph ↔
      ∃ U, V ⊧/![e 0,e 1,e 2,e 3,U] boundedInternalSetSubstReadWitness := by
    simp [internalSetSubstReadCertificateGraph,Matrix.constant_eq_singleton]
  rw [hEval]
  exact ⟨fun ⟨_,h⟩ ↦ boundedInternalSetSubstReadWitness_sound h,
    exists_boundedInternalSetSubstReadWitness⟩

instance internalSetSubstReadCertificateGraph.defined :
    ℒₛₑₜ-relation₄[V] internalSetSubstRead via internalSetSubstReadCertificateGraph :=
  ⟨eval_internalSetSubstReadCertificateGraph_iff⟩

theorem eval_internalSetSubstReadCertificateGraph_iff_original (e : Fin 4 → V) :
    V ⊧/e internalSetSubstReadCertificateGraph ↔ V ⊧/e internalSetSubstRead.dfn := by
  simp

variable [V ⊧ₘ* 𝗭𝗙]

/-- HF intermediates need HF of only the raw formula and depth, not of
the read target or any substitution seed. No choice axiom is needed. -/
theorem exists_hf_boundedInternalSetSubstReadWitness {q l p k : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ cumulativeHierarchy (ω : V))
    (hRead : internalSetSubstRead q l p k) :
    ∃ U ∈ cumulativeHierarchy (ω : V),
      V ⊧/![q,l,p,k,U] boundedInternalSetSubstReadWitness := by
  let a : Fin 5 → V :=
    ![kpair.π₁ p,kpair.π₂ p,kpair.π₁ (kpair.π₂ p),kpair.π₂ (kpair.π₂ p),succ k]
  let U := quoteInternalFiniteSet a Finset.univ
  have ht := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hp
  have ha := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hp
  have hb := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy ha
  have hc := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy ha
  have hn := isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hk hk
  have hA : ∀ i, a i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨ht,ha,hb,hc,hn,fun i ↦ Fin.elim0 i⟩
  have hU : U ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite a Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i,_hi,rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact hA i)
  have hMem (i : Fin 5) : a i ∈ U :=
    mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩
  exact ⟨U,hU,(eval_boundedInternalSetSubstReadWitness_iff _).mpr
    ⟨hMem 0,hMem 1,hMem 2,hMem 3,hMem 4,hRead⟩⟩

theorem internalSetSubstRead_iff_hf_bounded_certificate {q l p k : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ cumulativeHierarchy (ω : V)) :
    internalSetSubstRead q l p k ↔
      ∃ U ∈ cumulativeHierarchy (ω : V),
        V ⊧/![q,l,p,k,U] boundedInternalSetSubstReadWitness :=
  ⟨exists_hf_boundedInternalSetSubstReadWitness hp hk,
    fun ⟨_,_,h⟩ ↦ boundedInternalSetSubstReadWitness_sound h⟩

end LO.FirstOrder.SetTheory

