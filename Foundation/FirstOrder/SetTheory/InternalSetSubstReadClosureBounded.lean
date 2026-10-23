module

public import Foundation.FirstOrder.SetTheory.InternalSetSubstReadBounded
public import Foundation.FirstOrder.SetTheory.BoundedSetRelations

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- The five actual projection/successor intermediates of a read, without
requiring that any particular read exists. Arguments p,k,C. -/
def boundedInternalSetSubstReadSupport : Semisentence ℒₛₑₜ 3 :=
  membershipBex #2 (membershipBex #3 (membershipBex #4
    (membershipBex #5 (membershipBex #6
      (boundedPi1Graph #4 #5 ⋏ boundedPi2Graph #3 #5 ⋏
        boundedPi1Graph #2 #3 ⋏ boundedPi2Graph #1 #3 ⋏ boundedInsertGraph #0 #6 #6)))))

theorem boundedInternalSetSubstReadSupport_membershipBounded :
    IsMembershipBounded boundedInternalSetSubstReadSupport :=
  .bex #2 (.bex #3 (.bex #4 (.bex #5 (.bex #6
    (.and (boundedPi1Graph_membershipBounded _ _)
      (.and (boundedPi2Graph_membershipBounded _ _)
        (.and (boundedPi1Graph_membershipBounded _ _)
          (.and (boundedPi2Graph_membershipBounded _ _)
            (boundedInsertGraph_membershipBounded _ _ _)))))))))

/-- Sparse two-level read closure, with both graph rows required to
exist. Arguments h,p,k,C. The surrounding history checker supplies outer
functionhood and its row bound; no default lookup can replace a row. -/
def boundedInternalSetSubstReadClosed : Semisentence ℒₛₑₜ 4 :=
  boundedInternalSetSubstReadSupport.subst ![#1,#2,#3] ⋏
    membershipBall #3 (membershipBall #4
      (boundedInternalSetSubstReadWitness.subst ![#1,#0,#3,#4,#5] ➝
        membershipBex #5
          (boundedPairMemGraph #3 #2 #0 ⋏ boundedDomainMemGraph #1 #0)))

theorem boundedInternalSetSubstReadClosed_membershipBounded :
    IsMembershipBounded boundedInternalSetSubstReadClosed :=
  .and (boundedInternalSetSubstReadSupport_membershipBounded.subst _)
    (.ball #3 (.ball #4 ((boundedInternalSetSubstReadWitness_membershipBounded.subst _).imp
      (.bex #5 (.and (boundedPairMemGraph_membershipBounded _ _ _)
        (boundedDomainMemGraph_membershipBounded _ _))))))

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

@[simp] theorem eval_boundedInternalSetSubstReadSupport_iff (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetSubstReadSupport ↔
      kpair.π₁ (e 0) ∈ e 2 ∧ kpair.π₂ (e 0) ∈ e 2 ∧
        kpair.π₁ (kpair.π₂ (e 0)) ∈ e 2 ∧
          kpair.π₂ (kpair.π₂ (e 0)) ∈ e 2 ∧ succ (e 1) ∈ e 2 := by
  simp [boundedInternalSetSubstReadSupport,eval_boundedPi1Graph_iff,
    eval_boundedPi2Graph_iff,eval_boundedInsertGraph_iff,SetTheory.succ]

theorem boundedInternalSetSubstReadSupport_mono {p k C D : V}
    (hCD : C ⊆ D) (h : V ⊧/![p,k,C] boundedInternalSetSubstReadSupport) :
    V ⊧/![p,k,D] boundedInternalSetSubstReadSupport := by
  obtain ⟨ht,ha,hb,hc,hn⟩ := (eval_boundedInternalSetSubstReadSupport_iff _).mp h
  exact (eval_boundedInternalSetSubstReadSupport_iff _).mpr
    ⟨hCD _ ht,hCD _ ha,hCD _ hb,hCD _ hc,hCD _ hn⟩

theorem boundedInternalSetSubstReadSupport_bounds {p k C q l : V}
    (h : V ⊧/![p,k,C] boundedInternalSetSubstReadSupport) (hk : k ∈ C)
    (hRead : internalSetSubstRead q l p k) : q ∈ C ∧ l ∈ C := by
  obtain ⟨_ht,ha,hb,hc,hn⟩ := (eval_boundedInternalSetSubstReadSupport_iff _).mp h
  rcases hRead with ⟨_,hq,rfl⟩ | ⟨_,rfl,rfl⟩
  · rcases hq with rfl | rfl
    · exact ⟨hb,hk⟩
    · exact ⟨hc,hk⟩
  · exact ⟨ha,hn⟩

/-- Exact bounded semantics on raw histories. This theorem does not
assume either inner or outer functionhood. -/
theorem eval_boundedInternalSetSubstReadClosed_iff (e : Fin 4 → V) :
    V ⊧/e boundedInternalSetSubstReadClosed ↔
      (V ⊧/![e 1,e 2,e 3] boundedInternalSetSubstReadSupport) ∧
        ∀ q ∈ e 3, ∀ l ∈ e 3, internalSetSubstRead q l (e 1) (e 2) →
          ∃ r ∈ e 3, ⟨q,r⟩ₖ ∈ e 0 ∧ l ∈ domain r := by
  simp [boundedInternalSetSubstReadClosed,eval_boundedDomainMemGraph_iff,
    eval_boundedInternalSetSubstReadWitness_iff]
  intro ht ha hb hc hn
  simp_all

theorem boundedInternalSetSubstReadClosed_sound {h p k A C : V}
    (hh : h ∈ C ^ A) (hk : k ∈ C)
    (hClosed : V ⊧/![h,p,k,C] boundedInternalSetSubstReadClosed) :
    ∀ q l, internalSetSubstRead q l p k → q ∈ domain h ∧ l ∈ domain (h ‘ q) := by
  obtain ⟨hSupport,hRows⟩ := (eval_boundedInternalSetSubstReadClosed_iff _).mp hClosed
  intro q l hRead
  obtain ⟨hq,hl⟩ := boundedInternalSetSubstReadSupport_bounds hSupport hk hRead
  obtain ⟨r,_hr,hqr,hlr⟩ := hRows q hq l hl hRead
  have hValue : h ‘ q = r := value_eq_of_kpair_mem hh hqr
  exact ⟨mem_domain_of_kpair_mem hqr,hValue.symm ▸ hlr⟩

/-- If every actual read is present, any adequate support accepts. This
also yields enlargement without claiming that arbitrary raw histories
have monotone total lookup. -/
theorem boundedInternalSetSubstReadClosed_complete {h p k A C : V}
    (hh : h ∈ C ^ A)
    (hSupport : V ⊧/![p,k,C] boundedInternalSetSubstReadSupport)
    (hClosed : ∀ q l, internalSetSubstRead q l p k →
      q ∈ domain h ∧ l ∈ domain (h ‘ q)) :
    V ⊧/![h,p,k,C] boundedInternalSetSubstReadClosed := by
  apply (eval_boundedInternalSetSubstReadClosed_iff _).mpr
  refine ⟨hSupport,?_⟩
  intro q _hq l _hl hRead
  obtain ⟨hq,hl⟩ := hClosed q l hRead
  have hqA : q ∈ A := domain_eq_of_mem_function hh ▸ hq
  obtain ⟨r,_hrC,hqr⟩ := exists_of_mem_function hh q hqA
  have hRow : ⟨q,h ‘ q⟩ₖ ∈ h := (value_eq_of_kpair_mem hh hqr).symm ▸ hqr
  exact ⟨h ‘ q,range_subset_of_mem_function hh _ (mem_range_of_kpair_mem hRow),hRow,hl⟩

theorem exists_boundedInternalSetSubstReadSupport (p k : V) :
    ∃ C, V ⊧/![p,k,C] boundedInternalSetSubstReadSupport := by
  let a : Fin 5 → V :=
    ![kpair.π₁ p,kpair.π₂ p,kpair.π₁ (kpair.π₂ p),kpair.π₂ (kpair.π₂ p),succ k]
  let C := quoteInternalFiniteSet a Finset.univ
  have hMem (i : Fin 5) : a i ∈ C :=
    mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩
  exact ⟨C,(eval_boundedInternalSetSubstReadSupport_iff _).mpr
    ⟨hMem 0,hMem 1,hMem 2,hMem 3,hMem 4⟩⟩

variable [V ⊧ₘ* 𝗭𝗙]

theorem exists_hf_boundedInternalSetSubstReadSupport {p k : V}
    (hp : p ∈ cumulativeHierarchy (ω : V))
    (hk : k ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![p,k,C] boundedInternalSetSubstReadSupport := by
  let a : Fin 5 → V :=
    ![kpair.π₁ p,kpair.π₂ p,kpair.π₁ (kpair.π₂ p),kpair.π₂ (kpair.π₂ p),succ k]
  let C := quoteInternalFiniteSet a Finset.univ
  have ht := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hp
  have ha := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hp
  have hb := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy ha
  have hc := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy ha
  have hn := isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hk hk
  have hA : ∀ i, a i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨ht,ha,hb,hc,hn,fun i ↦ Fin.elim0 i⟩
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite a Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i,_hi,rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact hA i)
  have hMem (i : Fin 5) : a i ∈ C :=
    mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩
  exact ⟨C,hC,(eval_boundedInternalSetSubstReadSupport_iff _).mpr
    ⟨hMem 0,hMem 1,hMem 2,hMem 3,hMem 4⟩⟩

end LO.FirstOrder.SetTheory

