module

public import Foundation.FirstOrder.SetTheory.InternalSetGuardedEliminationLocal
public import Foundation.FirstOrder.SetTheory.BoundedSetNaturals
public import Foundation.FirstOrder.SetTheory.BoundedSetOperations
public import Foundation.FirstOrder.SetTheory.BoundedSetRelations
public import Foundation.FirstOrder.SetTheory.FiniteSetQuotation

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Literal finite-production matrix for the guarded recursive reads.
Arguments q,l,p,d,tag,payload,left,right,body,nextDepth. The actual guarded
body is the third second projection, not the raw quantifier body. -/
def boundedInternalSetGuardedReadCore : Semisentence ℒₛₑₜ 10 :=
  boundedPi1Graph #4 #2 ⋏
    boundedPi2Graph #5 #2 ⋏
    boundedPi1Graph #6 #5 ⋏
    boundedPi2Graph #7 #5 ⋏
    boundedPi2Graph #8 #7 ⋏
    boundedInsertGraph #9 #3 #3 ⋏
    (((boundedNumeralGraph 4 #4 ⋎ boundedNumeralGraph 5 #4) ⋏
        ((Semiformula.rel Language.Set.Rel.eq ![#0,#6] ⋎
          Semiformula.rel Language.Set.Rel.eq ![#0,#7]) ⋏
          Semiformula.rel Language.Set.Rel.eq ![#1,#3])) ⋎
      ((boundedNumeralGraph 6 #4 ⋎ boundedNumeralGraph 7 #4) ⋏
        (Semiformula.rel Language.Set.Rel.eq ![#0,#8] ⋏
          Semiformula.rel Language.Set.Rel.eq ![#1,#9])))

theorem boundedInternalSetGuardedReadCore_membershipBounded :
    IsMembershipBounded boundedInternalSetGuardedReadCore := by
  unfold boundedInternalSetGuardedReadCore
  refine .and (boundedPi1Graph_membershipBounded _ _) ?_
  refine .and (boundedPi2Graph_membershipBounded _ _) ?_
  refine .and (boundedPi1Graph_membershipBounded _ _) ?_
  refine .and (boundedPi2Graph_membershipBounded _ _) ?_
  refine .and (boundedPi2Graph_membershipBounded _ _) ?_
  refine .and (boundedInsertGraph_membershipBounded _ _ _) ?_
  exact .or (.and (.or (boundedNumeralGraph_membershipBounded _ _)
    (boundedNumeralGraph_membershipBounded _ _))
      (.and (.or (.rel _ _) (.rel _ _)) (.rel _ _)))
    (.and (.or (boundedNumeralGraph_membershipBounded _ _)
      (boundedNumeralGraph_membershipBounded _ _)) (.and (.rel _ _) (.rel _ _)))

/-- All six actual intermediates are bounded by U. The leading container
is data, not a formula/depth rank or an implicit total history. -/
def boundedInternalSetGuardedReadWitness : Semisentence ℒₛₑₜ 5 :=
  membershipBex #4 (membershipBex #5 (membershipBex #6
    (membershipBex #7 (membershipBex #8 (membershipBex #9
      (boundedInternalSetGuardedReadCore.subst ![#6,#7,#8,#9,#5,#4,#3,#2,#1,#0]))))))

theorem boundedInternalSetGuardedReadWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetGuardedReadWitness :=
  .bex #4 (.bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9
    (boundedInternalSetGuardedReadCore_membershipBounded.subst _))))))

/-- Exact existential graph of the raw guarded read. Only its matrix,
not the leading unrestricted existential, is declared bounded. -/
def internalSetGuardedReadCertificateGraph : Semisentence ℒₛₑₜ 4 :=
  ∃⁰ boundedInternalSetGuardedReadWitness.subst ![#1,#2,#3,#4,#0]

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

@[simp] theorem eval_boundedInternalSetGuardedReadCore_iff (e : Fin 10 → V) :
    V ⊧/e boundedInternalSetGuardedReadCore ↔
      e 4 = kpair.π₁ (e 2) ∧ e 5 = kpair.π₂ (e 2) ∧
        e 6 = kpair.π₁ (e 5) ∧ e 7 = kpair.π₂ (e 5) ∧
          e 8 = kpair.π₂ (e 7) ∧ e 9 = succ (e 3) ∧
            internalSetGuardedEliminationRead (e 0) (e 1) (e 2) (e 3) := by
  have hEval : V ⊧/e boundedInternalSetGuardedReadCore ↔
      e 4 = kpair.π₁ (e 2) ∧ e 5 = kpair.π₂ (e 2) ∧
        e 6 = kpair.π₁ (e 5) ∧ e 7 = kpair.π₂ (e 5) ∧
          e 8 = kpair.π₂ (e 7) ∧ e 9 = succ (e 3) ∧
          (((e 4 = (4 : V) ∨ e 4 = (5 : V)) ∧
            (e 0 = e 6 ∨ e 0 = e 7) ∧ e 1 = e 3) ∨
            ((e 4 = (6 : V) ∨ e 4 = (7 : V)) ∧ e 0 = e 8 ∧ e 1 = e 9)) := by
    simp [boundedInternalSetGuardedReadCore,eval_boundedPi1Graph_iff,
      eval_boundedPi2Graph_iff,eval_boundedInsertGraph_iff,eval_boundedNumeralGraph_iff,
      SetTheory.succ]
    intro _ _ _ _ _ _
    rfl
  rw [hEval]
  constructor <;> rintro ⟨ht,ha,hb,hc,hd,hn,hRead⟩ <;>
    refine ⟨ht,ha,hb,hc,hd,hn,?_⟩ <;>
    simpa only [internalSetGuardedEliminationRead,ht,ha,hb,hc,hd,hn] using hRead

@[simp] theorem eval_boundedInternalSetGuardedReadWitness_iff (e : Fin 5 → V) :
    V ⊧/e boundedInternalSetGuardedReadWitness ↔
      kpair.π₁ (e 2) ∈ e 4 ∧ kpair.π₂ (e 2) ∈ e 4 ∧
        kpair.π₁ (kpair.π₂ (e 2)) ∈ e 4 ∧
          kpair.π₂ (kpair.π₂ (e 2)) ∈ e 4 ∧
            kpair.π₂ (kpair.π₂ (kpair.π₂ (e 2))) ∈ e 4 ∧
              succ (e 3) ∈ e 4 ∧
                internalSetGuardedEliminationRead (e 0) (e 1) (e 2) (e 3) := by
  simp [boundedInternalSetGuardedReadWitness,Matrix.constant_eq_singleton]

theorem boundedInternalSetGuardedReadWitness_sound {q l p k U : V}
    (h : V ⊧/![q,l,p,k,U] boundedInternalSetGuardedReadWitness) :
    internalSetGuardedEliminationRead q l p k :=
  ((eval_boundedInternalSetGuardedReadWitness_iff _).mp h).2.2.2.2.2.2

/-- Enlarging the common container never changes the actual read. -/
theorem boundedInternalSetGuardedReadWitness_mono_support {q l p k U W : V}
    (hUW : U ⊆ W) (h : V ⊧/![q,l,p,k,U] boundedInternalSetGuardedReadWitness) :
    V ⊧/![q,l,p,k,W] boundedInternalSetGuardedReadWitness := by
  obtain ⟨ht,ha,hb,hc,hd,hn,hRead⟩ := (eval_boundedInternalSetGuardedReadWitness_iff _).mp h
  exact (eval_boundedInternalSetGuardedReadWitness_iff _).mpr
    ⟨hUW _ ht,hUW _ ha,hUW _ hb,hUW _ hc,hUW _ hd,hUW _ hn,hRead⟩

theorem exists_boundedInternalSetGuardedReadWitness {q l p k : V}
    (hRead : internalSetGuardedEliminationRead q l p k) :
    ∃ U, V ⊧/![q,l,p,k,U] boundedInternalSetGuardedReadWitness := by
  let a : Fin 6 → V :=
    ![kpair.π₁ p,kpair.π₂ p,kpair.π₁ (kpair.π₂ p),kpair.π₂ (kpair.π₂ p),kpair.π₂ (kpair.π₂ (kpair.π₂ p)),succ k]
  let U := quoteInternalFiniteSet a Finset.univ
  have hMem (i : Fin 6) : a i ∈ U :=
    mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩
  exact ⟨U,(eval_boundedInternalSetGuardedReadWitness_iff _).mpr
    ⟨hMem 0,hMem 1,hMem 2,hMem 3,hMem 4,hMem 5,hRead⟩⟩

@[simp] theorem eval_internalSetGuardedReadCertificateGraph_iff (e : Fin 4 → V) :
    V ⊧/e internalSetGuardedReadCertificateGraph ↔
      internalSetGuardedEliminationRead (e 0) (e 1) (e 2) (e 3) := by
  have hEval : V ⊧/e internalSetGuardedReadCertificateGraph ↔
      ∃ U, V ⊧/![e 0,e 1,e 2,e 3,U] boundedInternalSetGuardedReadWitness := by
    simp [internalSetGuardedReadCertificateGraph,Matrix.constant_eq_singleton]
  rw [hEval]
  exact ⟨fun ⟨_,h⟩ ↦ boundedInternalSetGuardedReadWitness_sound h,
    exists_boundedInternalSetGuardedReadWitness⟩

instance internalSetGuardedReadCertificateGraph.defined :
    ℒₛₑₜ-relation₄[V] internalSetGuardedEliminationRead via internalSetGuardedReadCertificateGraph :=
  ⟨eval_internalSetGuardedReadCertificateGraph_iff⟩

theorem eval_internalSetGuardedReadCertificateGraph_iff_original (e : Fin 4 → V) :
    V ⊧/e internalSetGuardedReadCertificateGraph ↔ V ⊧/e internalSetGuardedEliminationRead.dfn := by
  simp

section HF
variable [V ⊧ₘ* 𝗭𝗙]

/-- HF intermediates need HF of only the raw formula and depth, not of
the read target or any operation seed. No object-level Choice is used. -/
theorem exists_hf_boundedInternalSetGuardedReadWitness {q l p k : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ cumulativeHierarchy (ω : V))
    (hRead : internalSetGuardedEliminationRead q l p k) :
    ∃ U ∈ cumulativeHierarchy (ω : V),
      V ⊧/![q,l,p,k,U] boundedInternalSetGuardedReadWitness := by
  let a : Fin 6 → V :=
    ![kpair.π₁ p,kpair.π₂ p,kpair.π₁ (kpair.π₂ p),kpair.π₂ (kpair.π₂ p),kpair.π₂ (kpair.π₂ (kpair.π₂ p)),succ k]
  let U := quoteInternalFiniteSet a Finset.univ
  have ht := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hp
  have ha := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hp
  have hb := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy ha
  have hc := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy ha
  have hd := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hc
  have hn := isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hk hk
  have hA : ∀ i, a i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨ht,ha,hb,hc,hd,hn,fun i ↦ Fin.elim0 i⟩
  have hU : U ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite a Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i,_hi,rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact hA i)
  have hMem (i : Fin 6) : a i ∈ U :=
    mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩
  exact ⟨U,hU,(eval_boundedInternalSetGuardedReadWitness_iff _).mpr
    ⟨hMem 0,hMem 1,hMem 2,hMem 3,hMem 4,hMem 5,hRead⟩⟩

theorem internalSetGuardedEliminationRead_iff_hf_bounded_certificate {q l p k : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ cumulativeHierarchy (ω : V)) :
    internalSetGuardedEliminationRead q l p k ↔
      ∃ U ∈ cumulativeHierarchy (ω : V),
        V ⊧/![q,l,p,k,U] boundedInternalSetGuardedReadWitness :=
  ⟨exists_hf_boundedInternalSetGuardedReadWitness hp hk,
    fun ⟨_,_,h⟩ ↦ boundedInternalSetGuardedReadWitness_sound h⟩

end HF

/-- Six actual projection/successor intermediates, whether or not a
read exists. Arguments p,d,C. This is independent of the enumerator. -/
def boundedInternalSetGuardedReadSupport : Semisentence ℒₛₑₜ 3 :=
  membershipBex #2 (membershipBex #3 (membershipBex #4
    (membershipBex #5 (membershipBex #6 (membershipBex #7
      (boundedPi1Graph #5 #6 ⋏ boundedPi2Graph #4 #6 ⋏
        boundedPi1Graph #3 #4 ⋏ boundedPi2Graph #2 #4 ⋏
          boundedPi2Graph #1 #2 ⋏ boundedInsertGraph #0 #7 #7))))))

theorem boundedInternalSetGuardedReadSupport_membershipBounded :
    IsMembershipBounded boundedInternalSetGuardedReadSupport := by
  unfold boundedInternalSetGuardedReadSupport
  refine .bex #2 (.bex #3 (.bex #4 (.bex #5 (.bex #6 (.bex #7 ?_)))))
  refine .and (boundedPi1Graph_membershipBounded _ _) ?_
  refine .and (boundedPi2Graph_membershipBounded _ _) ?_
  refine .and (boundedPi1Graph_membershipBounded _ _) ?_
  refine .and (boundedPi2Graph_membershipBounded _ _) ?_
  exact .and (boundedPi2Graph_membershipBounded _ _)
    (boundedInsertGraph_membershipBounded _ _ _)

/-- Bounded sparse read closure with actual outer and inner rows.
Arguments h,p,d,C. No absent-row default lookup counts as a read. -/
def boundedInternalSetGuardedReadClosed : Semisentence ℒₛₑₜ 4 :=
  boundedInternalSetGuardedReadSupport.subst ![#1,#2,#3] ⋏
    membershipBall #3 (membershipBall #4
      (boundedInternalSetGuardedReadWitness.subst ![#1,#0,#3,#4,#5] ➝
        membershipBex #5
          (boundedPairMemGraph #3 #2 #0 ⋏ boundedDomainMemGraph #1 #0)))

theorem boundedInternalSetGuardedReadClosed_membershipBounded :
    IsMembershipBounded boundedInternalSetGuardedReadClosed :=
  .and (boundedInternalSetGuardedReadSupport_membershipBounded.subst _)
    (.ball #3 (.ball #4 ((boundedInternalSetGuardedReadWitness_membershipBounded.subst _).imp
      (.bex #5 (.and (boundedPairMemGraph_membershipBounded _ _ _)
        (boundedDomainMemGraph_membershipBounded _ _))))))

@[simp] theorem eval_boundedInternalSetGuardedReadSupport_iff (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetGuardedReadSupport ↔
      kpair.π₁ (e 0) ∈ e 2 ∧ kpair.π₂ (e 0) ∈ e 2 ∧
        kpair.π₁ (kpair.π₂ (e 0)) ∈ e 2 ∧
          kpair.π₂ (kpair.π₂ (e 0)) ∈ e 2 ∧
            kpair.π₂ (kpair.π₂ (kpair.π₂ (e 0))) ∈ e 2 ∧ succ (e 1) ∈ e 2 := by
  simp [boundedInternalSetGuardedReadSupport,eval_boundedPi1Graph_iff,
    eval_boundedPi2Graph_iff,eval_boundedInsertGraph_iff,SetTheory.succ]

theorem boundedInternalSetGuardedReadSupport_mono {p k C D : V}
    (hCD : C ⊆ D) (h : V ⊧/![p,k,C] boundedInternalSetGuardedReadSupport) :
    V ⊧/![p,k,D] boundedInternalSetGuardedReadSupport := by
  obtain ⟨ht,ha,hb,hc,hd,hn⟩ := (eval_boundedInternalSetGuardedReadSupport_iff _).mp h
  exact (eval_boundedInternalSetGuardedReadSupport_iff _).mpr
    ⟨hCD _ ht,hCD _ ha,hCD _ hb,hCD _ hc,hCD _ hd,hCD _ hn⟩

theorem boundedInternalSetGuardedReadSupport_bounds {p k C q l : V}
    (h : V ⊧/![p,k,C] boundedInternalSetGuardedReadSupport) (hk : k ∈ C)
    (hRead : internalSetGuardedEliminationRead q l p k) : q ∈ C ∧ l ∈ C := by
  obtain ⟨_ht,_ha,hb,hc,hd,hn⟩ := (eval_boundedInternalSetGuardedReadSupport_iff _).mp h
  rcases hRead with ⟨_,hq,rfl⟩ | ⟨_,rfl,rfl⟩
  · rcases hq with rfl | rfl
    · exact ⟨hb,hk⟩
    · exact ⟨hc,hk⟩
  · exact ⟨hd,hn⟩

/-- Exact bounded semantics on raw histories. This theorem does not
assume either inner or outer functionhood. -/
theorem eval_boundedInternalSetGuardedReadClosed_iff (e : Fin 4 → V) :
    V ⊧/e boundedInternalSetGuardedReadClosed ↔
      (V ⊧/![e 1,e 2,e 3] boundedInternalSetGuardedReadSupport) ∧
        ∀ q ∈ e 3, ∀ l ∈ e 3, internalSetGuardedEliminationRead q l (e 1) (e 2) →
          ∃ r ∈ e 3, ⟨q,r⟩ₖ ∈ e 0 ∧ l ∈ domain r := by
  simp [boundedInternalSetGuardedReadClosed,eval_boundedDomainMemGraph_iff,
    eval_boundedInternalSetGuardedReadWitness_iff]
  intro ht ha hb hc hd hn
  simp_all

theorem boundedInternalSetGuardedReadClosed_sound {h p k A C : V}
    (hh : h ∈ C ^ A) (hk : k ∈ C)
    (hClosed : V ⊧/![h,p,k,C] boundedInternalSetGuardedReadClosed) :
    ∀ q l, internalSetGuardedEliminationRead q l p k → q ∈ domain h ∧ l ∈ domain (h ‘ q) := by
  obtain ⟨hSupport,hRows⟩ := (eval_boundedInternalSetGuardedReadClosed_iff _).mp hClosed
  intro q l hRead
  obtain ⟨hq,hl⟩ := boundedInternalSetGuardedReadSupport_bounds hSupport hk hRead
  obtain ⟨r,_hr,hqr,hlr⟩ := hRows q hq l hl hRead
  have hValue : h ‘ q = r := value_eq_of_kpair_mem hh hqr
  exact ⟨mem_domain_of_kpair_mem hqr,hValue.symm ▸ hlr⟩

/-- If every actual read is present, any adequate support accepts. This
also yields enlargement without claiming that arbitrary raw histories
have monotone total lookup. -/
theorem boundedInternalSetGuardedReadClosed_complete {h p k A C : V}
    (hh : h ∈ C ^ A)
    (hSupport : V ⊧/![p,k,C] boundedInternalSetGuardedReadSupport)
    (hClosed : ∀ q l, internalSetGuardedEliminationRead q l p k →
      q ∈ domain h ∧ l ∈ domain (h ‘ q)) :
    V ⊧/![h,p,k,C] boundedInternalSetGuardedReadClosed := by
  apply (eval_boundedInternalSetGuardedReadClosed_iff _).mpr
  refine ⟨hSupport,?_⟩
  intro q _hq l _hl hRead
  obtain ⟨hq,hl⟩ := hClosed q l hRead
  have hqA : q ∈ A := domain_eq_of_mem_function hh ▸ hq
  obtain ⟨r,_hrC,hqr⟩ := exists_of_mem_function hh q hqA
  have hRow : ⟨q,h ‘ q⟩ₖ ∈ h := (value_eq_of_kpair_mem hh hqr).symm ▸ hqr
  exact ⟨h ‘ q,range_subset_of_mem_function hh _ (mem_range_of_kpair_mem hRow),hRow,hl⟩

theorem exists_boundedInternalSetGuardedReadSupport (p k : V) :
    ∃ C, V ⊧/![p,k,C] boundedInternalSetGuardedReadSupport := by
  let a : Fin 6 → V :=
    ![kpair.π₁ p,kpair.π₂ p,kpair.π₁ (kpair.π₂ p),kpair.π₂ (kpair.π₂ p),kpair.π₂ (kpair.π₂ (kpair.π₂ p)),succ k]
  let C := quoteInternalFiniteSet a Finset.univ
  have hMem (i : Fin 6) : a i ∈ C :=
    mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩
  exact ⟨C,(eval_boundedInternalSetGuardedReadSupport_iff _).mpr
    ⟨hMem 0,hMem 1,hMem 2,hMem 3,hMem 4,hMem 5⟩⟩

variable [V ⊧ₘ* 𝗭𝗙]

theorem exists_hf_boundedInternalSetGuardedReadSupport {p k : V}
    (hp : p ∈ cumulativeHierarchy (ω : V))
    (hk : k ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![p,k,C] boundedInternalSetGuardedReadSupport := by
  let a : Fin 6 → V :=
    ![kpair.π₁ p,kpair.π₂ p,kpair.π₁ (kpair.π₂ p),kpair.π₂ (kpair.π₂ p),kpair.π₂ (kpair.π₂ (kpair.π₂ p)),succ k]
  let C := quoteInternalFiniteSet a Finset.univ
  have ht := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hp
  have ha := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hp
  have hb := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy ha
  have hc := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy ha
  have hd := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hc
  have hn := isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hk hk
  have hA : ∀ i, a i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨ht,ha,hb,hc,hd,hn,fun i ↦ Fin.elim0 i⟩
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite a Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i,_hi,rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact hA i)
  have hMem (i : Fin 6) : a i ∈ C :=
    mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩
  exact ⟨C,hC,(eval_boundedInternalSetGuardedReadSupport_iff _).mpr
    ⟨hMem 0,hMem 1,hMem 2,hMem 3,hMem 4,hMem 5⟩⟩


end LO.FirstOrder.SetTheory



