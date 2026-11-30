module

public import Foundation.FirstOrder.SetTheory.InternalSetTermShiftBounded
public import Foundation.FirstOrder.SetTheory.InternalSetFormulaConstructorsBounded
public import Foundation.FirstOrder.SetTheory.InternalSetMembershipQuantifiers
public import Foundation.FirstOrder.SetTheory.FiniteSetQuotation

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- A monotone outer container holds the transitive support of the raw
term-shift checker. The outer container need not itself be transitive. -/
def boundedInternalSetTermShiftContainerWitness : Semisentence ℒₛₑₜ 3 :=
  membershipBex #2 (boundedInternalSetTermShiftWitness.subst ![#1,#2,#0])

theorem boundedInternalSetTermShiftContainerWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetTermShiftContainerWitness :=
  .bex #2 (boundedInternalSetTermShiftWitness_membershipBounded.subst _)

/-- One fixed finite construction covers both native membership
quantifiers. Arguments are output, bounding term, body, outer support.
Its seven auxiliaries are the inner shift support, shifted term, zero,
bound variable, membership relation, guard, and binary connective. -/
def boundedInternalSetMembershipQuantifierWitness (universal : Bool) :
    Semisentence ℒₛₑₜ 4 :=
  membershipBex #3 (membershipBex #4 (membershipBex #5 (membershipBex #6
    (membershipBex #7 (membershipBex #8 (membershipBex #9
      (boundedInternalSetTermShiftWitness.subst ![#5,#8,#6] ⋏
        boundedNumeralGraph 0 #4 ⋏ boundedTaggedKPairGraph 0 #3 #4 ⋏
        boundedNumeralGraph 1 #2 ⋏
        (if universal then boundedInternalSetNRelGraph #1 #2 #3 #5
          else boundedInternalSetRelGraph #1 #2 #3 #5) ⋏
        (if universal then boundedInternalSetOrGraph #0 #1 #9
          else boundedInternalSetAndGraph #0 #1 #9) ⋏
        (if universal then boundedInternalSetAllGraph #7 #0
          else boundedInternalSetExsGraph #7 #0))))))))

theorem boundedInternalSetMembershipQuantifierWitness_membershipBounded (universal : Bool) :
    IsMembershipBounded (boundedInternalSetMembershipQuantifierWitness universal) := by
  unfold boundedInternalSetMembershipQuantifierWitness
  refine .bex #3 (.bex #4 (.bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9
    (.and (boundedInternalSetTermShiftWitness_membershipBounded.subst _)
      (.and (boundedNumeralGraph_membershipBounded _ _)
        (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
          (.and (boundedNumeralGraph_membershipBounded _ _) (.and ?_ (.and ?_ ?_))))))))))))
  all_goals cases universal <;> simp only [Bool.false_eq_true,if_false,if_true]
  · exact boundedInternalSetRelGraph_membershipBounded _ _ _ _
  · exact boundedInternalSetNRelGraph_membershipBounded _ _ _ _
  · exact boundedInternalSetAndGraph_membershipBounded _ _ _
  · exact boundedInternalSetOrGraph_membershipBounded _ _ _
  · exact boundedInternalSetExsGraph_membershipBounded _ _
  · exact boundedInternalSetAllGraph_membershipBounded _ _

def boundedInternalSetMembershipBallWitness : Semisentence ℒₛₑₜ 4 :=
  boundedInternalSetMembershipQuantifierWitness true

def boundedInternalSetMembershipBexWitness : Semisentence ℒₛₑₜ 4 :=
  boundedInternalSetMembershipQuantifierWitness false

theorem boundedInternalSetMembershipBallWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetMembershipBallWitness :=
  boundedInternalSetMembershipQuantifierWitness_membershipBounded true

theorem boundedInternalSetMembershipBexWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetMembershipBexWitness :=
  boundedInternalSetMembershipQuantifierWitness_membershipBounded false

variable {V : Type*} [SetStructure V]

@[simp] private theorem val_terms_cons (t : Semiterm ℒₛₑₜ ξ n)
    (v : Fin k → Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((t :> v) i).valm V e ε) =
      (t.valm V e ε :> fun i ↦ (v i).valm V e ε) := by
  funext i
  cases i using Fin.cases <;> rfl

@[simp] private theorem val_terms_nil (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((![] : Fin 0 → Semiterm ℒₛₑₜ ξ n) i).valm V e ε) = ![] :=
  Subsingleton.elim _ _

theorem eval_boundedInternalSetTermShiftContainerWitness_iff (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetTermShiftContainerWitness ↔
      ∃ U ∈ e 2, V ⊧/![e 0,e 1,U] boundedInternalSetTermShiftWitness := by
  simp [-Defined.eval_iff,boundedInternalSetTermShiftContainerWitness,Matrix.constant_eq_singleton]

theorem boundedInternalSetTermShiftContainerWitness_mono_support {y t C D : V}
    (hCD : C ⊆ D) (h : V ⊧/![y,t,C] boundedInternalSetTermShiftContainerWitness) :
    V ⊧/![y,t,D] boundedInternalSetTermShiftContainerWitness := by
  obtain ⟨U,hU,hBody⟩ := (eval_boundedInternalSetTermShiftContainerWitness_iff _).mp h
  exact (eval_boundedInternalSetTermShiftContainerWitness_iff _).mpr ⟨U,hCD _ hU,hBody⟩

variable [Nonempty V] [V ⊧ₘ* 𝗭]

theorem boundedInternalSetTermShiftContainerWitness_sound {y t C : V}
    (h : V ⊧/![y,t,C] boundedInternalSetTermShiftContainerWitness) :
    y = internalSetTermShift t := by
  obtain ⟨U,_hU,hBody⟩ := (eval_boundedInternalSetTermShiftContainerWitness_iff _).mp h
  exact boundedInternalSetTermShiftWitness_sound hBody

theorem eval_boundedInternalSetMembershipQuantifierWitness_iff
    (universal : Bool) (e : Fin 4 → V) :
    V ⊧/e (boundedInternalSetMembershipQuantifierWitness universal) ↔
      ∃ U ∈ e 3, ∃ v ∈ e 3, ∃ z ∈ e 3, ∃ b ∈ e 3,
        ∃ r ∈ e 3, ∃ a ∈ e 3, ∃ c ∈ e 3,
          (V ⊧/![v,e 1,U] boundedInternalSetTermShiftWitness) ∧
          z = (0 : V) ∧ b = internalSetBvar z ∧ r = (1 : V) ∧
          a = (if universal then internalSetNRel r b v else internalSetRel r b v) ∧
          c = (if universal then internalSetOr a (e 2) else internalSetAnd a (e 2)) ∧
          e 0 = (if universal then internalSetAll c else internalSetExs c) := by
  cases universal <;>
    simp [-Defined.eval_iff,boundedInternalSetMembershipQuantifierWitness,
      eval_boundedNumeralGraph_iff,eval_boundedTaggedKPairGraph_iff,internalSetBvar,
      eval_boundedInternalSetNRelGraph_iff,eval_boundedInternalSetRelGraph_iff,
      eval_boundedInternalSetOrGraph_iff,eval_boundedInternalSetAndGraph_iff,
      eval_boundedInternalSetAllGraph_iff,eval_boundedInternalSetExsGraph_iff]

theorem boundedInternalSetMembershipQuantifierWitness_mono_support
    (universal : Bool) {y u p C D : V} (hCD : C ⊆ D)
    (h : V ⊧/![y,u,p,C] (boundedInternalSetMembershipQuantifierWitness universal)) :
    V ⊧/![y,u,p,D] (boundedInternalSetMembershipQuantifierWitness universal) := by
  obtain ⟨U,hU,v,hv,z,hz,b,hb,r,hr,a,ha,c,hc,hBody⟩ :=
    (eval_boundedInternalSetMembershipQuantifierWitness_iff _ _).mp h
  exact (eval_boundedInternalSetMembershipQuantifierWitness_iff _ _).mpr
    ⟨U,hCD _ hU,v,hCD _ hv,z,hCD _ hz,b,hCD _ hb,r,hCD _ hr,
      a,hCD _ ha,c,hCD _ hc,hBody⟩

theorem boundedInternalSetMembershipQuantifierWitness_sound
    (universal : Bool) {y u p C : V}
    (h : V ⊧/![y,u,p,C] (boundedInternalSetMembershipQuantifierWitness universal)) :
    y = (if universal then internalSetMembershipBall u p else internalSetMembershipBex u p) := by
  obtain ⟨U,_hU,v,_hv,z,_hz,b,_hb,r,_hr,a,_ha,c,_hc,hShift,rfl,rfl,rfl,rfl,rfl,hy⟩ :=
    (eval_boundedInternalSetMembershipQuantifierWitness_iff _ _).mp h
  have hv := boundedInternalSetTermShiftWitness_sound hShift
  cases universal <;> simpa only [Bool.false_eq_true,if_false,if_true,
    internalSetMembershipBall,internalSetMembershipBex,hv] using hy

variable [V ⊧ₘ* 𝗭𝗙]

/-- Raw HF inputs suffice; neither a term grammar nor a formula grammar
is needed to bound the literal membership-quantifier constructor. -/
theorem internalSetMembershipBall_mem_cumulativeHierarchy_omega {u p : V}
    (hu : u ∈ cumulativeHierarchy (ω : V)) (hp : p ∈ cumulativeHierarchy (ω : V)) :
    internalSetMembershipBall u p ∈ cumulativeHierarchy (ω : V) :=
  internalSetAll_mem_cumulativeHierarchy_omega
    (internalSetOr_mem_cumulativeHierarchy_omega
      (internalSetNRel_mem_cumulativeHierarchy_omega
        (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 1))
        (internalSetBvar_mem_cumulativeHierarchy_omega
          (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 0)))
        (internalSetTermShift_mem_cumulativeHierarchy_omega hu)) hp)

theorem internalSetMembershipBex_mem_cumulativeHierarchy_omega {u p : V}
    (hu : u ∈ cumulativeHierarchy (ω : V)) (hp : p ∈ cumulativeHierarchy (ω : V)) :
    internalSetMembershipBex u p ∈ cumulativeHierarchy (ω : V) :=
  internalSetExs_mem_cumulativeHierarchy_omega
    (internalSetAnd_mem_cumulativeHierarchy_omega
      (internalSetRel_mem_cumulativeHierarchy_omega
        (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 1))
        (internalSetBvar_mem_cumulativeHierarchy_omega
          (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 0)))
        (internalSetTermShift_mem_cumulativeHierarchy_omega hu)) hp)

theorem exists_hf_boundedInternalSetTermShiftContainerWitness {t : V}
    (ht : t ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetTermShift t,t,C] boundedInternalSetTermShiftContainerWitness := by
  obtain ⟨U,hU,hBody⟩ := exists_hf_boundedInternalSetTermShiftWitness ht
  refine ⟨({U} : V),?_,(eval_boundedInternalSetTermShiftContainerWitness_iff _).mpr
    ⟨U,by simp,hBody⟩⟩
  exact isLimitOrdinal_omega.mem_cumulativeHierarchy_of_subset
    (isLimitOrdinal_omega.doubleton_mem_cumulativeHierarchy hU hU) (by intro x hx; simpa using hx)

theorem exists_hf_boundedInternalSetMembershipQuantifierWitness
    (universal : Bool) {u p : V} (hu : u ∈ cumulativeHierarchy (ω : V))
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![if universal then internalSetMembershipBall u p else internalSetMembershipBex u p,u,p,C]
        (boundedInternalSetMembershipQuantifierWitness universal) := by
  obtain ⟨U,hU,hShift⟩ := exists_hf_boundedInternalSetTermShiftWitness hu
  let v := internalSetTermShift u
  let b := internalSetBvar (0 : V)
  let a := if universal then internalSetNRel (1 : V) b v else internalSetRel (1 : V) b v
  let c := if universal then internalSetOr a p else internalSetAnd a p
  have h0 : (0 : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 0)
  have h1 : (1 : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 1)
  have hv : v ∈ cumulativeHierarchy (ω : V) := internalSetTermShift_mem_cumulativeHierarchy_omega hu
  have hb : b ∈ cumulativeHierarchy (ω : V) := internalSetBvar_mem_cumulativeHierarchy_omega h0
  have ha : a ∈ cumulativeHierarchy (ω : V) := by
    cases universal
    · exact internalSetRel_mem_cumulativeHierarchy_omega h1 hb hv
    · exact internalSetNRel_mem_cumulativeHierarchy_omega h1 hb hv
  have hc : c ∈ cumulativeHierarchy (ω : V) := by
    cases universal
    · exact internalSetAnd_mem_cumulativeHierarchy_omega ha hp
    · exact internalSetOr_mem_cumulativeHierarchy_omega ha hp
  let values : Fin 7 → V := ![U,v,0,b,1,a,c]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hU,hv,h0,hb,h1,ha,hc,fun i ↦ Fin.elim0 i⟩
  let C := quoteInternalFiniteSet values Finset.univ
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite values Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i,_hi,rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact hValues i)
  have hMem (i : Fin 7) : values i ∈ C := mem_quoteInternalFiniteSet.mpr ⟨i,Finset.mem_univ i,rfl⟩
  refine ⟨C,hC,(eval_boundedInternalSetMembershipQuantifierWitness_iff _ _).mpr
    ⟨U,hMem 0,v,hMem 1,0,hMem 2,b,hMem 3,1,hMem 4,a,hMem 5,c,hMem 6,
      hShift,rfl,rfl,rfl,rfl,rfl,?_⟩⟩
  cases universal <;> rfl

omit [V ⊧ₘ* 𝗭𝗙] in
theorem boundedInternalSetMembershipBallWitness_sound {y u p C : V}
    (h : V ⊧/![y,u,p,C] boundedInternalSetMembershipBallWitness) :
    y = internalSetMembershipBall u p :=
  boundedInternalSetMembershipQuantifierWitness_sound true h

omit [V ⊧ₘ* 𝗭𝗙] in
theorem boundedInternalSetMembershipBexWitness_sound {y u p C : V}
    (h : V ⊧/![y,u,p,C] boundedInternalSetMembershipBexWitness) :
    y = internalSetMembershipBex u p :=
  boundedInternalSetMembershipQuantifierWitness_sound false h

omit [V ⊧ₘ* 𝗭𝗙] in
theorem boundedInternalSetMembershipBallWitness_mono_support {y u p C D : V}
    (hCD : C ⊆ D) (h : V ⊧/![y,u,p,C] boundedInternalSetMembershipBallWitness) :
    V ⊧/![y,u,p,D] boundedInternalSetMembershipBallWitness :=
  boundedInternalSetMembershipQuantifierWitness_mono_support true hCD h

omit [V ⊧ₘ* 𝗭𝗙] in
theorem boundedInternalSetMembershipBexWitness_mono_support {y u p C D : V}
    (hCD : C ⊆ D) (h : V ⊧/![y,u,p,C] boundedInternalSetMembershipBexWitness) :
    V ⊧/![y,u,p,D] boundedInternalSetMembershipBexWitness :=
  boundedInternalSetMembershipQuantifierWitness_mono_support false hCD h

theorem exists_hf_boundedInternalSetMembershipBallWitness {u p : V}
    (hu : u ∈ cumulativeHierarchy (ω : V)) (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetMembershipBall u p,u,p,C] boundedInternalSetMembershipBallWitness :=
  exists_hf_boundedInternalSetMembershipQuantifierWitness true hu hp

theorem exists_hf_boundedInternalSetMembershipBexWitness {u p : V}
    (hu : u ∈ cumulativeHierarchy (ω : V)) (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetMembershipBex u p,u,p,C] boundedInternalSetMembershipBexWitness :=
  exists_hf_boundedInternalSetMembershipQuantifierWitness false hu hp

end LO.FirstOrder.SetTheory
