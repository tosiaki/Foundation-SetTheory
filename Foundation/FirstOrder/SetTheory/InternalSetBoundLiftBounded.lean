module

public import Foundation.FirstOrder.SetTheory.InternalSetShiftMapBounded
public import Foundation.FirstOrder.SetTheory.AssignmentPrependBounded

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Literal bounded composition for the unchanged total bound lift.
The argument order is g,Y,m,b,D,T,n,s,z,a,N,U. All shift-map support
bounds remain explicit; no functionhood or grammar is assumed. -/
def boundedInternalSetBoundLiftWitness : Semisentence ℒₛₑₜ 12 :=
  boundedInternalSetShiftMapWitness.subst ![#7,#1,#2,#3,#4,#5,#6,#11] ⋏
    (boundedNumeralGraph 0 #8 ⋏
      (boundedKPairGraph #9 #8 #8 ⋏
        boundedAssignmentPrependWitness.subst ![#0,#5,#4,#9,#7,#10]))

theorem boundedInternalSetBoundLiftWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetBoundLiftWitness :=
  .and (boundedInternalSetShiftMapWitness_membershipBounded.subst _)
    (.and (boundedNumeralGraph_membershipBounded _ _)
      (.and (boundedKPairGraph_membershipBounded _ _ _)
        (boundedAssignmentPrependWitness_membershipBounded.subst _)))

/-- Eight unrestricted auxiliaries followed by the literal bounded
matrix. The whole existential graph is not asserted bounded. -/
def internalSetBoundLiftCertificateGraph : Semisentence ℒₛₑₜ 4 :=
  ∃⁰ ∃⁰ ∃⁰ ∃⁰ ∃⁰ ∃⁰ ∃⁰ ∃⁰
    boundedInternalSetBoundLiftWitness.subst ![#8,#9,#10,#11,#7,#6,#5,#4,#3,#2,#1,#0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Exact total semantics, retaining the original intermediate values
and every supported raw lookup/shift bound. -/
@[simp] theorem eval_boundedInternalSetBoundLiftWitness_iff (e : Fin 12 → V) :
    V ⊧/e boundedInternalSetBoundLiftWitness ↔
      e 4 = domain (e 3) ∧ e 6 = succ (e 2) ∧
        e 5 = internalSetTerms (e 1) (succ (e 2)) ∧ IsTransitive (e 11) ∧
          (∀ x ∈ e 4, (e 3) ‘ x ∈ e 11 ∧ internalSetTermShift ((e 3) ‘ x) ∈ e 11) ∧
            e 7 = internalSetShiftMap (e 1) (e 2) (e 3) ∧ e 8 = (0 : V) ∧
              e 9 = internalSetBvar (0 : V) ∧ e 10 = succ (e 4) ∧
                e 0 = internalSetBoundLift (e 1) (e 2) (e 3) := by
  have hRaw : V ⊧/e boundedInternalSetBoundLiftWitness ↔
      (e 4 = domain (e 3) ∧ e 6 = succ (e 2) ∧
        e 5 = internalSetTerms (e 1) (succ (e 2)) ∧ IsTransitive (e 11) ∧
          (∀ x ∈ e 4, (e 3) ‘ x ∈ e 11 ∧ internalSetTermShift ((e 3) ‘ x) ∈ e 11) ∧
            e 7 = internalSetShiftMap (e 1) (e 2) (e 3)) ∧
      e 8 = (0 : V) ∧ e 9 = ⟨e 8,e 8⟩ₖ ∧ e 10 = succ (e 4) ∧
        e 0 = assignmentPrepend (e 5) (e 4) (e 9) (e 7) := by
    simp [boundedInternalSetBoundLiftWitness,eval_boundedNumeralGraph_iff,
      eval_boundedKPairGraph_iff]
  rw [hRaw]
  constructor
  · rintro ⟨⟨hD,hn,hT,hU,hBounds,hs⟩,hz,ha,hN,hg⟩
    have hA : e 9 = internalSetBvar (0 : V) := by
      simpa only [hz,internalSetBvar] using ha
    refine ⟨hD,hn,hT,hU,hBounds,hs,hz,hA,hN,?_⟩
    simpa only [hD,hT,hA,hs,internalSetBoundLift] using hg
  · rintro ⟨hD,hn,hT,hU,hBounds,hs,hz,ha,hN,hg⟩
    refine ⟨⟨hD,hn,hT,hU,hBounds,hs⟩,hz,?_,hN,?_⟩
    · simpa only [hz,internalSetBvar] using ha
    · simpa only [hD,hT,ha,hs,internalSetBoundLift] using hg

theorem boundedInternalSetBoundLiftWitness_sound {g Y m b D T n s z a N U : V}
    (h : V ⊧/![g,Y,m,b,D,T,n,s,z,a,N,U] boundedInternalSetBoundLiftWitness) :
    g = internalSetBoundLift Y m b :=
  ((eval_boundedInternalSetBoundLiftWitness_iff _).mp h).2.2.2.2.2.2.2.2.2

variable [V ⊧ₘ* 𝗭𝗙]

theorem exists_boundedInternalSetBoundLiftWitness (Y m b : V) :
    ∃ D T n s z a N U,
      V ⊧/![internalSetBoundLift Y m b,Y,m,b,D,T,n,s,z,a,N,U]
        boundedInternalSetBoundLiftWitness := by
  obtain ⟨D,T,n,U,h⟩ := exists_boundedInternalSetShiftMapWitness Y m b
  obtain ⟨hD,hn,hT,hU,hBounds,_hs⟩ := (eval_boundedInternalSetShiftMapWitness_iff _).mp h
  exact ⟨D,T,n,internalSetShiftMap Y m b,(0 : V),internalSetBvar (0 : V),succ D,U,
    (eval_boundedInternalSetBoundLiftWitness_iff _).mpr
      ⟨hD,hn,hT,hU,hBounds,rfl,rfl,rfl,rfl,rfl⟩⟩

theorem exists_hf_boundedInternalSetBoundLiftWitness {Y m b : V}
    (hY : Y ∈ cumulativeHierarchy (ω : V))
    (hm : m ∈ cumulativeHierarchy (ω : V))
    (hb : b ∈ cumulativeHierarchy (ω : V)) :
    ∃ D ∈ cumulativeHierarchy (ω : V), ∃ T ∈ cumulativeHierarchy (ω : V),
      ∃ n ∈ cumulativeHierarchy (ω : V), ∃ s ∈ cumulativeHierarchy (ω : V),
        ∃ z ∈ cumulativeHierarchy (ω : V), ∃ a ∈ cumulativeHierarchy (ω : V),
          ∃ N ∈ cumulativeHierarchy (ω : V), ∃ U ∈ cumulativeHierarchy (ω : V),
            V ⊧/![internalSetBoundLift Y m b,Y,m,b,D,T,n,s,z,a,N,U]
              boundedInternalSetBoundLiftWitness := by
  obtain ⟨D,hDHF,T,hTHF,n,hnHF,U,hUHF,h⟩ :=
    exists_hf_boundedInternalSetShiftMapWitness hY hm hb
  obtain ⟨hD,hn,hT,hU,hBounds,_hs⟩ := (eval_boundedInternalSetShiftMapWitness_iff _).mp h
  have hZero := mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω (V := V) 0)
  exact ⟨D,hDHF,T,hTHF,n,hnHF,
    internalSetShiftMap Y m b,internalSetShiftMap_mem_cumulativeHierarchy_omega hY hm hb,
    (0 : V),hZero,internalSetBvar (0 : V),internalSetBvar_mem_cumulativeHierarchy_omega hZero,
    succ D,isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hDHF hDHF,U,hUHF,
    (eval_boundedInternalSetBoundLiftWitness_iff _).mpr
      ⟨hD,hn,hT,hU,hBounds,rfl,rfl,rfl,rfl,rfl⟩⟩

theorem internalSetBoundLift_eq_iff_bounded_certificate (Y m b g : V) :
    g = internalSetBoundLift Y m b ↔
      ∃ D T n s z a N U, V ⊧/![g,Y,m,b,D,T,n,s,z,a,N,U]
        boundedInternalSetBoundLiftWitness := by
  constructor
  · rintro rfl
    exact exists_boundedInternalSetBoundLiftWitness Y m b
  · rintro ⟨D,T,n,s,z,a,N,U,h⟩
    exact boundedInternalSetBoundLiftWitness_sound h

theorem internalSetBoundLift_eq_iff_hf_bounded_certificate {Y m b : V}
    (hY : Y ∈ cumulativeHierarchy (ω : V))
    (hm : m ∈ cumulativeHierarchy (ω : V))
    (hb : b ∈ cumulativeHierarchy (ω : V)) (g : V) :
    g = internalSetBoundLift Y m b ↔
      ∃ D ∈ cumulativeHierarchy (ω : V), ∃ T ∈ cumulativeHierarchy (ω : V),
        ∃ n ∈ cumulativeHierarchy (ω : V), ∃ s ∈ cumulativeHierarchy (ω : V),
          ∃ z ∈ cumulativeHierarchy (ω : V), ∃ a ∈ cumulativeHierarchy (ω : V),
            ∃ N ∈ cumulativeHierarchy (ω : V), ∃ U ∈ cumulativeHierarchy (ω : V),
              V ⊧/![g,Y,m,b,D,T,n,s,z,a,N,U] boundedInternalSetBoundLiftWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetBoundLiftWitness hY hm hb
  · rintro ⟨D,_hD,T,_hT,n,_hn,s,_hs,z,_hz,a,_ha,N,_hN,U,_hU,h⟩
    exact boundedInternalSetBoundLiftWitness_sound h

theorem eval_internalSetBoundLift_dfn_iff_bounded_certificate {g Y m b : V} :
    V ⊧/![g,Y,m,b] internalSetBoundLift.dfn ↔
      ∃ D T n s z a N U, V ⊧/![g,Y,m,b,D,T,n,s,z,a,N,U]
        boundedInternalSetBoundLiftWitness := by
  simpa using internalSetBoundLift_eq_iff_bounded_certificate Y m b g

theorem eval_internalSetBoundLift_dfn_iff_hf_bounded_certificate {g Y m b : V}
    (hY : Y ∈ cumulativeHierarchy (ω : V))
    (hm : m ∈ cumulativeHierarchy (ω : V))
    (hb : b ∈ cumulativeHierarchy (ω : V)) :
    V ⊧/![g,Y,m,b] internalSetBoundLift.dfn ↔
      ∃ D ∈ cumulativeHierarchy (ω : V), ∃ T ∈ cumulativeHierarchy (ω : V),
        ∃ n ∈ cumulativeHierarchy (ω : V), ∃ s ∈ cumulativeHierarchy (ω : V),
          ∃ z ∈ cumulativeHierarchy (ω : V), ∃ a ∈ cumulativeHierarchy (ω : V),
            ∃ N ∈ cumulativeHierarchy (ω : V), ∃ U ∈ cumulativeHierarchy (ω : V),
              V ⊧/![g,Y,m,b,D,T,n,s,z,a,N,U] boundedInternalSetBoundLiftWitness := by
  simpa using internalSetBoundLift_eq_iff_hf_bounded_certificate hY hm hb g

@[simp] theorem eval_internalSetBoundLiftCertificateGraph_iff (e : Fin 4 → V) :
    V ⊧/e internalSetBoundLiftCertificateGraph ↔
      e 0 = internalSetBoundLift (e 1) (e 2) (e 3) := by
  have hEval : V ⊧/e internalSetBoundLiftCertificateGraph ↔
      ∃ D T n s z a N U, V ⊧/![e 0,e 1,e 2,e 3,D,T,n,s,z,a,N,U]
        boundedInternalSetBoundLiftWitness := by
    simp [internalSetBoundLiftCertificateGraph]
  rw [hEval]
  exact (internalSetBoundLift_eq_iff_bounded_certificate _ _ _ _).symm

instance internalSetBoundLiftCertificateGraph.defined :
    ℒₛₑₜ-function₃[V] internalSetBoundLift via internalSetBoundLiftCertificateGraph :=
  ⟨eval_internalSetBoundLiftCertificateGraph_iff⟩

end LO.FirstOrder.SetTheory
