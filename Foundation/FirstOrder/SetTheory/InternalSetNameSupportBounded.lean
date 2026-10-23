module

public import Foundation.FirstOrder.SetTheory.InternalSetNameConstructorsBounded

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Intrinsic pair recognition: both components of a Kuratowski pair occur
in one of its members. No externally supplied support is used. -/
def boundedIsKPairGraph {ξ : Type*} {n : ℕ}
    (p : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBex p (membershipBex #0
    (membershipBex (Rew.bShift (Rew.bShift p)) (membershipBex #0
      (boundedKPairGraph (Rew.bShift (Rew.bShift (Rew.bShift (Rew.bShift p)))) #2 #0))))

theorem boundedIsKPairGraph_membershipBounded {ξ : Type*} {n : ℕ}
    (p : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedIsKPairGraph p) :=
  .bex p (.bex #0 (.bex (Rew.bShift (Rew.bShift p)) (.bex #0
    (boundedKPairGraph_membershipBounded _ _ _))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

theorem eval_boundedIsKPairGraph_iff {ξ : Type*} {n : ℕ}
    (p : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedIsKPairGraph p) ↔ IsKPair (p.valm V e ε) := by
  have hRaw : Semiformula.Evalm V e ε (boundedIsKPairGraph p) ↔
      ∃ v ∈ p.valm V e ε, ∃ q ∈ v, ∃ w ∈ p.valm V e ε, ∃ r ∈ w,
        p.valm V e ε = ⟨q,r⟩ₖ := by
    simp [boundedIsKPairGraph,eval_membershipBex,eval_boundedKPairGraph_iff]
  rw [hRaw]
  constructor
  · rintro ⟨v,_hv,q,_hq,w,_hw,r,_hr,h⟩
    exact ⟨q,r,h⟩
  · rintro ⟨q,r,h⟩
    refine ⟨doubleton q r,?_,q,by simp,doubleton q r,?_,r,by simp,h⟩
    all_goals simp [h,kpair,← pair_eq_doubleton]

variable [V ⊧ₘ* 𝗭𝗙]

/-- Enlarging common support does not alter a certified successor-name
computation. No HF or formula-validity assumption is needed. -/
theorem boundedInternalSetSuccNameWitness_mono_support {y a C D : V}
    (hCD : C ⊆ D) (h : V ⊧/![y,a,C] boundedInternalSetSuccNameWitness) :
    V ⊧/![y,a,D] boundedInternalSetSuccNameWitness := by
  obtain ⟨q,hq,c,hc,r,hr,b,hb,hqEq,hcEval,hrEval,hbEq,hyEq⟩ :=
    (eval_boundedInternalSetSuccNameWitness_iff _).mp h
  exact (eval_boundedInternalSetSuccNameWitness_iff _).mpr
    ⟨q,hCD _ hq,c,hCD _ hc,r,hCD _ hr,b,hCD _ hb,hqEq,
      boundedInternalSetClosedGraphCallWitness_mono_support hCD hcEval,
      boundedInternalSetClosedGraphCallWitness_mono_support hCD hrEval,hbEq,hyEq⟩

/-- The binary constructor scheme is monotone in its common support,
uniformly in the fixed relation being named. -/
theorem boundedInternalSetBinaryNameWitness_mono_support
    {r : Semisentence ℒₛₑₜ 3} {y a b C D : V}
    (hCD : C ⊆ D) (h : V ⊧/![y,a,b,C] (boundedInternalSetBinaryNameWitness r)) :
    V ⊧/![y,a,b,D] (boundedInternalSetBinaryNameWitness r) := by
  obtain ⟨q,hq,ca,ha,cb,hb,cq,hc,i,hi,o,ho,x,hx,
    hqEq,hca,hcb,hcq,hiEq,hoEq,hxEq,hyEq⟩ :=
    (eval_boundedInternalSetBinaryNameWitness_iff _ _).mp h
  exact (eval_boundedInternalSetBinaryNameWitness_iff _ _).mpr
    ⟨q,hCD _ hq,ca,hCD _ ha,cb,hCD _ hb,cq,hCD _ hc,i,hCD _ hi,o,hCD _ ho,x,hCD _ hx,
      hqEq,boundedInternalSetClosedGraphCallWitness_mono_support hCD hca,
      boundedInternalSetClosedGraphCallWitness_mono_support hCD hcb,
      boundedInternalSetClosedGraphCallWitness_mono_support hCD hcq,
      hiEq,hoEq,hxEq,hyEq⟩

end LO.FirstOrder.SetTheory

