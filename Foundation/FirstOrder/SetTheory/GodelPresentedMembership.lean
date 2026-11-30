module

public import Foundation.FirstOrder.SetTheory.GodelPresentedRoundValues
public import Foundation.FirstOrder.SetTheory.InternalGodelPresentationConstructorLocal
public import Foundation.FirstOrder.SetTheory.BoundedWitnessContainers
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- A binary constructor on presentation rows. The three decompositions
expose the original indices and assignments, so none is postulated in the
ambient carrier. -/
def boundedPresentedBinary (j : Fin 5) : Semisentence ℒₛₑₜ 3 :=
  boundedPairComponents #0 (boundedPairComponents #0 (
    boundedPairComponents #5 (boundedPairComponents #0 (
      boundedPairComponents #10 (boundedPairComponents #0 (
        .rel Language.Set.Rel.eq ![#0,#8] ⋏ .rel Language.Set.Rel.eq ![#4,#8] ⋏
        .rel Language.Set.Rel.eq ![#3,#11] ⋏ .rel Language.Set.Rel.eq ![#7,#11] ⋏
        boundedGodelBinaryConstructor j #1 #9 #5))))))

theorem boundedPresentedBinary_membershipBounded (j : Fin 5) : IsMembershipBounded (boundedPresentedBinary j) :=
  boundedPairComponents_membershipBounded _ (boundedPairComponents_membershipBounded _
    (boundedPairComponents_membershipBounded _ (boundedPairComponents_membershipBounded _
      (boundedPairComponents_membershipBounded _ (boundedPairComponents_membershipBounded _
        (.and (.rel _ _) (.and (.rel _ _) (.and (.rel _ _) (.and (.rel _ _)
          (boundedGodelBinaryConstructor_membershipBounded _ _ _ _))))))))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

def IsPresentedBinary (j : Fin 5) (p q r : V) : Prop :=
  ∃ n c d v : V, p = internalGodelPresentationCode n c v ∧ q = internalGodelPresentationCode n d v ∧
    r = internalGodelPresentationCode n (internalGodelBinary (j.val : V) c d) v

omit [V ⊧ₘ* 𝗭𝗙] in
theorem eval_boundedPresentedBinary (j : Fin 5) (e : Fin 3 → V) :
    V ⊧/e (boundedPresentedBinary j) ↔ IsPresentedBinary j (e 0) (e 1) (e 2) := by
  simp only [boundedPresentedBinary,eval_boundedPairComponents,LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq,Semiformula.eval_rel₂,Semiterm.val_bvar,Matrix.cons_val,
    eval_boundedGodelBinaryConstructor]
  constructor
  · rintro ⟨uk,uv,hu,un,uc,huk,vk,vv,hv,vn,vc,hvk,rk,rv,hr,rn,rc,hrk,h₁,h₂,h₃,h₄,h₅⟩
    change rn = un at h₁
    change vn = un at h₂
    change rv = uv at h₃
    change vv = uv at h₄
    subst rn vn rv vv rc
    rw [huk] at hu
    rw [hvk] at hv
    rw [hrk] at hr
    exact ⟨_,_,_,_,hu,hv,hr⟩
  · rintro ⟨n,c,d,v,hp,hq,hr⟩
    exact ⟨_,_,hp,n,c,rfl,_,_,hq,n,d,rfl,_,_,hr,n,_,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem IsPresentedBinary.value {j : Fin 5} {A p q r : V}
    (h : IsPresentedBinary j p q r) :
    godelPresentationValue A r = internalGodelBinaryValue (j.val : V)
      (godelPresentationValue A p) (godelPresentationValue A q) := by
  obtain ⟨n,c,d,v,rfl,rfl,rfl⟩ := h
  simp only [godelPresentationValue_code,internalGodelEval_binary]

/-- Source presentations may have entirely different arities and assignments.
Amalgamate their contexts while preserving both full denotations. -/
theorem exists_common_godelPresentations {A p q : V}
    (hp : p ∈ internalGodelPresentationPool A) (hq : q ∈ internalGodelPresentationPool A) :
    ∃ n c d v : V, IsInternalAssignment A n v ∧ IsInternalGodelExpression (succ n) c ∧
      IsInternalGodelExpression (succ n) d ∧
      godelPresentationValue A (internalGodelPresentationCode n c v) = godelPresentationValue A p ∧
      godelPresentationValue A (internalGodelPresentationCode n d v) = godelPresentationValue A q := by
  obtain ⟨_,n,c,v,rfl,hc,hv,_⟩ := mem_internalGodelPresentationPool_iff.mp hp
  obtain ⟨_,m,d,w,rfl,hd,hw,_⟩ := mem_internalGodelPresentationPool_iff.mp hq
  obtain ⟨j,u,ρ,χ,hu,hρ,hχ,hρEq,hχEq⟩ := hv.amalgamate_godelInputs hw
  refine ⟨j,internalGodelReindex ρ c,internalGodelReindex χ d,u,hu,
    hc.reindex (ω_succ_closed hu.1) hρ,hd.reindex (ω_succ_closed hu.1) hχ,?_,?_⟩
  · simp only [godelPresentationValue_code]
    exact hc.eval_reindex (fun i hi ↦ (hρEq i hi).symm)
  · simp only [godelPresentationValue_code]
    exact hd.eval_reindex (fun i hi ↦ (hχEq i hi).symm)

/-- Four witnesses in the pool: representatives u,v in one context, their
singleton of u, and its intersection with v. Slots after the witnesses
are original presentations p,q, the pool P and equality table E. -/
def presentedMembershipBody : Semisentence ℒₛₑₜ 8 :=
  boundedPairMemGraph #7 #0 #4 ⋏ boundedPairMemGraph #7 #1 #5 ⋏
    (boundedPresentedBinary 0).subst ![#0,#0,#2] ⋏
    (boundedPresentedBinary 4).subst ![#2,#1,#3] ⋏ boundedPairMemGraph #7 #3 #2

def godelPresentedMembershipFormula : Semisentence ℒₛₑₜ 4 :=
  boundedWitnessBlock 4 #2 presentedMembershipBody

theorem godelPresentedMembershipFormula_membershipBounded : IsMembershipBounded godelPresentedMembershipFormula :=
  boundedWitnessBlock_membershipBounded _ (.and (boundedPairMemGraph_membershipBounded _ _ _)
    (.and (boundedPairMemGraph_membershipBounded _ _ _)
      (.and ((boundedPresentedBinary_membershipBounded 0).subst _)
        (.and ((boundedPresentedBinary_membershipBounded 4).subst _)
          (boundedPairMemGraph_membershipBounded _ _ _)))))

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem eval_presentedMembershipBody (e : Fin 8 → V) :
    V ⊧/e presentedMembershipBody ↔
      (⟨e 0,e 4⟩ₖ : V) ∈ e 7 ∧ (⟨e 1,e 5⟩ₖ : V) ∈ e 7 ∧
      IsPresentedBinary 0 (e 0) (e 0) (e 2) ∧ IsPresentedBinary 4 (e 2) (e 1) (e 3) ∧
      (⟨e 3,e 2⟩ₖ : V) ∈ e 7 := by
  simp only [presentedMembershipBody,LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq,
    eval_boundedPairMemGraph_iff,Semiformula.eval_substs,eval_boundedPresentedBinary,Semiterm.val_bvar]
  rfl

theorem eval_godelPresentedMembershipFormula_iff {A p q : V}
    (hp : p ∈ internalGodelPresentationPool A) (hq : q ∈ internalGodelPresentationPool A) :
    V ⊧/![p,q,internalGodelPresentationPool A,internalGodelIndependentEqualityQueries A]
      godelPresentedMembershipFormula ↔ godelPresentationValue A p ∈ godelPresentationValue A q := by
  rw [godelPresentedMembershipFormula,eval_boundedWitnessBlock (m := 4)]
  let e : Fin 4 → V := ![p,q,internalGodelPresentationPool A,internalGodelIndependentEqualityQueries A]
  change (∃ w : Fin 4 → V, (∀ i, w i ∈ internalGodelPresentationPool A) ∧
    V ⊧/(Matrix.appendr w e) presentedMembershipBody) ↔ _
  constructor
  · rintro ⟨w,hw,hBody⟩
    obtain ⟨hu,hv,hs,ht,hEq⟩ := (eval_presentedMembershipBody (Matrix.appendr w e)).mp hBody
    have hu' := (kpair_mem_internalGodelIndependentEqualityQueries_iff_value (hw 0) hp).mp hu
    have hv' := (kpair_mem_internalGodelIndependentEqualityQueries_iff_value (hw 1) hq).mp hv
    have hEq' := (kpair_mem_internalGodelIndependentEqualityQueries_iff_value (hw 3) (hw 2)).mp hEq
    have hS : godelPresentationValue A (w 2) = doubleton (godelPresentationValue A p) (godelPresentationValue A p) := by
      calc _ = internalGodelBinaryValue (0 : V) (godelPresentationValue A (w 0))
            (godelPresentationValue A (w 0)) := IsPresentedBinary.value hs
           _ = _ := by rw [internalGodelBinaryValue_zero,hu']
    have hT : godelPresentationValue A (w 3) = godelPresentationValue A (w 2) ∩ godelPresentationValue A q := by
      calc _ = internalGodelBinaryValue (4 : V) (godelPresentationValue A (w 2))
            (godelPresentationValue A (w 1)) := IsPresentedBinary.value ht
           _ = _ := by rw [internalGodelBinaryValue_four,hv']
    have hmm : godelPresentationValue A p ∈ godelPresentationValue A (w 2) := hS ▸ mem_doubleton_iff.mpr (Or.inl rfl)
    exact (mem_inter_iff.mp (hT ▸ hEq'.symm ▸ hmm)).2
  · intro h
    obtain ⟨n,c,d,v,hv,hc,hd,hC,hD⟩ := exists_common_godelPresentations hp hq
    let row := fun b ↦ internalGodelPresentationCode n b v
    let s := internalGodelBinary (0 : V) c c
    let t := internalGodelBinary (4 : V) s d
    have hPool {b : V} (hb : IsInternalGodelExpression (succ n) b) :
        row b ∈ internalGodelPresentationPool A :=
      mem_internalGodelPresentationPool_iff.mpr ⟨_,isInternalGodelPresentationOf_code_iff.mpr ⟨hb,hv,rfl⟩⟩
    have hZero : (0 : V) ∈ (5 : V) := (mem_natCast_iff_exists_fin 5 _).mpr ⟨(0 : Fin 5),rfl⟩
    have hFour : (4 : V) ∈ (5 : V) := (mem_natCast_iff_exists_fin 5 _).mpr ⟨(4 : Fin 5),rfl⟩
    have hs : IsInternalGodelExpression (succ n) s := isInternalGodelExpression_binary_iff.mpr ⟨hZero,hc,hc⟩
    have ht : IsInternalGodelExpression (succ n) t := isInternalGodelExpression_binary_iff.mpr ⟨hFour,hs,hd⟩
    refine ⟨![row c,row d,row s,row t], Fin.cases (hPool hc) (Fin.cases (hPool hd)
      (Fin.cases (hPool hs) (Fin.cases (hPool ht) (fun i ↦ Fin.elim0 i)))),
      (eval_presentedMembershipBody _).mpr ⟨
      (kpair_mem_internalGodelIndependentEqualityQueries_iff_value (hPool hc) hp).mpr hC,
      (kpair_mem_internalGodelIndependentEqualityQueries_iff_value (hPool hd) hq).mpr hD,
      ⟨n,c,c,v,rfl,rfl,rfl⟩,⟨n,s,d,v,rfl,rfl,rfl⟩,
      (kpair_mem_internalGodelIndependentEqualityQueries_iff_value (hPool ht) (hPool hs)).mpr ?_⟩⟩
    have hS : godelPresentationValue A (row s) = doubleton (godelPresentationValue A p) (godelPresentationValue A p) := by
      simp only [row,s,godelPresentationValue_code,internalGodelEval_binary,internalGodelBinaryValue_zero]
      rw [← godelPresentationValue_code A n c v,hC]
    have hT : godelPresentationValue A (row t) = godelPresentationValue A (row s) ∩ godelPresentationValue A q := by
      simp only [row,t,godelPresentationValue_code,internalGodelEval_binary,internalGodelBinaryValue_four]
      rw [← godelPresentationValue_code A n d v,hD]
    rw [hT,hS]
    apply mem_ext
    intro z
    rw [mem_inter_iff,mem_doubleton_iff]
    exact ⟨And.left,fun hz ↦ ⟨hz,(hz.elim id id) ▸ h⟩⟩

/-- This reads the full membership relation in any transitive carrier
which contains the displayed tables; the output sets need not be in it. -/
theorem evalInSet_godelPresentedMembershipFormula_iff {M A p q : V} (hM : IsTransitive M)
    (hp : p ∈ internalGodelPresentationPool A) (hq : q ∈ internalGodelPresentationPool A)
    (he : ∀ i, (![p,q,internalGodelPresentationPool A,internalGodelIndependentEqualityQueries A] :
      Fin 4 → V) i ∈ M) :
    evalInSet M ![p,q,internalGodelPresentationPool A,internalGodelIndependentEqualityQueries A]
      Empty.elim godelPresentedMembershipFormula ↔ godelPresentationValue A p ∈ godelPresentationValue A q :=
  (godelPresentedMembershipFormula_membershipBounded.evalInSet_iff
    (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim he (fun i ↦ nomatch i)).trans
    (eval_godelPresentedMembershipFormula_iff hp hq)

end LO.FirstOrder.SetTheory
