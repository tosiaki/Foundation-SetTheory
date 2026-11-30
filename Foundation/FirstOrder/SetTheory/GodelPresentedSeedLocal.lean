module

public import Foundation.FirstOrder.SetTheory.GodelPresentedRoundValues
public import Foundation.FirstOrder.SetTheory.InternalGodelPresentationConstructorLocal
public import Foundation.FirstOrder.SetTheory.BoundedPairEnumeration
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- The probe `t` names either the seed carrier (variable zero in arity
zero) or an actual member (variable one in arity one). Slots: t,x,A. -/
def godelSeedVariableProbe : Semisentence ℒₛₑₜ 3 :=
  boundedPairComponents #0 (boundedPairComponents #0
    (boundedGodelVarConstructor #1 #0 ⋏
      ((boundedNumeralGraph 0 #0 ⋏ .rel Language.Set.Rel.eq ![#5,#6]) ⋎
       (boundedNumeralGraph 1 #0 ⋏ boundedPairRows #3
         (boundedNumeralGraph 0 #0 ⋏ .rel Language.Set.Rel.eq ![#1,#7])))))

theorem godelSeedVariableProbe_membershipBounded : IsMembershipBounded godelSeedVariableProbe :=
  boundedPairComponents_membershipBounded _ (boundedPairComponents_membershipBounded _
    (.and (boundedGodelVarConstructor_membershipBounded _ _)
      (.or (.and (boundedNumeralGraph_membershipBounded _ _) (.rel _ _))
        (.and (boundedNumeralGraph_membershipBounded _ _) (boundedPairRows_membershipBounded _
          (.and (boundedNumeralGraph_membershipBounded _ _) (.rel _ _)))))))

/-- Saturate by full-output equality so that arbitrary-depth presentations
of old values receive the same comparison. Slots: p,x,A,P,E. -/
def godelPresentedSeedValueFormula : Semisentence ℒₛₑₜ 5 :=
  membershipBex #3 (boundedPairMemGraph #5 #1 #0 ⋏
    godelSeedVariableProbe.subst ![#0,#2,#3])

theorem godelPresentedSeedValueFormula_membershipBounded :
    IsMembershipBounded godelPresentedSeedValueFormula :=
  .bex _ (.and (boundedPairMemGraph_membershipBounded _ _ _) (godelSeedVariableProbe_membershipBounded.subst _))

/-- Pull back an actual seed relation across denotations. Slots p,q,A,P,E,R.
Quantify only over actual rows of the order and the guarded pool. -/
def godelPresentedSeedLtFormula : Semisentence ℒₛₑₜ 6 :=
  boundedPairRows #5 (godelPresentedSeedValueFormula.subst ![#2,#0,#4,#5,#6] ⋏
    godelPresentedSeedValueFormula.subst ![#3,#1,#4,#5,#6])

theorem godelPresentedSeedLtFormula_membershipBounded :
    IsMembershipBounded godelPresentedSeedLtFormula :=
  boundedPairRows_membershipBounded _ (.and (godelPresentedSeedValueFormula_membershipBounded.subst _)
    (godelPresentedSeedValueFormula_membershipBounded.subst _))

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem eval_godelSeedVariableProbe (e : Fin 3 → V) :
    V ⊧/e godelSeedVariableProbe ↔ ∃ n v : V,
      e 0 = internalGodelPresentationCode n (internalGodelVar n) v ∧
        ((n = 0 ∧ e 1 = e 2) ∨ (n = succ 0 ∧ (⟨0,e 1⟩ₖ : V) ∈ v)) := by
  have hRaw : V ⊧/e godelSeedVariableProbe ↔ ∃ key v : V,
      e 0 = ⟨key,v⟩ₖ ∧ ∃ n c : V, key = ⟨n,c⟩ₖ ∧ c = internalGodelVar n ∧
        ((n = 0 ∧ e 1 = e 2) ∨ (n = succ 0 ∧
          ∃ i y : V, (⟨i,y⟩ₖ : V) ∈ v ∧ i = 0 ∧ y = e 1)) := by
    simp only [godelSeedVariableProbe,eval_boundedPairComponents,eval_boundedPairRows,
      LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq,
      LogicalConnective.HomClass.map_or,LogicalConnective.Prop.or_eq,
      eval_boundedGodelVarConstructor,eval_boundedNumeralGraph_iff,Semiformula.eval_rel₂,
      Semiterm.val_bvar,Matrix.cons_val]
    rfl
  rw [hRaw]
  constructor
  · rintro ⟨key,v,hKey,n,c,rfl,rfl,h | ⟨hn,_,_,hxy,rfl,rfl⟩⟩
    · exact ⟨n,v,hKey,Or.inl h⟩
    · exact ⟨n,v,hKey,Or.inr ⟨hn,hxy⟩⟩
  · rintro ⟨n,v,hCode,h | ⟨hn,hrow⟩⟩
    · exact ⟨_,v,hCode,n,_,rfl,rfl,Or.inl h⟩
    · exact ⟨_,v,hCode,n,_,rfl,rfl,Or.inr ⟨hn,0,_,hrow,rfl,rfl⟩⟩

theorem godelSeedVariableProbe_value {p x A : V} (hp : p ∈ internalGodelPresentationPool A)
    (h : V ⊧/![p,x,A] godelSeedVariableProbe) : godelPresentationValue A p = x := by
  obtain ⟨n,v,hCode,hCase⟩ := (eval_godelSeedVariableProbe _).mp h
  change p = internalGodelPresentationCode n (internalGodelVar n) v at hCode
  subst p
  obtain ⟨_,hOf⟩ := mem_internalGodelPresentationPool_iff.mp hp
  have hv := (isInternalGodelPresentationOf_code_iff.mp hOf).2.1
  rw [godelPresentationValue_code,internalGodelEval_var]
  rcases hCase with ⟨rfl,hx⟩ | ⟨rfl,hxy⟩
  · exact (internalGodelInputAssignment_zero hv).trans hx.symm
  · exact (internalGodelInputAssignment_succ hv (mem_succ_self _)).trans (value_eq_of_kpair_mem hv.2 hxy)

theorem exists_godelSeedVariableProbe {x A : V} (hx : x ∈ A ∪ ({A} : V)) :
    ∃ p ∈ internalGodelPresentationPool A, V ⊧/![p,x,A] godelSeedVariableProbe := by
  rcases mem_union_iff.mp hx with hx | hx
  · let v := assignmentPrepend A 0 x ∅
    have hv : IsInternalAssignment A (succ 0) v := (IsInternalAssignment.empty A).prepend hx
    let p := internalGodelPresentationCode (succ 0) (internalGodelVar (succ 0)) v
    have hp : p ∈ internalGodelPresentationPool A :=
      mem_internalGodelPresentationPool_iff.mpr ⟨_,isInternalGodelPresentationOf_code_iff.mpr
        ⟨isInternalGodelExpression_var_iff.mpr ⟨ω_succ_closed hv.1,mem_succ_self _⟩,hv,rfl⟩⟩
    obtain ⟨y,hrow,_⟩ := exists_unique_of_mem_function hv.2 0 (mem_succ_self _)
    have hy : y = x := (value_eq_of_kpair_mem hv.2 hrow).symm.trans
      (assignmentPrepend_zero (IsInternalAssignment.empty A) hx)
    exact ⟨p,hp,(eval_godelSeedVariableProbe _).mpr ⟨_,v,rfl,Or.inr ⟨rfl,hy ▸ hrow⟩⟩⟩
  · have hEq : x = A := mem_singleton_iff.mp hx
    subst x
    let p := internalGodelPresentationCode 0 (internalGodelVar 0) (∅ : V)
    have hp : p ∈ internalGodelPresentationPool A :=
      mem_internalGodelPresentationPool_iff.mpr ⟨_,isInternalGodelPresentationOf_code_iff.mpr
        ⟨isInternalGodelExpression_var_iff.mpr ⟨ω_succ_closed zero_mem_ω,mem_succ_self _⟩,
          IsInternalAssignment.empty A,rfl⟩⟩
    exact ⟨p,hp,(eval_godelSeedVariableProbe _).mpr ⟨_,∅,rfl,Or.inl ⟨rfl,rfl⟩⟩⟩

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem eval_seedSubst {m n : ℕ} (φ : Semisentence ℒₛₑₜ m)
    (σ : Fin m → Semiterm ℒₛₑₜ Empty n) (e : Fin n → V) (u : Fin m → V)
    (h : ∀ i, (σ i).valm V e Empty.elim = u i) :
    V ⊧/e (φ.subst σ) ↔ V ⊧/u φ := by
  rw [Semiformula.eval_substs,funext h]

omit [V ⊧ₘ* 𝗭𝗙] in
private theorem eval_godelPresentedSeedValueFormula (e : Fin 5 → V) :
    V ⊧/e godelPresentedSeedValueFormula ↔
      ∃ t ∈ e 3, (⟨e 0,t⟩ₖ : V) ∈ e 4 ∧ V ⊧/![t,e 1,e 2] godelSeedVariableProbe := by
  rw [godelPresentedSeedValueFormula,eval_membershipBex]
  apply exists_congr
  intro t
  apply and_congr_right
  intro _
  rw [LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq,eval_boundedPairMemGraph_iff]
  apply and_congr_right
  intro _
  exact eval_seedSubst (m := 3) _ _ _ _ (by intro i; fin_cases i <;> rfl)

/-- Full-output equality with a named seed value, independently of the
depth of the given presentation. -/
theorem eval_godelPresentedSeedValueFormula_iff {A p x : V}
    (hp : p ∈ internalGodelPresentationPool A) (hx : x ∈ A ∪ ({A} : V)) :
    V ⊧/![p,x,A,internalGodelPresentationPool A,internalGodelIndependentEqualityQueries A]
        godelPresentedSeedValueFormula ↔ godelPresentationValue A p = x := by
  rw [eval_godelPresentedSeedValueFormula]
  constructor
  · rintro ⟨t,ht,hE,hProbe⟩
    exact ((kpair_mem_internalGodelIndependentEqualityQueries_iff_value hp ht).mp hE).trans
      (godelSeedVariableProbe_value ht hProbe)
  · intro heq
    obtain ⟨t,ht,hProbe⟩ := exists_godelSeedVariableProbe hx
    exact ⟨t,ht,(kpair_mem_internalGodelIndependentEqualityQueries_iff_value hp ht).mpr
      (heq.trans (godelSeedVariableProbe_value ht hProbe).symm),hProbe⟩

/-- Exact pullback of any supported seed relation, including the original
well-order with the carrier appended at its end. No closure of M is required. -/
theorem evalInSet_godelPresentedSeedLtFormula_iff {A M R p q : V} (hM : IsTransitive M)
    (hR : R ⊆ (A ∪ ({A} : V)) ×ˢ (A ∪ ({A} : V)))
    (hp : p ∈ internalGodelPresentationPool A) (hq : q ∈ internalGodelPresentationPool A)
    (he : ∀ i, (![p,q,A,internalGodelPresentationPool A,internalGodelIndependentEqualityQueries A,R] :
      Fin 6 → V) i ∈ M) :
    evalInSet M ![p,q,A,internalGodelPresentationPool A,internalGodelIndependentEqualityQueries A,R]
        Empty.elim godelPresentedSeedLtFormula ↔ (⟨godelPresentationValue A p,godelPresentationValue A q⟩ₖ : V) ∈ R := by
  let e : Fin 6 → V := ![p,q,A,internalGodelPresentationPool A,internalGodelIndependentEqualityQueries A,R]
  rw [godelPresentedSeedLtFormula_membershipBounded.evalInSet_iff
    (fun a ha b hb ↦ hM.transitive a ha b hb) e Empty.elim he (fun i ↦ nomatch i)]
  have hRaw : V ⊧/e godelPresentedSeedLtFormula ↔ ∃ x y : V, (⟨x,y⟩ₖ : V) ∈ R ∧
      (V ⊧/![p,x,A,internalGodelPresentationPool A,internalGodelIndependentEqualityQueries A]
        godelPresentedSeedValueFormula) ∧
      V ⊧/![q,y,A,internalGodelPresentationPool A,internalGodelIndependentEqualityQueries A]
        godelPresentedSeedValueFormula := by
    rw [godelPresentedSeedLtFormula,eval_boundedPairRows]
    apply exists_congr
    intro x
    apply exists_congr
    intro y
    apply and_congr_right
    intro _
    rw [LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq]
    apply and_congr
    · exact eval_seedSubst (m := 5) _ _ _ _ (by intro i; fin_cases i <;> rfl)
    · exact eval_seedSubst (m := 5) _ _ _ _ (by intro i; fin_cases i <;> rfl)
  rw [hRaw]
  constructor
  · rintro ⟨x,y,hxy,hpx,hqy⟩
    obtain ⟨hx,hy⟩ := kpair_mem_iff.mp (hR _ hxy)
    rwa [(eval_godelPresentedSeedValueFormula_iff hp hx).mp hpx,
      (eval_godelPresentedSeedValueFormula_iff hq hy).mp hqy]
  · intro hxy
    obtain ⟨hx,hy⟩ := kpair_mem_iff.mp (hR _ hxy)
    exact ⟨_,_,hxy,(eval_godelPresentedSeedValueFormula_iff hp hx).mpr rfl,
      (eval_godelPresentedSeedValueFormula_iff hq hy).mpr rfl⟩

end LO.FirstOrder.SetTheory
