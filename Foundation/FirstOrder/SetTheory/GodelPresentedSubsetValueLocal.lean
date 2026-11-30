module

public import Foundation.FirstOrder.SetTheory.GodelPresentedMembership
public import Foundation.FirstOrder.SetTheory.GodelPresentedSeedLocal
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Ask about a *named* member of A by probing its full output through
an actual seed presentation. Slots a,p,A,P,E. -/
def godelPresentedNamedMembership : Semisentence ℒₛₑₜ 5 :=
  membershipBex #3 (godelPresentedSeedValueFormula.subst ![#0,#1,#3,#4,#5] ⋏
    godelPresentedMembershipFormula.subst ![#0,#2,#4,#5])

theorem godelPresentedNamedMembership_membershipBounded :
    IsMembershipBounded godelPresentedNamedMembership :=
  .bex _ (.and (godelPresentedSeedValueFormula_membershipBounded.subst _)
    (godelPresentedMembershipFormula_membershipBounded.subst _))

/-- Match an arbitrary presentation to an actual named subset. Slots
p,x,A,P,E,S. The two subset guards are essential: agreement on A alone
could not rule out additional output members outside A. -/
def godelPresentedSubsetValueFormula : Semisentence ℒₛₑₜ 6 :=
  .rel Language.Set.Rel.mem ![#0,#5] ⋏
    (membershipBall #1 (.rel Language.Set.Rel.mem ![#0,#3]) ⋏
      membershipBall #2 (.rel Language.Set.Rel.mem ![#0,#2] ⭤
        godelPresentedNamedMembership.subst ![#0,#1,#3,#4,#5]))

theorem godelPresentedSubsetValueFormula_membershipBounded :
    IsMembershipBounded godelPresentedSubsetValueFormula :=
  .and (.rel _ _) (.and (.ball _ (.rel _ _))
    (.ball _ (.and ((IsMembershipBounded.rel _ _).imp (godelPresentedNamedMembership_membershipBounded.subst _))
      ((godelPresentedNamedMembership_membershipBounded.subst _).imp (.rel _ _)))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem godelPresentation_mem_fullOutputSubsetQueries_iff {A p : V}
    (hp : p ∈ internalGodelPresentationPool A) :
    p ∈ internalGodelFullOutputSubsetQueries A ↔ godelPresentationValue A p ⊆ A := by
  obtain ⟨_,n,c,v,rfl,hc,hv,_⟩ := mem_internalGodelPresentationPool_iff.mp hp
  rw [godelPresentationValue_code,internalGodelPresentationCode,internalGodelSubsetQuery_mem_iff]
  simp only [hc,hv,true_and]

omit [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] in
private theorem eval_namedSubst {m n : ℕ} (φ : Semisentence ℒₛₑₜ m)
    (σ : Fin m → Semiterm ℒₛₑₜ Empty n) (e : Fin n → V) (u : Fin m → V)
    (h : ∀ i, (σ i).valm V e Empty.elim = u i) :
    V ⊧/e (φ.subst σ) ↔ V ⊧/u φ := by
  rw [Semiformula.eval_substs,funext h]

theorem eval_godelPresentedNamedMembership_iff {A p a : V}
    (hp : p ∈ internalGodelPresentationPool A) (ha : a ∈ A) :
    V ⊧/![a,p,A,internalGodelPresentationPool A,internalGodelIndependentEqualityQueries A]
      godelPresentedNamedMembership ↔ a ∈ godelPresentationValue A p := by
  let P := internalGodelPresentationPool A
  let E := internalGodelIndependentEqualityQueries A
  let e : Fin 5 → V := ![a,p,A,P,E]
  have hRaw : V ⊧/e godelPresentedNamedMembership ↔
      ∃ q ∈ P, godelPresentationValue A q = a ∧ godelPresentationValue A q ∈ godelPresentationValue A p := by
    rw [godelPresentedNamedMembership,eval_membershipBex]
    apply exists_congr
    intro q
    apply and_congr_right
    intro hq
    rw [LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq]
    apply and_congr
    · exact (eval_namedSubst (m := 5) _ _ _ ![q,a,A,P,E] (by intro j; fin_cases j <;> rfl)).trans
        (eval_godelPresentedSeedValueFormula_iff hq (mem_union_iff.mpr (.inl ha)))
    · exact (eval_namedSubst (m := 4) _ _ _ ![q,p,P,E] (by intro j; fin_cases j <;> rfl)).trans
        (eval_godelPresentedMembershipFormula_iff hq hp)
  rw [hRaw]
  constructor
  · rintro ⟨q,_,rfl,h⟩
    exact h
  · intro h
    obtain ⟨q,hq,hProbe⟩ := exists_godelSeedVariableProbe (mem_union_iff.mpr (.inl ha))
    have hVal := godelSeedVariableProbe_value hq hProbe
    exact ⟨q,hq,hVal,hVal ▸ h⟩

theorem evalInSet_godelPresentedSubsetValueFormula_iff {M A p x : V} (hM : IsTransitive M)
    (hp : p ∈ internalGodelPresentationPool A)
    (he : ∀ i, (![p,x,A,internalGodelPresentationPool A,internalGodelIndependentEqualityQueries A,
      internalGodelFullOutputSubsetQueries A] : Fin 6 → V) i ∈ M) :
    evalInSet M ![p,x,A,internalGodelPresentationPool A,internalGodelIndependentEqualityQueries A,
      internalGodelFullOutputSubsetQueries A] Empty.elim godelPresentedSubsetValueFormula ↔
      godelPresentationValue A p = x ∧ x ⊆ A := by
  let P := internalGodelPresentationPool A
  let E := internalGodelIndependentEqualityQueries A
  let e : Fin 6 → V := ![p,x,A,P,E,internalGodelFullOutputSubsetQueries A]
  rw [godelPresentedSubsetValueFormula_membershipBounded.evalInSet_iff
    (fun a ha b hb ↦ hM.transitive a ha b hb) e Empty.elim he (fun i ↦ nomatch i)]
  have hRaw : V ⊧/e godelPresentedSubsetValueFormula ↔ godelPresentationValue A p ⊆ A ∧
      x ⊆ A ∧ ∀ a ∈ A, a ∈ x ↔ a ∈ godelPresentationValue A p := by
    simp only [godelPresentedSubsetValueFormula,LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq,
      Semiformula.eval_rel₂,eval_membershipBall,Semiterm.val_bvar,Matrix.cons_val,
      LogicalConnective.HomClass.map_iff,LogicalConnective.Prop.iff_eq]
    apply and_congr (godelPresentation_mem_fullOutputSubsetQueries_iff hp)
    apply and_congr_right
    intro _
    apply forall_congr'
    intro a
    apply forall_congr'
    intro ha
    apply iff_congr Iff.rfl
    exact (eval_namedSubst (m := 5) _ _ _ ![a,p,A,P,E] (by intro j; fin_cases j <;> rfl)).trans
      (eval_godelPresentedNamedMembership_iff hp ha)
  rw [hRaw]
  constructor
  · rintro ⟨hVal,hx,hEq⟩
    exact ⟨subset_antisymm (fun a ha ↦ (hEq a (hVal a ha)).mpr ha)
      (fun a ha ↦ (hEq a (hx a ha)).mp ha),hx⟩
  · rintro ⟨rfl,hx⟩
    exact ⟨hx,hx,fun _ _ ↦ Iff.rfl⟩

end LO.FirstOrder.SetTheory
