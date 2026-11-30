module

public import Foundation.FirstOrder.SetTheory.BoundedSetRelations
public import Foundation.FirstOrder.SetTheory.BoundedPairEnumeration
public import Foundation.FirstOrder.SetTheory.GodelOperations
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- A bounded graph of relative complementation, with both inclusions
checked using only members of the output and the first input. -/
def boundedGodelDiffGraph (T A B : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall T
    (.rel Language.Set.Rel.mem ![#0,Rew.bShift A] ⋏
      .nrel Language.Set.Rel.mem ![#0,Rew.bShift B]) ⋏
  membershipBall A
    (.nrel Language.Set.Rel.mem ![#0,Rew.bShift B] ➝
      .rel Language.Set.Rel.mem ![#0,Rew.bShift T])

def boundedGodelInterGraph (T A B : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall T
    (.rel Language.Set.Rel.mem ![#0,Rew.bShift A] ⋏
      .rel Language.Set.Rel.mem ![#0,Rew.bShift B]) ⋏
  membershipBall A
    (.rel Language.Set.Rel.mem ![#0,Rew.bShift B] ➝
      .rel Language.Set.Rel.mem ![#0,Rew.bShift T])

def boundedGodelMembershipRestrictionGraph (T A B : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  membershipBall T (boundedPairComponents #0
    (.rel Language.Set.Rel.mem ![#0,boundedLiftTerm 3 A] ⋏
      (.rel Language.Set.Rel.mem ![#1,boundedLiftTerm 3 B] ⋏
        .rel Language.Set.Rel.mem ![#0,#1]))) ⋏
  membershipBall A (membershipBall (Rew.bShift B)
    (.rel Language.Set.Rel.mem ![#1,#0] ➝
      membershipBex (boundedLiftTerm 2 T) (boundedKPairGraph #0 #2 #1)))

/-- The first component of an output Kuratowski pair is bounded by a
member of that pair. Thus even nested-pair formation needs no free
existential intermediate value. -/
def boundedGodelNestedPairGraph (T x y z : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  membershipBex T (membershipBex #0
    (boundedKPairGraph #0 (boundedLiftTerm 2 x) (boundedLiftTerm 2 y) ⋏
      boundedKPairGraph (boundedLiftTerm 2 T) #0 (boundedLiftTerm 2 z)))

theorem boundedGodelDiffGraph_membershipBounded (T A B : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedGodelDiffGraph T A B) :=
  .and (.ball T (.and (.rel _ _) (.nrel _ _)))
    (.ball A ((IsMembershipBounded.nrel _ _).imp (.rel _ _)))

theorem boundedGodelInterGraph_membershipBounded (T A B : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedGodelInterGraph T A B) :=
  .and (.ball T (.and (.rel _ _) (.rel _ _)))
    (.ball A ((IsMembershipBounded.rel _ _).imp (.rel _ _)))

theorem boundedGodelMembershipRestrictionGraph_membershipBounded
    (T A B : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedGodelMembershipRestrictionGraph T A B) :=
  .and (.ball T (boundedPairComponents_membershipBounded #0
    (.and (.rel _ _) (.and (.rel _ _) (.rel _ _)))))
    (.ball A (.ball _ ((IsMembershipBounded.rel _ _).imp
      (.bex _ (boundedKPairGraph_membershipBounded _ _ _)))))

theorem boundedGodelNestedPairGraph_membershipBounded (T x y z : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedGodelNestedPairGraph T x y z) :=
  .bex T (.bex #0 (.and (boundedKPairGraph_membershipBounded _ _ _)
    (boundedKPairGraph_membershipBounded _ _ _)))

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

theorem eval_boundedGodelDiffGraph (T A B : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedGodelDiffGraph T A B) ↔
      T.valm V e ε = A.valm V e ε \ B.valm V e ε := by
  have hRaw : Semiformula.Evalm V e ε (boundedGodelDiffGraph T A B) ↔
      (∀ x ∈ T.valm V e ε, x ∈ A.valm V e ε ∧ x ∉ B.valm V e ε) ∧
        ∀ x ∈ A.valm V e ε, x ∉ B.valm V e ε → x ∈ T.valm V e ε := by
    rw [boundedGodelDiffGraph,LogicalConnective.HomClass.map_and,
      eval_membershipBall,eval_membershipBall]
    simp only [LogicalConnective.HomClass.map_and,LogicalConnective.HomClass.map_imply,
      Semiformula.eval_rel₂,Semiformula.eval_nrel₂,Semiterm.val_bShift,
      Semiterm.val_bvar]
    rfl
  rw [hRaw,mem_ext_iff]
  constructor
  · rintro ⟨h₁,h₂⟩ x
    rw [mem_sdiff_iff]
    exact ⟨h₁ x,fun h ↦ h₂ x h.1 h.2⟩
  · intro h
    refine ⟨?_,?_⟩
    · intro x hx
      exact mem_sdiff_iff.mp ((h x).mp hx)
    · intro x hx hn
      exact (h x).mpr (mem_sdiff_iff.mpr ⟨hx,hn⟩)

theorem eval_boundedGodelInterGraph (T A B : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedGodelInterGraph T A B) ↔
      T.valm V e ε = A.valm V e ε ∩ B.valm V e ε := by
  have hRaw : Semiformula.Evalm V e ε (boundedGodelInterGraph T A B) ↔
      (∀ x ∈ T.valm V e ε, x ∈ A.valm V e ε ∧ x ∈ B.valm V e ε) ∧
        ∀ x ∈ A.valm V e ε, x ∈ B.valm V e ε → x ∈ T.valm V e ε := by
    rw [boundedGodelInterGraph,LogicalConnective.HomClass.map_and,
      eval_membershipBall,eval_membershipBall]
    simp only [LogicalConnective.HomClass.map_and,LogicalConnective.HomClass.map_imply,
      Semiformula.eval_rel₂,Semiterm.val_bShift,Semiterm.val_bvar]
    rfl
  rw [hRaw,mem_ext_iff]
  constructor
  · rintro ⟨h₁,h₂⟩ x
    rw [mem_inter_iff]
    exact ⟨h₁ x,fun h ↦ h₂ x h.1 h.2⟩
  · intro h
    refine ⟨?_,?_⟩
    · intro x hx
      exact mem_inter_iff.mp ((h x).mp hx)
    · intro x hx hn
      exact (h x).mpr (mem_inter_iff.mpr ⟨hx,hn⟩)

theorem eval_boundedGodelNestedPairGraph (T x y z : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedGodelNestedPairGraph T x y z) ↔
      T.valm V e ε = ⟨⟨x.valm V e ε,y.valm V e ε⟩ₖ,z.valm V e ε⟩ₖ := by
  have hLift (u q : V) (t : Semiterm ℒₛₑₜ ξ n) :
      (boundedLiftTerm 2 t).valm V (q :> u :> e) ε = t.valm V e ε :=
    eval_boundedLiftTerm 2 ![q,u] e ε t
  have hRaw : Semiformula.Evalm V e ε (boundedGodelNestedPairGraph T x y z) ↔
      ∃ u ∈ T.valm V e ε, ∃ q ∈ u,
        q = ⟨x.valm V e ε,y.valm V e ε⟩ₖ ∧
          T.valm V e ε = ⟨q,z.valm V e ε⟩ₖ := by
    simp [boundedGodelNestedPairGraph,eval_boundedKPairGraph_iff,hLift]
  rw [hRaw]
  constructor
  · rintro ⟨u,_hu,q,_hq,rfl,h⟩
    exact h
  · intro h
    refine ⟨{⟨x.valm V e ε,y.valm V e ε⟩ₖ},?_,_,by simp,rfl,h⟩
    rw [h]
    simp [kpair]

theorem eval_boundedGodelMembershipRestrictionGraph (T A B : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedGodelMembershipRestrictionGraph T A B) ↔
      T.valm V e ε = membershipRestriction (A.valm V e ε) (B.valm V e ε) := by
  have hLift3 (p x y : V) (t : Semiterm ℒₛₑₜ ξ n) :
      (boundedLiftTerm 3 t).valm V (x :> y :> p :> e) ε = t.valm V e ε :=
    eval_boundedLiftTerm 3 ![x,y,p] e ε t
  have hLift2 (x y : V) :
      (boundedLiftTerm 2 T).valm V (y :> x :> e) ε = T.valm V e ε :=
    eval_boundedLiftTerm 2 ![y,x] e ε T
  have hRaw : Semiformula.Evalm V e ε (boundedGodelMembershipRestrictionGraph T A B) ↔
      (∀ p ∈ T.valm V e ε, ∃ x y, p = ⟨x,y⟩ₖ ∧
        x ∈ A.valm V e ε ∧ y ∈ B.valm V e ε ∧ x ∈ y) ∧
      ∀ x ∈ A.valm V e ε, ∀ y ∈ B.valm V e ε, x ∈ y →
        ∃ p ∈ T.valm V e ε, p = ⟨x,y⟩ₖ := by
    rw [boundedGodelMembershipRestrictionGraph,LogicalConnective.HomClass.map_and,
      eval_membershipBall,eval_membershipBall]
    simp only [eval_membershipBall,eval_membershipBex,eval_boundedPairComponents,
      LogicalConnective.HomClass.map_and,LogicalConnective.HomClass.map_imply,
      eval_boundedKPairGraph_iff,Semiformula.eval_rel₂,hLift2,hLift3,
      Semiterm.val_bShift,Semiterm.val_bvar,Matrix.cons_val_zero]
    rfl
  rw [hRaw,mem_ext_iff]
  constructor
  · rintro ⟨h₁,h₂⟩ p
    constructor
    · intro hp
      obtain ⟨x,y,rfl,hx,hy,hxy⟩ := h₁ p hp
      exact mem_membershipRestriction_iff.mpr ⟨x,hx,y,hy,hxy,rfl⟩
    · intro hp
      obtain ⟨x,hx,y,hy,hxy,rfl⟩ := mem_membershipRestriction_iff.mp hp
      obtain ⟨p,hp,rfl⟩ := h₂ x hx y hy hxy
      exact hp
  · intro h
    refine ⟨?_,?_⟩
    · intro p hp
      obtain ⟨x,hx,y,hy,hxy,hp⟩ := mem_membershipRestriction_iff.mp ((h p).mp hp)
      exact ⟨x,y,hp,hx,hy,hxy⟩
    · intro x hx y hy hxy
      exact ⟨⟨x,y⟩ₖ,(h _).mpr (mem_membershipRestriction_iff.mpr ⟨x,hx,y,hy,hxy,rfl⟩),rfl⟩

/-- Existential enumeration of genuine left-nested triple rows. The
opaque body sees the three components, not an intermediate pair code. -/
def boundedGodelTripleRows (R : Semiterm ℒₛₑₜ ξ n)
    (φ : Semiformula ℒₛₑₜ ξ (n + 3)) : Semiformula ℒₛₑₜ ξ n :=
  boundedPairRows R (boundedPairComponents #0
    (φ.subst (Fin.cases #0 (Fin.cases #1 (Fin.cases #3
      (fun i ↦ #(i.succ.succ.succ.succ)))))))

theorem boundedGodelTripleRows_membershipBounded (R : Semiterm ℒₛₑₜ ξ n)
    {φ : Semiformula ℒₛₑₜ ξ (n + 3)} (hφ : IsMembershipBounded φ) :
    IsMembershipBounded (boundedGodelTripleRows R φ) :=
  boundedPairRows_membershipBounded R
    (boundedPairComponents_membershipBounded #0 (hφ.subst _))

def boundedGodelInverseGraph (T R : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall T (boundedPairComponents #0
    (boundedPairMemGraph (boundedLiftTerm 3 R) #1 #0)) ⋏
  ∼ boundedPairRows R (∼ membershipBex (boundedLiftTerm 2 T)
    (boundedKPairGraph #0 #2 #1))

theorem boundedGodelInverseGraph_membershipBounded (T R : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedGodelInverseGraph T R) :=
  .and (.ball T (boundedPairComponents_membershipBounded #0
    (boundedPairMemGraph_membershipBounded _ _ _)))
    (boundedPairRows_membershipBounded R
      (.neg (.bex _ (boundedKPairGraph_membershipBounded _ _ _)))).neg

def boundedGodelPermutationRow (cycle : Bool)
    (T x y z : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  if cycle then boundedGodelNestedPairGraph T z x y
  else boundedGodelNestedPairGraph T x z y

theorem boundedGodelPermutationRow_membershipBounded (cycle : Bool)
    (T x y z : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedGodelPermutationRow cycle T x y z) := by
  cases cycle <;> exact boundedGodelNestedPairGraph_membershipBounded _ _ _ _

def boundedGodelTriplePermutationGraph (cycle : Bool)
    (T R : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall T (boundedGodelTripleRows (Rew.bShift R)
    (boundedGodelPermutationRow cycle #3 #0 #1 #2)) ⋏
  ∼ boundedGodelTripleRows R
    (∼ membershipBex (boundedLiftTerm 3 T)
      (boundedGodelPermutationRow cycle #0 #1 #2 #3))

theorem boundedGodelTriplePermutationGraph_membershipBounded (cycle : Bool)
    (T R : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedGodelTriplePermutationGraph cycle T R) :=
  .and (.ball T (boundedGodelTripleRows_membershipBounded _
    (boundedGodelPermutationRow_membershipBounded _ _ _ _ _)))
    (boundedGodelTripleRows_membershipBounded R
      (.neg (.bex _ (boundedGodelPermutationRow_membershipBounded _ _ _ _ _)))).neg

theorem eval_boundedGodelTripleRows (R : Semiterm ℒₛₑₜ ξ n)
    (φ : Semiformula ℒₛₑₜ ξ (n + 3)) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedGodelTripleRows R φ) ↔
      ∃ x y z, ⟨⟨x,y⟩ₖ,z⟩ₖ ∈ R.valm V e ε ∧
        Semiformula.Evalm V (x :> y :> z :> e) ε φ := by
  have hBody (x y q z : V) :
      Semiformula.Evalm V (x :> y :> q :> z :> e) ε
        (φ.subst (Fin.cases #0 (Fin.cases #1 (Fin.cases #3
          (fun i ↦ #(i.succ.succ.succ.succ)))))) ↔
        Semiformula.Evalm V (x :> y :> z :> e) ε φ := by
    rw [Semiformula.eval_substs]
    apply iff_of_eq
    apply congrArg (fun w ↦ Semiformula.Evalm V w ε φ)
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl
      (fun l ↦ Fin.cases rfl (fun _ ↦ rfl) l) j) i
  simp only [boundedGodelTripleRows,eval_boundedPairRows,eval_boundedPairComponents,
    Semiterm.val_bvar,Matrix.cons_val_zero,hBody]
  constructor
  · rintro ⟨q,z,hq,x,y,rfl,hφ⟩
    exact ⟨x,y,z,hq,hφ⟩
  · rintro ⟨x,y,z,hRow,hφ⟩
    exact ⟨⟨x,y⟩ₖ,z,hRow,x,y,rfl,hφ⟩

theorem eval_boundedGodelPermutationRow (cycle : Bool)
    (T x y z : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedGodelPermutationRow cycle T x y z) ↔
      T.valm V e ε =
        if cycle then ⟨⟨z.valm V e ε,x.valm V e ε⟩ₖ,y.valm V e ε⟩ₖ
        else ⟨⟨x.valm V e ε,z.valm V e ε⟩ₖ,y.valm V e ε⟩ₖ := by
  cases cycle <;> exact eval_boundedGodelNestedPairGraph _ _ _ _ e ε

theorem eval_boundedGodelInverseGraph (T R : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedGodelInverseGraph T R) ↔
      T.valm V e ε = inverse (R.valm V e ε) := by
  classical
  have hLift3 (p x y : V) :
      (boundedLiftTerm 3 R).valm V (x :> y :> p :> e) ε = R.valm V e ε :=
    eval_boundedLiftTerm 3 ![x,y,p] e ε R
  have hLift2 (x y : V) :
      (boundedLiftTerm 2 T).valm V (x :> y :> e) ε = T.valm V e ε :=
    eval_boundedLiftTerm 2 ![x,y] e ε T
  have hRaw : Semiformula.Evalm V e ε (boundedGodelInverseGraph T R) ↔
      (∀ p ∈ T.valm V e ε, ∃ x y, p = ⟨x,y⟩ₖ ∧ ⟨y,x⟩ₖ ∈ R.valm V e ε) ∧
        ∀ x y, ⟨x,y⟩ₖ ∈ R.valm V e ε → ⟨y,x⟩ₖ ∈ T.valm V e ε := by
    rw [boundedGodelInverseGraph,LogicalConnective.HomClass.map_and,
      eval_membershipBall,LogicalConnective.HomClass.map_neg,eval_boundedPairRows]
    simp only [eval_boundedPairComponents,eval_boundedPairMemGraph_iff,
      LogicalConnective.HomClass.map_neg,eval_membershipBex,eval_boundedKPairGraph_iff,
      hLift3,hLift2,Semiterm.val_bvar,Matrix.cons_val_zero]
    simp [LogicalConnective.Prop.neg_eq,LogicalConnective.Prop.and_eq,
      Matrix.cons_val_one]
  rw [hRaw,mem_ext_iff]
  constructor
  · rintro ⟨h₁,h₂⟩ p
    constructor
    · intro hp
      obtain ⟨x,y,rfl,h⟩ := h₁ p hp
      exact mem_inverse_iff.mpr ⟨y,x,h,rfl⟩
    · intro hp
      obtain ⟨x,y,h,rfl⟩ := mem_inverse_iff.mp hp
      exact h₂ x y h
  · intro h
    refine ⟨?_,?_⟩
    · intro p hp
      obtain ⟨x,y,hxy,hp⟩ := mem_inverse_iff.mp ((h p).mp hp)
      exact ⟨y,x,hp,hxy⟩
    · intro x y hxy
      exact (h _).mpr (mem_inverse_iff.mpr ⟨x,y,hxy,rfl⟩)

theorem eval_boundedGodelTriplePermutationGraph (cycle : Bool)
    (T R : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedGodelTriplePermutationGraph cycle T R) ↔
      T.valm V e ε =
        if cycle then tripleCycle (R.valm V e ε) else tripleSwap (R.valm V e ε) := by
  classical
  let F : V → V → V → V := fun x y z ↦
    if cycle then ⟨⟨z,x⟩ₖ,y⟩ₖ else ⟨⟨x,z⟩ₖ,y⟩ₖ
  let Q : V := if cycle then tripleCycle (R.valm V e ε) else tripleSwap (R.valm V e ε)
  have hImage (p : V) : p ∈ Q ↔
      ∃ x y z, ⟨⟨x,y⟩ₖ,z⟩ₖ ∈ R.valm V e ε ∧ p = F x y z := by
    cases cycle <;> simp only [Q,F,Bool.false_eq_true,ite_false,ite_true,
      mem_tripleCycle_iff,mem_tripleSwap_iff]
  have hLift3 (x y z : V) :
      (boundedLiftTerm 3 T).valm V (x :> y :> z :> e) ε = T.valm V e ε :=
    eval_boundedLiftTerm 3 ![x,y,z] e ε T
  have hRaw : Semiformula.Evalm V e ε (boundedGodelTriplePermutationGraph cycle T R) ↔
      (∀ p ∈ T.valm V e ε, ∃ x y z,
        ⟨⟨x,y⟩ₖ,z⟩ₖ ∈ R.valm V e ε ∧ p = F x y z) ∧
      ∀ x y z, ⟨⟨x,y⟩ₖ,z⟩ₖ ∈ R.valm V e ε → F x y z ∈ T.valm V e ε := by
    rw [boundedGodelTriplePermutationGraph,LogicalConnective.HomClass.map_and,
      eval_membershipBall,LogicalConnective.HomClass.map_neg,eval_boundedGodelTripleRows]
    simp only [eval_boundedGodelTripleRows,eval_boundedGodelPermutationRow,
      LogicalConnective.HomClass.map_neg,eval_membershipBex,
      hLift3,Semiterm.val_bShift,Semiterm.val_bvar,Matrix.cons_val_zero]
    simp [F,LogicalConnective.Prop.neg_eq,LogicalConnective.Prop.and_eq,
      Matrix.cons_val_one]
  change Semiformula.Evalm V e ε (boundedGodelTriplePermutationGraph cycle T R) ↔ T.valm V e ε = Q
  rw [hRaw,mem_ext_iff]
  constructor
  · rintro ⟨h₁,h₂⟩ p
    constructor
    · intro hp
      exact (hImage p).mpr (h₁ p hp)
    · intro hp
      obtain ⟨x,y,z,hRow,rfl⟩ := (hImage p).mp hp
      exact h₂ x y z hRow
  · intro h
    refine ⟨?_,?_⟩
    · intro p hp
      exact (hImage p).mp ((h p).mp hp)
    · intro x y z hRow
      exact (h _).mpr ((hImage _).mpr ⟨x,y,z,hRow,rfl⟩)

/-- The fixed five binary primitive operations. The label is an
external finite selector, not a restriction on native expression depth. -/
noncomputable def godelBinaryOperation (i : Fin 5) (a b : V) : V :=
  ![doubleton a b,a ×ˢ b,membershipRestriction a b,a \ b,a ∩ b] i

noncomputable def godelUnaryOperation (i : Fin 5) (a : V) : V :=
  ![⋃ˢ a,domain a,inverse a,tripleCycle a,tripleSwap a] i

instance godelBinaryOperation.definable (i : Fin 5) :
    ℒₛₑₜ-function₂[V] (godelBinaryOperation i) := by
  fin_cases i
  · change ℒₛₑₜ-function₂[V] doubleton; infer_instance
  · change ℒₛₑₜ-function₂[V] prod; infer_instance
  · change ℒₛₑₜ-function₂[V] membershipRestriction; infer_instance
  · change ℒₛₑₜ-function₂[V] sdiff; infer_instance
  · change ℒₛₑₜ-function₂[V] inter; infer_instance

instance godelUnaryOperation.definable (i : Fin 5) :
    ℒₛₑₜ-function₁[V] (godelUnaryOperation i) := by
  fin_cases i
  · change ℒₛₑₜ-function₁[V] sUnion; infer_instance
  · change ℒₛₑₜ-function₁[V] domain; infer_instance
  · change ℒₛₑₜ-function₁[V] inverse; infer_instance
  · change ℒₛₑₜ-function₁[V] tripleCycle; infer_instance
  · change ℒₛₑₜ-function₁[V] tripleSwap; infer_instance

/-- Literal syntax for the five binary primitive graphs. No formula is
chosen separately in each model. -/
def boundedGodelBinaryGraph (i : Fin 5) (T A B : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  ![boundedDoubletonGraph T A B,boundedProdGraph T A B,
    boundedGodelMembershipRestrictionGraph T A B,
    boundedGodelDiffGraph T A B,boundedGodelInterGraph T A B] i

def boundedGodelUnaryGraph (i : Fin 5) (T R : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  ![boundedSUnionGraph T R,boundedDomainGraph T R,boundedGodelInverseGraph T R,
    boundedGodelTriplePermutationGraph true T R,
    boundedGodelTriplePermutationGraph false T R] i

theorem boundedGodelBinaryGraph_membershipBounded (i : Fin 5)
    (T A B : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedGodelBinaryGraph i T A B) := by
  fin_cases i
  · exact boundedDoubletonGraph_membershipBounded _ _ _
  · exact boundedProdGraph_membershipBounded _ _ _
  · exact boundedGodelMembershipRestrictionGraph_membershipBounded _ _ _
  · exact boundedGodelDiffGraph_membershipBounded _ _ _
  · exact boundedGodelInterGraph_membershipBounded _ _ _

theorem boundedGodelUnaryGraph_membershipBounded (i : Fin 5)
    (T R : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedGodelUnaryGraph i T R) := by
  fin_cases i
  · exact boundedSUnionGraph_membershipBounded _ _
  · exact boundedDomainGraph_membershipBounded _ _
  · exact boundedGodelInverseGraph_membershipBounded _ _
  · exact boundedGodelTriplePermutationGraph_membershipBounded _ _ _
  · exact boundedGodelTriplePermutationGraph_membershipBounded _ _ _

theorem eval_boundedGodelBinaryGraph (i : Fin 5) (T A B : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedGodelBinaryGraph i T A B) ↔
      T.valm V e ε = godelBinaryOperation i (A.valm V e ε) (B.valm V e ε) := by
  fin_cases i
  · exact eval_boundedDoubletonGraph_iff _ _ _ e ε
  · exact eval_boundedProdGraph_iff _ _ _ e ε
  · exact eval_boundedGodelMembershipRestrictionGraph _ _ _ e ε
  · exact eval_boundedGodelDiffGraph _ _ _ e ε
  · exact eval_boundedGodelInterGraph _ _ _ e ε

theorem eval_boundedGodelUnaryGraph (i : Fin 5) (T R : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedGodelUnaryGraph i T R) ↔
      T.valm V e ε = godelUnaryOperation i (R.valm V e ε) := by
  fin_cases i
  · exact eval_boundedSUnionGraph_iff _ _ e ε
  · exact eval_boundedDomainGraph_iff _ _ e ε
  · exact eval_boundedGodelInverseGraph _ _ e ε
  · exact eval_boundedGodelTriplePermutationGraph true _ _ e ε
  · exact eval_boundedGodelTriplePermutationGraph false _ _ e ε

end LO.FirstOrder.SetTheory
