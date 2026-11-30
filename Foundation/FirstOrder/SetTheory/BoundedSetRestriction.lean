module

public import Foundation.FirstOrder.SetTheory.BoundedPairEnumeration

@[expose] public section
namespace LO.FirstOrder.SetTheory

def boundedRestrictionRow (p R A : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  .rel Language.Set.Rel.mem ![p,R] ⋏
    boundedPairComponents p (.rel Language.Set.Rel.mem ![#0,boundedLiftTerm 2 A])

private theorem boundedRestrictionRow_bounded (p R A : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedRestrictionRow p R A) :=
  .and (.rel _ _) (boundedPairComponents_membershipBounded p (.rel _ _))

/-- A literal bounded graph of restriction on arbitrary raw relations.
The row test explicitly excludes malformed rows, just as restrict does. -/
def boundedRestrictionGraph (z R A : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  membershipBall z (boundedRestrictionRow #0 (Rew.bShift R) (Rew.bShift A)) ⋏
    membershipBall R
      (boundedRestrictionRow #0 (Rew.bShift R) (Rew.bShift A) ➝
        .rel Language.Set.Rel.mem ![#0,Rew.bShift z])

theorem boundedRestrictionGraph_membershipBounded (z R A : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedRestrictionGraph z R A) :=
  .and (.ball z (boundedRestrictionRow_bounded _ _ _))
    (.ball R ((boundedRestrictionRow_bounded _ _ _).imp (.rel _ _)))

def boundedRestriction : Semisentence ℒₛₑₜ 3 := boundedRestrictionGraph #0 #1 #2

theorem boundedRestriction_membershipBounded : IsMembershipBounded boundedRestriction :=
  boundedRestrictionGraph_membershipBounded _ _ _

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

private theorem boundedRestrictionRow_eval (p R A : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedRestrictionRow p R A) ↔
      p.valm V e ε ∈ (R.valm V e ε) ↾ (A.valm V e ε) := by
  have hMem : Semiformula.Evalm V e ε (.rel Language.Set.Rel.mem ![p,R]) ↔
      p.valm V e ε ∈ R.valm V e ε := by
    simp [Semiformula.eval_rel,standardStructure]
  have hBody (x y : V) :
      Semiformula.Evalm V (x :> y :> e) ε
        (.rel Language.Set.Rel.mem ![#0,boundedLiftTerm 2 A]) ↔
          x ∈ A.valm V e ε := by
    rw [Semiformula.eval_rel]
    change x ∈ (boundedLiftTerm 2 A).valm V (x :> y :> e) ε ↔ _
    have hLift : (boundedLiftTerm 2 A).valm V (x :> y :> e) ε = A.valm V e ε :=
      eval_boundedLiftTerm 2 ![x,y] e ε A
    rw [hLift]
  simp only [boundedRestrictionRow,LogicalConnective.HomClass.map_and,hMem,
    eval_boundedPairComponents,hBody]
  rw [mem_restrict_iff]
  constructor
  · rintro ⟨hp,x,y,he,hx⟩
    exact ⟨hp,x,hx,y,he⟩
  · rintro ⟨hp,x,hx,y,he⟩
    exact ⟨hp,x,y,he,hx⟩

theorem eval_boundedRestrictionGraph_iff (z R A : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Evalm V e ε (boundedRestrictionGraph z R A) ↔
      z.valm V e ε = (R.valm V e ε) ↾ (A.valm V e ε) := by
  have hEval : Semiformula.Evalm V e ε (boundedRestrictionGraph z R A) ↔
      (∀ p ∈ z.valm V e ε, p ∈ (R.valm V e ε) ↾ (A.valm V e ε)) ∧
        ∀ p ∈ R.valm V e ε,
          p ∈ (R.valm V e ε) ↾ (A.valm V e ε) → p ∈ z.valm V e ε := by
    simp only [boundedRestrictionGraph,LogicalConnective.HomClass.map_and,
      eval_membershipBall,LogicalConnective.HomClass.map_imply,boundedRestrictionRow_eval,
      Semiterm.val_bShift,Semiterm.val_bvar,Matrix.cons_val_zero]
    simp [Semiformula.eval_rel,standardStructure]
  rw [hEval]
  constructor
  · rintro ⟨hLeft,hRight⟩
    apply mem_ext_iff.mpr
    intro p
    exact ⟨hLeft p,fun hp ↦ hRight p (restrict_subset _ _ p hp) hp⟩
  · intro h
    rw [h]
    exact ⟨fun _ hp ↦ hp,fun _ _ hp ↦ hp⟩

@[simp] theorem eval_boundedRestriction_iff (e : Fin 3 → V) :
    V ⊧/e boundedRestriction ↔ e 0 = (e 1) ↾ (e 2) :=
  eval_boundedRestrictionGraph_iff #0 #1 #2 e Empty.elim

end LO.FirstOrder.SetTheory

