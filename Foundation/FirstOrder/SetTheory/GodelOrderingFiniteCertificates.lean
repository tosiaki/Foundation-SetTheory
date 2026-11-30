module

public import Foundation.FirstOrder.SetTheory.BoundedWitnessContainers
public import Foundation.FirstOrder.SetTheory.LocalFiniteIteration
public import Foundation.FirstOrder.SetTheory.GodelOrderingLocalClosure

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Twenty named one-step values: the sixteen old order witnesses,
old carrier/order projections, and the next carrier/order. -/
def godelOrderingFiniteStepMatrix : Semisentence ℒₛₑₜ 24 :=
  boundedPi1Graph #16 #22 ⋏ (boundedPi2Graph #17 #22 ⋏
    (boundedGodelClosureStepGraph #18 #16 ⋏
      (godelOrderingStepMatrix.subst
        ![#0,#1,#2,#3,#4,#5,#6,#7,#8,#9,#10,#11,#12,#13,#14,#15,#19,#17,#16] ⋏
        boundedKPairGraph #20 #18 #19)))

theorem godelOrderingFiniteStepMatrix_membershipBounded :
    IsMembershipBounded godelOrderingFiniteStepMatrix :=
  .and (boundedPi1Graph_membershipBounded _ _)
    (.and (boundedPi2Graph_membershipBounded _ _)
      (.and (boundedGodelClosureStepGraph_membershipBounded _ _)
        (.and (godelOrderingStepMatrix_membershipBounded.subst _)
          (boundedKPairGraph_membershipBounded _ _ _))))

/-- The parameter slot is deliberately unused. Every intermediate value
is bounded by one finite certificate, not an omega hull or history. -/
def boundedGodelOrderingFiniteStep : Semisentence ℒₛₑₜ 4 :=
  boundedWitnessBlock 20 #3 godelOrderingFiniteStepMatrix

theorem boundedGodelOrderingFiniteStep_membershipBounded :
    IsMembershipBounded boundedGodelOrderingFiniteStep :=
  boundedWitnessBlock_membershipBounded _ godelOrderingFiniteStepMatrix_membershipBounded

/-- The existing native finite-iteration checker, now with the literal
bounded ordering-step matrix. Arguments: output,unused,seed,natural. -/
def godelOrderingFiniteStateFormula : Semisentence ℒₛₑₜ 4 :=
  finiteIterationCertificateGraph boundedGodelOrderingFiniteStep

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem eval_godelOrderingFiniteStepMatrix (e : Fin 24 → V) :
    V ⊧/e godelOrderingFiniteStepMatrix ↔
      e 16 = kpair.π₁ (e 22) ∧ e 17 = kpair.π₂ (e 22) ∧
        e 18 = godelClosureStep (e 16) ∧
          (V ⊧/![e 0,e 1,e 2,e 3,e 4,e 5,e 6,e 7,e 8,e 9,e 10,e 11,
            e 12,e 13,e 14,e 15,e 19,e 17,e 16] godelOrderingStepMatrix) ∧
          e 20 = ⟨e 18,e 19⟩ₖ := by
  have hValues : (fun i : Fin 19 ↦
      ((![#0,#1,#2,#3,#4,#5,#6,#7,#8,#9,#10,#11,#12,#13,#14,#15,#19,#17,#16] :
        Fin 19 → Semiterm ℒₛₑₜ Empty 24) i).valm V e Empty.elim) =
        ![e 0,e 1,e 2,e 3,e 4,e 5,e 6,e 7,e 8,e 9,e 10,e 11,e 12,e 13,
          e 14,e 15,e 19,e 17,e 16] := by
    funext i
    fin_cases i <;> rfl
  have hOld : V ⊧/e (godelOrderingStepMatrix.subst
      ![#0,#1,#2,#3,#4,#5,#6,#7,#8,#9,#10,#11,#12,#13,#14,#15,#19,#17,#16]) ↔
      V ⊧/![e 0,e 1,e 2,e 3,e 4,e 5,e 6,e 7,e 8,e 9,e 10,e 11,
        e 12,e 13,e 14,e 15,e 19,e 17,e 16] godelOrderingStepMatrix := by
    rw [Semiformula.eval_substs,hValues]
  simp only [godelOrderingFiniteStepMatrix,LogicalConnective.HomClass.map_and,
    eval_boundedPi1Graph_iff,eval_boundedPi2Graph_iff,
    eval_boundedGodelClosureStepGraph,eval_boundedKPairGraph_iff,
    hOld,Semiterm.val_bvar,LogicalConnective.Prop.and_eq]

theorem boundedGodelOrderingFiniteStep_sound (e : Fin 4 → V)
    (h : V ⊧/e boundedGodelOrderingFiniteStep) :
    e 0 = godelOrderingStateStep (e 2) := by
  obtain ⟨w,_hw,hMatrix⟩ := (eval_boundedWitnessBlock (n := 4) (m := 20) #3
    godelOrderingFiniteStepMatrix e Empty.elim).mp h
  obtain ⟨hS,hR,hT,hStep,hPair⟩ := (eval_godelOrderingFiniteStepMatrix _).mp hMatrix
  have hOrder := godelOrderingStepMatrix_sound _ Empty.elim hStep
  change w 19 = godelOrderingStep (w 17) (w 16) at hOrder
  change w 16 = kpair.π₁ (e 2) at hS
  change w 17 = kpair.π₂ (e 2) at hR
  change w 18 = godelClosureStep (w 16) at hT
  change e 0 = ⟨w 18,w 19⟩ₖ at hPair
  simpa only [godelOrderingStateStep,hT,hOrder,hS,hR] using hPair

noncomputable def godelOrderingFiniteStepWitnesses (p : V) : Fin 20 → V :=
  Matrix.appendr (godelOrderingStepWitnesses (kpair.π₂ p) (kpair.π₁ p))
    ![kpair.π₁ p,kpair.π₂ p,godelClosureStep (kpair.π₁ p),
      godelOrderingStep (kpair.π₂ p) (kpair.π₁ p)]

/-- Every raw state has a concrete certificate in the ambient model.
Its finite entries, rather than an opaque global step graph, are displayed. -/
theorem godelOrderingFiniteStepWitnesses_accept (p Y : V) :
    V ⊧/![godelOrderingStateStep p,Y,p,
      finiteVectorSet (godelOrderingFiniteStepWitnesses p)] boundedGodelOrderingFiniteStep := by
  apply (eval_boundedWitnessBlock (n := 4) (m := 20) #3
    godelOrderingFiniteStepMatrix _ Empty.elim).mpr
  refine ⟨godelOrderingFiniteStepWitnesses p,
    self_mem_finiteVectorSet (godelOrderingFiniteStepWitnesses p),?_⟩
  let e : Fin 24 → V := Matrix.appendr (godelOrderingFiniteStepWitnesses p)
    ![godelOrderingStateStep p,Y,p,finiteVectorSet (godelOrderingFiniteStepWitnesses p)]
  change V ⊧/e godelOrderingFiniteStepMatrix
  have hOldEnv : ![e 0,e 1,e 2,e 3,e 4,e 5,e 6,e 7,e 8,e 9,e 10,e 11,
      e 12,e 13,e 14,e 15,e 19,e 17,e 16] =
      Matrix.appendr (godelOrderingStepWitnesses (kpair.π₂ p) (kpair.π₁ p))
        ![godelOrderingStep (kpair.π₂ p) (kpair.π₁ p),kpair.π₂ p,kpair.π₁ p] := by
    funext i
    fin_cases i <;> rfl
  apply (eval_godelOrderingFiniteStepMatrix e).mpr
  refine ⟨rfl,rfl,rfl,?_,rfl⟩
  exact Eq.mpr (congrArg (fun a : Fin 19 → V ↦ V ⊧/a godelOrderingStepMatrix) hOldEnv)
    (godelOrderingStepWitnesses_matrix
      ![godelOrderingStep (kpair.π₂ p) (kpair.π₁ p),kpair.π₂ p,kpair.π₁ p] Empty.elim rfl)

private theorem finiteOrdering_appendr_mem {W : Type*} {P : W → Prop} {n m : ℕ}
    (w : Fin m → W) (e : Fin n → W) (hw : ∀ i, P (w i)) (he : ∀ i, P (e i)) :
    ∀ i, P (Matrix.appendr w e i) := by
  induction m with
  | zero => simpa only [Matrix.empty_eq,Matrix.appendr_nil] using he
  | succ m ih =>
    have hSplit : (w 0 :> (fun i : Fin m ↦ w i.succ)) = w := by
      funext i
      exact Fin.cases rfl (fun _ ↦ rfl) i
    rw [← hSplit,Matrix.appendr_cons]
    exact Fin.cases (hw 0) (ih _ (fun i ↦ hw i.succ))

theorem IsClosedUnderGodelOperations.localOrderingFiniteStepWitnesses {M p : V}
    (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (hp : p ∈ M)
    (hNext : godelClosureStep (kpair.π₁ p) ∈ M) :
    ∀ i, godelOrderingFiniteStepWitnesses p i ∈ M := by
  have hS := hM.localPi1 hp
  have hR := hM.localPi2 hp
  exact finiteOrdering_appendr_mem _ _
    (hM.localOrderingStepWitnesses hEmpty hR hS hNext)
    (Fin.cases hS (Fin.cases hR (Fin.cases hNext
      (Fin.cases (hM.localOrderingStep hEmpty hR hS hNext) (fun i ↦ Fin.elim0 i)))))

/-- The actual bounded local certificate belongs to the carrier under
the setwise closure premise. No transitivity is needed for this existence. -/
theorem exists_localOrderingFiniteStepCertificate {M p : V}
    (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (hp : p ∈ M)
    (hNext : godelClosureStep (kpair.π₁ p) ∈ M) (Y : V) :
    ∃ c ∈ M, V ⊧/![godelOrderingStateStep p,Y,p,c] boundedGodelOrderingFiniteStep :=
  ⟨finiteVectorSet (godelOrderingFiniteStepWitnesses p),
    hM.finiteVectorSet_mem hEmpty _ (hM.localOrderingFiniteStepWitnesses hEmpty hp hNext),
    godelOrderingFiniteStepWitnesses_accept p Y⟩

/-- Individual ordered rounds are present at every native finite index;
the set of all such rounds is not asserted to be in the carrier. -/
theorem godelOrderingState_mem_of_stepClosed {M R S : V}
    (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (hR : R ∈ M) (hS : S ∈ M)
    (hNext : ∀ X ∈ M, godelClosureStep X ∈ M) :
    ∀ n ∈ (ω : V), godelOrderingState R S n ∈ M := by
  apply finiteIteration_values_mem_of_stepClosed
    (godelOrderingState R S) (by definability) godelOrderingStateStep
    (godelOrderingState_zero R S) (fun i hi ↦ godelOrderingState_succ R S hi)
    (hM.kpair hS hR)
  intro p hp
  exact hM.localOrderingStateStep hEmpty hNext hp

/-- A fixed literal finite-iteration formula computes the original
native ordered state locally. It requires neither omega as a member,
nor local ZF, nor the whole ordered hull/history as a member. -/
theorem evalInSet_godelOrderingFiniteStateFormula {M R S y n : V}
    (hTrans : IsTransitive M)
    (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (hR : R ∈ M) (hS : S ∈ M)
    (hy : y ∈ M) (hn : n ∈ M)
    (hNext : ∀ X ∈ M, godelClosureStep X ∈ M) :
    evalInSet M ![y,0,⟨S,R⟩ₖ,n] Empty.elim godelOrderingFiniteStateFormula ↔
      n ∈ (ω : V) ∧ y = godelOrderingState R S n := by
  apply evalInSet_finiteIterationCertificateGraph_of_stepClosed hTrans hM hEmpty
    boundedGodelOrderingFiniteStep_membershipBounded
    (fun _ p ↦ godelOrderingStateStep p) (0 : V)
    (fun _ _ _ _ h ↦ boundedGodelOrderingFiniteStep_sound _ h)
    (godelOrderingState R S) (by definability)
    (godelOrderingState_zero R S) (fun i hi ↦ godelOrderingState_succ R S hi)
    (Fin.cases hy (Fin.cases (by simpa only [zero_def] using hEmpty)
      (Fin.cases (hM.kpair hS hR) (Fin.cases hn (fun i ↦ Fin.elim0 i)))))
    (fun p hp ↦ hM.localOrderingStateStep hEmpty hNext hp)
  intro p hp
  exact exists_localOrderingFiniteStepCertificate hM hEmpty hp
    (hNext _ (hM.localPi1 hp)) 0

end LO.FirstOrder.SetTheory
