module

public import Foundation.FirstOrder.SetTheory.LocalRelationAdmission

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Transport a binary test on presentations to the represented values.
A presentation only has to exist; no single-valued inverse, enumeration
or choice of representatives is used. Both subtests share their parameters. -/
def localRepresentedRelation {n : ℕ} (P : Semiterm ℒₛₑₜ Empty n)
    (matchVal compare : Semisentence ℒₛₑₜ (n+2)) : Semisentence ℒₛₑₜ (n+2) :=
  membershipBex (Rew.bShift (Rew.bShift P))
    (membershipBex (Rew.bShift (Rew.bShift (Rew.bShift P)))
      (matchVal.subst (Fin.cases #1 (Fin.cases #2 (fun i ↦ #(i.succ.succ.succ.succ)))) ⋏
        (matchVal.subst (Fin.cases #0 (Fin.cases #3 (fun i ↦ #(i.succ.succ.succ.succ)))) ⋏
          compare.subst (Fin.cases #1 (Fin.cases #0 (fun i ↦ #(i.succ.succ.succ.succ)))))))

variable {V : Type*} [SetStructure V]

theorem evalInSet_localRepresentedRelation_iff {n : ℕ} {M x y : V}
    (hM : IsTransitive M) (P : Semiterm ℒₛₑₜ Empty n)
    (matchVal compare : Semisentence ℒₛₑₜ (n+2)) (e : Fin n → V)
    (he : ∀ i, e i ∈ M) (hx : x ∈ M) (hy : y ∈ M) :
    evalInSet M (x :> y :> e) Empty.elim (localRepresentedRelation P matchVal compare) ↔
      ∃ p ∈ P.valm V e Empty.elim, ∃ q ∈ P.valm V e Empty.elim,
        evalInSet M (p :> x :> e) Empty.elim matchVal ∧
        evalInSet M (q :> y :> e) Empty.elim matchVal ∧
        evalInSet M (p :> q :> e) Empty.elim compare := by
  have hs : ∀ i, (x :> y :> e) i ∈ M := Fin.cases hx (Fin.cases hy he)
  have hP := closedSetTerm_mem_of_assignment e he P
  rw [localRepresentedRelation,evalInSet_membershipBex hM _ hs]
  simp only [Semiterm.val_bShift]
  apply exists_congr (fun p ↦ and_congr_right (fun hp ↦ ?_))
  have hpM := hM.transitive _ hP _ hp
  rw [evalInSet_membershipBex hM _ (Fin.cases hpM hs)]
  simp only [Semiterm.val_bShift]
  apply exists_congr (fun q ↦ and_congr_right (fun hq ↦ ?_))
  let w := q :> p :> x :> y :> e
  have hw : ∀ i, w i ∈ M := Fin.cases (hM.transitive _ hP _ hq) (Fin.cases hpM hs)
  have hSub (f : Semisentence ℒₛₑₜ (n+2)) (a b : Fin (n+4)) :
      evalInSet M w Empty.elim (f.subst (Fin.cases (.bvar a) (Fin.cases (.bvar b)
        (fun i ↦ #(i.succ.succ.succ.succ))))) ↔
      evalInSet M (w a :> w b :> e) Empty.elim f := by
    let σ : Fin (n+2) → Semiterm ℒₛₑₜ Empty (n+4) :=
      Fin.cases (.bvar a) (Fin.cases (.bvar b) (fun i ↦ #(i.succ.succ.succ.succ)))
    have h := evalInSet_closed_subst M f σ w hw
    have hEnv : (fun i ↦ (σ i).valm V w Empty.elim) = w a :> w b :> e := by
      funext i; exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i
    rwa [hEnv] at h
  exact (evalInSet_and_iff _ _ _ _ _).trans (and_congr (hSub matchVal 1 2)
    ((evalInSet_and_iff _ _ _ _ _).trans (and_congr (hSub matchVal 0 3) (hSub compare 1 0))))

end LO.FirstOrder.SetTheory
