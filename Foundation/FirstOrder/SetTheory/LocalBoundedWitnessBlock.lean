module

public import Foundation.FirstOrder.SetTheory.BoundedWitnessContainers
public import Foundation.FirstOrder.SetTheory.LocalSetFormulaEvaluation

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Membership of a displayed prefix and the remaining assignment
implies membership of the whole concatenated assignment. -/
theorem appendr_preserves_predicate {W : Type*} {P : W → Prop} {n m : ℕ}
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

variable {V : Type*} [SetStructure V]

/-- A finite block of bounded witnesses has its literal semantics in a
transitive carrier for an arbitrary body, not only a bounded one. -/
theorem evalInSet_boundedWitnessBlock {M : V} {n m : ℕ}
    (hM : IsTransitive M) (B : Semiterm ℒₛₑₜ Empty n) (φ : Semisentence ℒₛₑₜ (n+m))
    (e : Fin n → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim (boundedWitnessBlock m B φ) ↔
      ∃ w : Fin m → V, (∀ i, w i ∈ B.valm V e Empty.elim) ∧
        evalInSet M (Matrix.appendr w e) Empty.elim φ := by
  have hB := closedSetTerm_mem_of_assignment e he B
  induction m with
  | zero =>
    constructor
    · intro h
      exact ⟨![],fun i ↦ Fin.elim0 i,by simpa only [Matrix.appendr_nil] using h⟩
    · rintro ⟨w,_hw,h⟩
      simpa only [Matrix.empty_eq,Matrix.appendr_nil] using h
  | succ m ih =>
    rw [boundedWitnessBlock]
    refine (ih (membershipBex (boundedLiftTerm m B) φ)).trans ?_
    have hLift (w : Fin m → V) :
        (boundedLiftTerm m B).valm V (Matrix.appendr w e) Empty.elim = B.valm V e Empty.elim := by
      simpa only [boundedPrefixEnvironment_eq_appendr] using eval_boundedLiftTerm m w e Empty.elim B
    have hAt (w : Fin m → V) :
        evalInSet M (Matrix.appendr w e) Empty.elim (membershipBex (boundedLiftTerm m B) φ) ↔
          ∃ x ∈ B.valm V e Empty.elim, evalInSet M (x :> Matrix.appendr w e) Empty.elim φ := by
      have hBound : (boundedLiftTerm m B).valm V (Matrix.appendr w e) Empty.elim ∈ M := by
        rw [hLift]
        exact hB
      rw [evalInSet_membershipBex_of_bound_mem hM _ _ _ hBound,hLift]
    constructor
    · rintro ⟨w,hw,h⟩
      obtain ⟨x,hx,hφ⟩ := (hAt w).mp h
      exact ⟨x :> w,Fin.cases hx hw,by simpa only [Matrix.appendr_cons] using hφ⟩
    · rintro ⟨w,hw,hφ⟩
      refine ⟨(fun i ↦ w i.succ),(fun i ↦ hw i.succ),(hAt _).mpr ⟨w 0,hw 0,?_⟩⟩
      have hSplit : (w 0 :> (fun i : Fin m ↦ w i.succ)) = w := by
        funext i
        exact Fin.cases rfl (fun _ ↦ rfl) i
      rw [← Matrix.appendr_cons,hSplit]
      exact hφ

end LO.FirstOrder.SetTheory
