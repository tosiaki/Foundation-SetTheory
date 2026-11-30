module

public import Foundation.FirstOrder.SetTheory.LocalSetFormulaEvaluation

@[expose] public section
namespace LO.FirstOrder.SetTheory

def finiteHistoryInitSub {n : ℕ} : Fin (n+1) → Semiterm ℒₛₑₜ Empty (n+6) :=
  Fin.cases #0 (fun i ↦ #(i.succ.succ.succ.succ.succ.succ))

def finiteHistoryStepSub {n : ℕ} : Fin (n+4) → Semiterm ℒₛₑₜ Empty (n+9) :=
  Fin.cases #0 (Fin.cases #3 (Fin.cases #2 (Fin.cases #1
    (fun i ↦ #(i.succ.succ.succ.succ.succ.succ.succ.succ.succ)))))

/-- A finite computation checked entirely in the given structure.
Header: candidate graph F, endpoint k, domain succ k, value bound U, zero.
The initial test sees (value,params), the transition sees (next,i,succ i,old,params). -/
def localFiniteHistoryCheck {n : ℕ}
    (init : Semisentence ℒₛₑₜ (n+1)) (step : Semisentence ℒₛₑₜ (n+4)) :
    Semisentence ℒₛₑₜ (n+5) :=
  boundedFunctionGraph #0 #2 #3 ⋏
    ((∃⁰ (boundedPairMemGraph #1 #5 #0 ⋏ init.subst finiteHistoryInitSub)) ⋏
      membershipBall #1 (∃⁰ ∃⁰ ∃⁰ (boundedInsertGraph #2 #3 #3 ⋏
        (boundedPairMemGraph #4 #3 #1 ⋏ (boundedPairMemGraph #4 #2 #0 ⋏ step.subst finiteHistoryStepSub)))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

private theorem finiteHistoryPair_local {m : ℕ} {M : V} (hM : IsTransitive M)
    (v : Fin m → V) (hv : ∀ i, v i ∈ M) (r a b : Fin m) :
    evalInSet M v Empty.elim (boundedPairMemGraph (.bvar r) (.bvar a) (.bvar b)) ↔
      (⟨v a,v b⟩ₖ : V) ∈ v r :=
  ((boundedPairMemGraph_membershipBounded (.bvar r : Semiterm ℒₛₑₜ Empty m) (.bvar a) (.bvar b)).evalInSet_iff
    (fun c hc d hd ↦ hM.transitive c hc d hd) v Empty.elim hv (fun i ↦ nomatch i)).trans
    (eval_boundedPairMemGraph_iff v Empty.elim _ _ _)

/-- Structural local semantics, with no closure or theory required of M.
A successor witness is the actual successor of its index, not just a later row. -/
theorem evalInSet_localFiniteHistoryCheck_rows {n : ℕ} {M F k K U z : V}
    (hM : IsTransitive M) (init : Semisentence ℒₛₑₜ (n+1)) (step : Semisentence ℒₛₑₜ (n+4))
    (e : Fin n → V) (he : ∀ i, e i ∈ M)
    (hF : F ∈ M) (hk : k ∈ M) (hK : K ∈ M) (hU : U ∈ M) (hz : z ∈ M) :
    evalInSet M (F :> k :> K :> U :> z :> e) Empty.elim (localFiniteHistoryCheck init step) ↔
      F ∈ U ^ K ∧
      (∃ t ∈ M, (⟨z,t⟩ₖ : V) ∈ F ∧ evalInSet M (t :> e) Empty.elim init) ∧
      ∀ i ∈ k, ∃ j ∈ M, ∃ x ∈ M, ∃ y ∈ M, j = succ i ∧ (⟨i,x⟩ₖ : V) ∈ F ∧
        (⟨j,y⟩ₖ : V) ∈ F ∧ evalInSet M (y :> i :> j :> x :> e) Empty.elim step := by
  let v := F :> k :> K :> U :> z :> e
  have hv : ∀ a, v a ∈ M := Fin.cases hF (Fin.cases hk (Fin.cases hK (Fin.cases hU (Fin.cases hz he))))
  have hfCheck : evalInSet M v Empty.elim (boundedFunctionGraph #0 #2 #3) ↔ F ∈ U ^ K :=
    ((boundedFunctionGraph_membershipBounded (#0 : Semiterm ℒₛₑₜ Empty (n+5)) #2 #3).evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) v Empty.elim hv (fun i ↦ nomatch i)).trans
      (eval_boundedFunctionGraph_iff v Empty.elim _ _ _)
  change evalInSet M v Empty.elim (localFiniteHistoryCheck init step) ↔ _
  simp only [localFiniteHistoryCheck,evalInSet_and_iff,hfCheck,evalInSet_exs_iff,
    evalInSet_membershipBall hM v hv]
  apply and_congr_right
  intro _
  apply and_congr
  · apply exists_congr (fun t ↦ and_congr_right (fun ht ↦ ?_))
    have hv' : ∀ a, (t :> v) a ∈ M := Fin.cases ht hv
    have hρ : (fun i ↦ (finiteHistoryInitSub (n := n) i).valm V (t :> v) Empty.elim) = t :> e := by
      funext i; exact Fin.cases rfl (fun _ ↦ rfl) i
    rw [finiteHistoryPair_local hM _ hv' 1 5 0,evalInSet_closed_subst M _ _ _ hv',hρ]
    rfl
  · apply forall_congr' (fun i ↦ imp_congr_right (fun hi ↦ ?_))
    apply exists_congr (fun j ↦ and_congr_right (fun hj ↦ ?_))
    apply exists_congr (fun x ↦ and_congr_right (fun hx ↦ ?_))
    apply exists_congr (fun y ↦ and_congr_right (fun hy ↦ ?_))
    let w := y :> x :> j :> i :> v
    have hw : ∀ a, w a ∈ M :=
      Fin.cases hy (Fin.cases hx (Fin.cases hj (Fin.cases (hM.transitive _ hk _ hi) hv)))
    have hρ : (fun a ↦ (finiteHistoryStepSub (n := n) a).valm V w Empty.elim) = y :> i :> j :> x :> e := by
      funext a; exact Fin.cases rfl (fun b ↦ Fin.cases rfl (fun c ↦ Fin.cases rfl
        (fun d ↦ Fin.cases rfl (fun _ ↦ rfl) d) c) b) a
    have hs : evalInSet M w Empty.elim (boundedInsertGraph #2 #3 #3) ↔ j = succ i :=
      ((boundedInsertGraph_membershipBounded (#2 : Semiterm ℒₛₑₜ Empty (n+9)) #3 #3).evalInSet_iff
        (fun a ha b hb ↦ hM.transitive a ha b hb) w Empty.elim hw (fun a ↦ nomatch a)).trans
        (eval_boundedInsertGraph_iff _ _ _ w Empty.elim)
    change (evalInSet M w Empty.elim _ ∧ evalInSet M w Empty.elim _ ∧ evalInSet M w Empty.elim _ ∧
      evalInSet M w Empty.elim (step.subst finiteHistoryStepSub)) ↔ _
    rw [hs,finiteHistoryPair_local hM w hw 4 3 1,finiteHistoryPair_local hM w hw 4 2 0,
      evalInSet_closed_subst M _ _ _ hw,hρ]
    rfl

end LO.FirstOrder.SetTheory
