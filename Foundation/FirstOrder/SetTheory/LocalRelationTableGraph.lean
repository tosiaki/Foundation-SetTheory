module

public import Foundation.FirstOrder.SetTheory.LocalRelationAdmission

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Name the table defined by a binary local formula. The new first
parameter is the candidate table; it is not visible to the binary test. -/
def localRelationTableGraph {n : ℕ} (B : Semiterm ℒₛₑₜ Empty n)
    (φ : Semisentence ℒₛₑₜ (n+2)) : Semisentence ℒₛₑₜ (n+1) :=
  boundedBinaryRelationGraph #0 (Rew.bShift B)
    (φ.subst (Fin.cases #0 (Fin.cases #1 (fun i ↦ #(i.succ.succ.succ)))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

theorem evalInSet_localRelationTableGraph_eq {n : ℕ} {M D Q : V}
    (hM : IsTransitive M) (B : Semiterm ℒₛₑₜ Empty n)
    (φ : Semisentence ℒₛₑₜ (n+2)) (e : Fin n → V) (he : ∀ i, e i ∈ M) (hD : D ∈ M)
    (hSub : Q ⊆ B.valm V e Empty.elim ×ˢ B.valm V e Empty.elim)
    (hPair : ∀ x ∈ B.valm V e Empty.elim, ∀ y ∈ B.valm V e Empty.elim,
      evalInSet M (x :> y :> e) Empty.elim φ ↔ ⟨x,y⟩ₖ ∈ Q) :
    evalInSet M (D :> e) Empty.elim (localRelationTableGraph B φ) ↔ D = Q := by
  let σ : Fin (n+2) → Semiterm ℒₛₑₜ Empty (n+3) :=
    Fin.cases #0 (Fin.cases #1 (fun i ↦ #(i.succ.succ.succ)))
  apply evalInSet_boundedBinaryRelationGraph_eq hM #0 (Rew.bShift B) (φ.subst σ) (D :> e)
    (Fin.cases hD he) Q (by simpa only [Semiterm.val_bShift] using hSub)
  simp only [Semiterm.val_bShift]
  intro x hx y hy
  have hB := closedSetTerm_mem_of_assignment e he B
  let w := x :> y :> D :> e
  have hw : ∀ i, w i ∈ M := Fin.cases (hM.transitive _ hB _ hx)
    (Fin.cases (hM.transitive _ hB _ hy) (Fin.cases hD he))
  have hEnv : (fun i ↦ (σ i).valm V w Empty.elim) = x :> y :> e := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i
  exact (evalInSet_closed_subst M φ σ w hw).trans (hEnv ▸ hPair x hx y hy)

end LO.FirstOrder.SetTheory
