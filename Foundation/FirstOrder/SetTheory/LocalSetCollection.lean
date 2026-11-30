module

public import Foundation.FirstOrder.SetTheory.LocalSetFormulaEvaluation
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Turn a local membership test on [x,A] into a graph on [D,A].
The universal quantifier checks every member of the ambient carrier;
correctness additionally requires that the intended set lie inside it. -/
def localSetCollectionFormula (φ : Semisentence ℒₛₑₜ 2) : Semisentence ℒₛₑₜ 2 :=
  ∀⁰ (.rel Language.Set.Rel.mem ![#0,#1] ⭤ φ.subst ![#0,#2])

variable {V : Type*} [SetStructure V]

theorem evalInSet_localSetCollectionFormula_iff {M D A : V}
    (φ : Semisentence ℒₛₑₜ 2) (hD : D ∈ M) (hA : A ∈ M) :
    evalInSet M ![D,A] Empty.elim (localSetCollectionFormula φ) ↔
      ∀ x ∈ M, x ∈ D ↔ evalInSet M ![x,A] Empty.elim φ := by
  rw [localSetCollectionFormula,evalInSet_all_iff]
  refine forall_congr' (fun x ↦ imp_congr_right (fun hx ↦ ?_))
  have hEnv : ∀ i, (x :> ![D,A]) i ∈ M :=
    Fin.cases hx (Fin.cases hD (Fin.cases hA (fun i ↦ Fin.elim0 i)))
  let σ : Fin 2 → Semiterm ℒₛₑₜ Empty 3 := ![#0,#2]
  have hEq : (fun i ↦ (σ i).valm V (x :> ![D,A]) Empty.elim) = ![x,A] := by
    funext i
    fin_cases i <;> rfl
  rw [evalInSet_iff_iff _ hEnv,evalInSet_rel_iff]
  change (x ∈ D ↔ evalInSet M (x :> ![D,A]) Empty.elim (φ.subst σ)) ↔ _
  rw [evalInSet_closed_subst M φ σ _ hEnv,hEq]

variable [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Exact set equality, not just agreement on sampled candidates. The
transitivity assumption places all members of the proposed output in
the carrier, and the explicit support bound does so for the true output. -/
theorem evalInSet_localSetCollectionFormula_eq {M D A E : V}
    (φ : Semisentence ℒₛₑₜ 2) (hM : IsTransitive M)
    (hD : D ∈ M) (hA : A ∈ M) (hE : E ⊆ M)
    (hφ : ∀ x ∈ M, evalInSet M ![x,A] Empty.elim φ ↔ x ∈ E) :
    evalInSet M ![D,A] Empty.elim (localSetCollectionFormula φ) ↔ D = E := by
  rw [evalInSet_localSetCollectionFormula_iff φ hD hA]
  constructor
  · intro h
    apply mem_ext
    intro x
    exact ⟨fun hx ↦ (hφ x (hM.transitive D hD x hx)).mp
      ((h x (hM.transitive D hD x hx)).mp hx),
      fun hx ↦ (h x (hE x hx)).mpr ((hφ x (hE x hx)).mpr hx)⟩
  · rintro rfl x hx
    exact (hφ x hx).symm

/-- Once the intended set is a member of the carrier, exact local
recognition gives a unique output without any axioms on the carrier. -/
theorem existsUnique_evalInSet_localSetCollectionFormula {M A E : V}
    (φ : Semisentence ℒₛₑₜ 2) (hM : IsTransitive M)
    (hA : A ∈ M) (hE : E ∈ M)
    (hφ : ∀ x ∈ M, evalInSet M ![x,A] Empty.elim φ ↔ x ∈ E) :
    ∃! D : V, D ∈ M ∧ evalInSet M ![D,A] Empty.elim (localSetCollectionFormula φ) := by
  have hSub := hM.transitive E hE
  refine ⟨E,⟨hE,(evalInSet_localSetCollectionFormula_eq φ hM hE hA hSub hφ).mpr rfl⟩,?_⟩
  rintro D ⟨hD,hCheck⟩
  exact (evalInSet_localSetCollectionFormula_eq φ hM hD hA hSub hφ).mp hCheck

end LO.FirstOrder.SetTheory
