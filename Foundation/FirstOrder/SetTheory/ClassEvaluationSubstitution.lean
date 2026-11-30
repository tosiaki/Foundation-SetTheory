module

public import Foundation.FirstOrder.SetTheory.ConstructibleClass

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V]

private theorem classSubstitution_term_value (U : Set V) {m : ℕ}
    (t : Semiterm ℒₛₑₜ Empty m) (e : Fin m → U) :
    (Semiterm.valm U e Empty.elim t).val =
      Semiterm.valm V (Subtype.val ∘ e) Empty.elim t := by
  cases t with
  | bvar i => rfl
  | fvar i => exact Empty.elim i
  | func f _ => exact Empty.elim f

/-- Fixed-formula bound substitution commutes with class evaluation.
Only a finite actual tuple is involved. The pure membership language
has no function symbols or closed-formula free terms, so substituted
term values remain in the induced carrier without a closure assumption. -/
theorem evalInClass_subst (U : Set V) {n m : ℕ}
    (φ : Semisentence ℒₛₑₜ n) (σ : Fin n → Semiterm ℒₛₑₜ Empty m)
    (e : Fin m → V) (he : ∀ i, U (e i)) :
    evalInClass U e (φ.subst σ) ↔
      evalInClass U (fun i ↦ (σ i).valm V e Empty.elim) φ := by
  let eU : Fin m → U := fun i ↦ ⟨e i,he i⟩
  let q : Fin n → U := fun i ↦ (σ i).valm U eU Empty.elim
  have hValues : Subtype.val ∘ q = (fun i ↦ (σ i).valm V e Empty.elim) := by
    funext i
    exact classSubstitution_term_value U (σ i) eU
  have hLeft : (U ⊧/eU (φ.subst σ)) ↔ evalInClass U e (φ.subst σ) := by
    simpa only [Function.comp_def] using evalInClass_iff_submodel U (φ.subst σ) eU
  have hRight : (U ⊧/q φ) ↔ evalInClass U (fun i ↦ (σ i).valm V e Empty.elim) φ := by
    have h := evalInClass_iff_submodel U φ q
    rw [hValues] at h
    exact h
  have hSubst : (U ⊧/eU (φ.subst σ)) ↔ (U ⊧/q φ) := by
    simpa only [] using Semiformula.eval_substs (s := standardStructure U)
      (e := eU) (ε := Empty.elim) σ φ
  exact hLeft.symm.trans (hSubst.trans hRight)

/-- The image predicate for a relation φ(x,y,parameters). Its free
bound tuple is (y,X,parameters), and its existential variable ranges
over members x of the additional parameter X. -/
def relationalImageFormula {n : ℕ} (φ : Semisentence ℒₛₑₜ (n + 2)) :
    Semisentence ℒₛₑₜ (n + 2) :=
  ∃⁰ ((.rel Language.Set.Rel.mem ![#0,#2]) ⋏
    φ.subst (Fin.cases #0 (Fin.cases #1 (fun i ↦ #(i.succ.succ.succ)))))

/-- Exact finite-parameter interpretation of the relational image
formula in an induced class. The original relation remains opaque. -/
theorem evalInClass_relationalImageFormula (U : Set V) {n : ℕ}
    (φ : Semisentence ℒₛₑₜ (n + 2)) (X : V) (e : Fin n → V)
    (hX : U X) (he : ∀ i, U (e i)) (y : V) (hy : U y) :
    evalInClass U (y :> X :> e) (relationalImageFormula φ) ↔
      ∃ x, U x ∧ x ∈ X ∧ evalInClass U (x :> y :> e) φ := by
  let σ : Fin (n + 2) → Semiterm ℒₛₑₜ Empty (n + 3) :=
    Fin.cases #0 (Fin.cases #1 (fun i ↦ #(i.succ.succ.succ)))
  change (∃ x, U x ∧ x ∈ X ∧ evalInClass U (x :> y :> X :> e) (φ.subst σ)) ↔ _
  apply exists_congr
  intro x
  apply and_congr_right
  intro hx
  apply and_congr_right
  intro _hxX
  have hValues : (fun i ↦ (σ i).valm V (x :> y :> X :> e) Empty.elim) = (x :> y :> e) := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i
  rw [evalInClass_subst U φ σ (x :> y :> X :> e) (Fin.cases hx (Fin.cases hy (Fin.cases hX he))),
    hValues]

end LO.FirstOrder.SetTheory
