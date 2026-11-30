module

public import Foundation.FirstOrder.SetTheory.SetSyntaxQuotation

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

namespace SetSyntaxQuotation
variable {L : Language} {ξ : Type*}

/-- Quotation records the variable index, not the size of its ambient context. -/
theorem quoteTerm_castLE (F : ∀ k, L.Func k → V) (C : ξ → V) {n m : ℕ}
    (t : Semiterm L ξ n) (h : n ≤ m) :
    quoteTerm F C (Rew.castLE h t) = quoteTerm F C t := by
  induction t with
  | bvar i => rfl
  | fvar x => rfl
  | func f v ih => simp only [Rew.func, quoteTerm_func, ih]

/-- Context widening is also invisible in formula codes, including below binders. -/
theorem quoteFormula_castLE (F : ∀ k, L.Func k → V) (R : ∀ k, L.Rel k → V)
    (C : ξ → V) {n m : ℕ} (p : Semiformula L ξ n) (h : n ≤ m) :
    quoteFormula F R C (Rew.castLE h ▹ p) = quoteFormula F R C p := by
  induction p generalizing m with
  | rel r v => simp only [Semiformula.rew_rel, quoteFormula_rel, quoteTerm_castLE]
  | nrel r v => simp only [Semiformula.rew_nrel, quoteFormula_nrel, quoteTerm_castLE]
  | verum => rfl
  | falsum => rfl
  | and p q ih jh =>
    change ⟨_, ⟨quoteFormula F R C (Rew.castLE h ▹ p), quoteFormula F R C (Rew.castLE h ▹ q)⟩ₖ⟩ₖ = _
    rw [ih, jh]; rfl
  | or p q ih jh =>
    change ⟨_, ⟨quoteFormula F R C (Rew.castLE h ▹ p), quoteFormula F R C (Rew.castLE h ▹ q)⟩ₖ⟩ₖ = _
    rw [ih, jh]; rfl
  | all p ih =>
    change ⟨_, quoteFormula F R C ((Rew.castLE h).q ▹ p)⟩ₖ = _
    rw [Rew.q_castLE, ih]; rfl
  | exs p ih =>
    change ⟨_, quoteFormula F R C ((Rew.castLE h).q ▹ p)⟩ₖ = _
    rw [Rew.q_castLE, ih]; rfl

end SetSyntaxQuotation

/-- Inserting a unary guard at any fresh quantifier preserves its raw code:
the sole external argument remains the newest bound variable (index zero). -/
theorem quoteSetSemisentence_unaryGuard (g : Semisentence ℒₛₑₜ 1) (n : ℕ) :
    SetSyntaxQuotation.quoteSetSemisentence (V := V)
      (g.subst ![(#0 : ClosedSemiterm ℒₛₑₜ (n + 1))]) =
      SetSyntaxQuotation.quoteSetSemisentence g := by
  have h : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
  have e : Rew.subst ![(#0 : ClosedSemiterm ℒₛₑₜ (n + 1))] = Rew.castLE h := by
    ext i
    · exact Fin.cases rfl (fun j ↦ Fin.elim0 j) i
    · cases i
  change SetSyntaxQuotation.quoteSetSemisentence (Rew.subst _ ▹ g) = _
  rw [e]
  exact SetSyntaxQuotation.quoteFormula_castLE _ _ _ g h

end LO.FirstOrder.SetTheory
