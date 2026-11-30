module

public import Foundation.FirstOrder.SetTheory.ConstructibleWellOrderConsistency
public import Foundation.FirstOrder.SetTheory.InternalSetZFProofQuotation

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Restrict quantifiers to a unary formula. The new bound variable goes
in the guard's only slot; outer parameters stay in the translated body. -/
def relativizeToPredicate (g : Semisentence ℒₛₑₜ 1) :
    {n : ℕ} → Semisentence ℒₛₑₜ n → Semisentence ℒₛₑₜ n
  | _, ⊤ => ⊤
  | _, ⊥ => ⊥
  | _, .rel r v => .rel r v
  | _, .nrel r v => .nrel r v
  | _, φ ⋏ ψ => relativizeToPredicate g φ ⋏ relativizeToPredicate g ψ
  | _, φ ⋎ ψ => relativizeToPredicate g φ ⋎ relativizeToPredicate g ψ
  | _, ∀⁰ φ => ∀⁰[g.subst ![#0]] (relativizeToPredicate g φ)
  | _, ∃⁰ φ => ∃⁰[g.subst ![#0]] (relativizeToPredicate g φ)

variable {V : Type*} [SetStructure V]

private theorem eval_predicate_guard (g : Semisentence ℒₛₑₜ 1) {n : ℕ}
    (e : Fin n → V) (x : V) :
    V ⊧/(x :> e) (g.subst ![#0]) ↔ V ⊧/![x] g := by
  rw [Semiformula.eval_substs]
  have he : (fun i : Fin 1 ↦ Semiterm.valm V (x :> e) Empty.elim
      ((![(#0 : Semiterm ℒₛₑₜ Empty (n+1))]) i)) = ![x] := by
    funext i
    exact Fin.cases rfl (fun j ↦ j.elim0) i
  change (V ⊧/(fun i ↦ Semiterm.valm V (x :> e) Empty.elim
    ((![(#0 : Semiterm ℒₛₑₜ Empty (n+1))]) i)) g) ↔ _
  rw [he]

theorem eval_relativizeToPredicate (g : Semisentence ℒₛₑₜ 1) {n : ℕ}
    (φ : Semisentence ℒₛₑₜ n) (e : Fin n → V) :
    V ⊧/e (relativizeToPredicate g φ) ↔ evalInClass (fun x : V ↦ V ⊧/![x] g) e φ := by
  induction φ with
  | verum | falsum | rel | nrel => rfl
  | and φ ψ hφ hψ => exact and_congr (hφ e) (hψ e)
  | or φ ψ hφ hψ => exact or_congr (hφ e) (hψ e)
  | all φ ih =>
    simp only [relativizeToPredicate,Semiformula.eval_ball,evalInClass,eval_predicate_guard,ih]
  | exs φ ih =>
    simp only [relativizeToPredicate,Semiformula.eval_bexs,evalInClass,eval_predicate_guard,ih,
      LogicalConnective.Prop.and_eq]

variable [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem models_constructibleRelativization_iff (σ : Sentence ℒₛₑₜ) :
    V ⊧ₘ relativizeToPredicate isConstructibleFormula σ ↔ (Constructible V) ⊧ₘ σ := by
  rw [constructible_modelsSentence_iff]
  have hg : (fun x : V ↦ V ⊧/![x] isConstructibleFormula) = IsConstructible := by
    funext x
    exact propext (eval_isConstructibleFormula ![x] Empty.elim)
  simpa only [models_iff,Matrix.empty_eq,Empty.eq_elim,hg] using
    eval_relativizeToPredicate (V := V) isConstructibleFormula σ ![]

/-- Every external ZFC proof has an actual ZF proof of its translation
to L, including the choice axiom. This statement ranges over Lean syntax. -/
theorem zf_proves_constructibleRelativization {σ : Sentence ℒₛₑₜ} (h : 𝗭𝗙𝗖 ⊢ σ) :
    𝗭𝗙 ⊢ relativizeToPredicate isConstructibleFormula σ := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  exact (models_constructibleRelativization_iff σ).mpr (models_of_provable constructible_modelsZFC h)

theorem nativeZFProvable_constructibleRelativization {σ : Sentence ℒₛₑₜ} (h : 𝗭𝗙𝗖 ⊢ σ) :
    InternalSetZFProvable (SetSyntaxQuotation.quoteSetSentence (V := V)
      (relativizeToPredicate isConstructibleFormula σ)) :=
  internalSetZFProvable_of_provable (zf_proves_constructibleRelativization h)

end LO.FirstOrder.SetTheory
