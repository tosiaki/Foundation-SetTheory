module

public import Foundation.FirstOrder.SetTheory.LevyFormulaClassification

@[expose] public section
namespace LO.FirstOrder.SetTheory

universe u v

private theorem formula_twoPrefix_definable {V : Type v} [SetStructure V]
    {ξ : Type u} (ψ : Semiformula ℒₛₑₜ ξ (k + 2))
    (e : Fin k → V) (ε : ξ → V) :
    ℒₛₑₜ-relation[V] (fun x y ↦ Semiformula.Evalm V (y :> x :> e) ε ψ) := by
  have hR : Language.Definable ℒₛₑₜ
      (fun w : Fin (k + 2) → V ↦ Semiformula.Evalm V w ε ψ) := by
    refine ⟨Rew.rewriteMap ε ▹ ψ, ?_⟩
    intro w
    simp only [Semiformula.eval_rewriteMap, id_eq]
  let f : Fin (k + 2) → (Fin 2 → V) → V :=
    Fin.cases (fun w ↦ w 1) (Fin.cases (fun w ↦ w 0) (fun i _ ↦ e i))
  have hf : ∀ i, Language.DefinableFunction ℒₛₑₜ (f i) := by
    intro i
    refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun l ↦ ?_) j) i
    · exact Language.DefinableFunction.projection 1
    · exact Language.DefinableFunction.projection 0
    · exact Language.DefinableFunction.const (e l)
  apply (hR.substitution hf).of_iff
  intro w
  apply iff_of_eq
  change Semiformula.Evalm V (w 1 :> w 0 :> e) ε ψ =
    Semiformula.Evalm V (fun j ↦ f j w) ε ψ
  have he : (w 1 :> w 0 :> e) = (fun j ↦ f j w) := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i
  rw [he]

/-- Collection normalizes a bounded universal of a positive Sigma
formula uniformly across all ZF models. The normal form is chosen before
the model and its assignments, and keeps precisely the original names. -/
theorem levyUniformSigmaSuccessor_ball {ξ : Type u} {s : ℕ}
    (hBall : ∀ {ζ : Type u} {l : ℕ} {φ : Semiformula ℒₛₑₜ ζ (l + 1)},
      IsLevyFormula.{u,v} 𝚷 s φ → ∀ t : Semiterm ℒₛₑₜ ζ l,
        IsLevyFormula.{u,v} 𝚷 s (membershipBall t φ))
    (hBex : ∀ {ζ : Type u} {l : ℕ} {φ : Semiformula ℒₛₑₜ ζ (l + 1)},
      IsLevyFormula.{u,v} 𝚷 s φ → ∀ t : Semiterm ℒₛₑₜ ζ l,
        IsLevyFormula.{u,v} 𝚷 s (membershipBex t φ))
    {φ : Semiformula ℒₛₑₜ ξ (k + 1)} (hφ : IsLevyFormula.{u,v} 𝚺 (s + 1) φ)
    (t : Semiterm ℒₛₑₜ ξ k) :
    IsLevyFormula.{u,v} 𝚺 (s + 1) (membershipBall t φ) := by
  obtain ⟨_, hψ, hEq⟩ := hφ
  cases hψ with
  | @sigma s k ψ hψ =>
    let dropB : Fin (k + 2) → Semiterm ℒₛₑₜ ξ (k + 3) :=
      Fin.cases #0 (Fin.cases #1 (fun j ↦ #(j.succ.succ.succ)))
    let χ : Semiformula ℒₛₑₜ ξ (k + 3) := ψ.subst dropB
    have hχ : IsLevyFormula.{u,v} 𝚷 s χ :=
      (IsLevyFormula.of_normal hψ).rew (Rew.subst dropB)
    let matrix : Semiformula ℒₛₑₜ ξ (k + 1) :=
      membershipBall (Rew.bShift t) (membershipBex #1 χ)
    have hMatrix : IsLevyFormula.{u,v} 𝚷 s matrix :=
      hBall (hBex hχ #1) (Rew.bShift t)
    have hOriginal : ZFFormulaEquivalent.{u,v} (membershipBall t φ) (∃⁰ matrix) := by
      intro V _ _ _ _ e ε
      have hBody (x : V) : Semiformula.Evalm V (x :> e) ε φ ↔
          ∃ y : V, Semiformula.Evalm V (y :> x :> e) ε ψ := by
        simpa only [Semiformula.eval_ex] using hEq V (x :> e) ε
      have hSub (B x y : V) : Semiformula.Evalm V (y :> x :> B :> e) ε χ ↔
          Semiformula.Evalm V (y :> x :> e) ε ψ := by
        change Semiformula.Evalm V (y :> x :> B :> e) ε (ψ.subst dropB) ↔ _
        rw [Semiformula.eval_substs]
        have he : (fun j ↦ (dropB j).valm V (y :> x :> B :> e) ε) =
            (y :> x :> e) := by
          funext j
          exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) j
        rw [he]
      have hMatrixEval (B : V) : Semiformula.Evalm V (B :> e) ε matrix ↔
          ∀ x ∈ t.valm V e ε, ∃ y ∈ B, Semiformula.Evalm V (y :> x :> e) ε ψ := by
        simp only [matrix, eval_membershipBall, eval_membershipBex,
          Semiterm.val_bShift, Semiterm.val_bvar, hSub]
        rfl
      simp only [eval_membershipBall, Semiformula.eval_ex, hMatrixEval]
      rw [← collection_exists_iff
        (fun x y ↦ Semiformula.Evalm V (y :> x :> e) ε ψ)
        (formula_twoPrefix_definable ψ e ε) (t.valm V e ε)]
      exact forall_congr' (fun x ↦ imp_congr_right (fun _ ↦ hBody x))
    obtain ⟨ρ, hρ, hMatrixEq⟩ := hMatrix
    exact ⟨∃⁰ ρ, hρ.sigma, hOriginal.trans hMatrixEq.exs⟩

end LO.FirstOrder.SetTheory
