module

public import Foundation.FirstOrder.SetTheory.LevyFunctionClosure

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Uniform semantic equivalence over ZF models. The two formulas have
the same free names and the same bound-variable context. In contrast to
model-relative definability, no defining formula may depend on the model. -/
def ZFFormulaEquivalent.{u, v} {ξ : Type u} (φ ψ : Semiformula ℒₛₑₜ ξ k) : Prop :=
  ∀ (V : Type v) [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙],
    ∀ (v : Fin k → V) (ε : ξ → V),
      Semiformula.Evalm V v ε φ ↔ Semiformula.Evalm V v ε ψ

universe u v w
variable {ξ : Type u} {ζ : Type w}

namespace ZFFormulaEquivalent
theorem refl (φ : Semiformula ℒₛₑₜ ξ k) : ZFFormulaEquivalent.{u,v} φ φ :=
  fun _ _ _ _ _ _ _ ↦ Iff.rfl

theorem symm {φ ψ : Semiformula ℒₛₑₜ ξ k}
    (h : ZFFormulaEquivalent.{u,v} φ ψ) : ZFFormulaEquivalent.{u,v} ψ φ :=
  fun V _ _ _ _ v ε ↦ (h V v ε).symm

theorem trans {φ ψ χ : Semiformula ℒₛₑₜ ξ k}
    (h : ZFFormulaEquivalent.{u,v} φ ψ) (g : ZFFormulaEquivalent.{u,v} ψ χ) :
    ZFFormulaEquivalent.{u,v} φ χ :=
  fun V _ _ _ _ v ε ↦ (h V v ε).trans (g V v ε)

theorem neg {φ ψ : Semiformula ℒₛₑₜ ξ k}
    (h : ZFFormulaEquivalent.{u,v} φ ψ) : ZFFormulaEquivalent.{u,v} (∼ φ) (∼ ψ) := by
  intro V _ _ _ _ v ε
  simpa using not_congr (h V v ε)

theorem rew {φ ψ : Semiformula ℒₛₑₜ ξ k}
    (h : ZFFormulaEquivalent.{u,v} φ ψ) (σ : Rew ℒₛₑₜ ξ k ζ l) :
    ZFFormulaEquivalent.{w,v} (σ ▹ φ) (σ ▹ ψ) := by
  intro V _ _ _ _ v ε
  simp only [Semiformula.eval_rew]
  exact h V _ _

theorem exs {φ ψ : Semiformula ℒₛₑₜ ξ (k + 1)}
    (h : ZFFormulaEquivalent.{u,v} φ ψ) : ZFFormulaEquivalent.{u,v} (∃⁰ φ) (∃⁰ ψ) := by
  intro V _ _ _ _ v ε
  simpa only [Semiformula.eval_ex] using exists_congr (fun x ↦ h V (x :> v) ε)

theorem all {φ ψ : Semiformula ℒₛₑₜ ξ (k + 1)}
    (h : ZFFormulaEquivalent.{u,v} φ ψ) : ZFFormulaEquivalent.{u,v} (∀⁰ φ) (∀⁰ ψ) := by
  intro V _ _ _ _ v ε
  simpa only [Semiformula.eval_all] using forall_congr' (fun x ↦ h V (x :> v) ε)
end ZFFormulaEquivalent

/-- Classification of an external formula by a single strict normal
form valid uniformly in all ZF models. This is deliberately stronger
than model-relative LevyDefinable. -/
def IsLevyFormula (Γ : Polarity) (s : ℕ) (φ : Semiformula ℒₛₑₜ ξ k) : Prop :=
  ∃ ψ, IsLevyNormal Γ s ψ ∧ ZFFormulaEquivalent.{u,v} φ ψ

namespace IsLevyFormula
theorem of_normal {Γ : Polarity} {s : ℕ} {φ : Semiformula ℒₛₑₜ ξ k}
    (hφ : IsLevyNormal Γ s φ) : IsLevyFormula.{u,v} Γ s φ :=
  ⟨φ,hφ,ZFFormulaEquivalent.refl φ⟩

theorem of_bounded (Γ : Polarity) {φ : Semiformula ℒₛₑₜ ξ k}
    (hφ : IsMembershipBounded φ) : IsLevyFormula.{u,v} Γ 0 φ :=
  of_normal (.bounded Γ hφ)

theorem neg {Γ : Polarity} {s : ℕ} {φ : Semiformula ℒₛₑₜ ξ k}
    (hφ : IsLevyFormula.{u,v} Γ s φ) : IsLevyFormula.{u,v} Γ.alt s (∼ φ) := by
  obtain ⟨ψ,hψ,hEq⟩ := hφ
  exact ⟨∼ ψ,hψ.neg,hEq.neg⟩

theorem rew {Γ : Polarity} {s : ℕ} {φ : Semiformula ℒₛₑₜ ξ k}
    (hφ : IsLevyFormula.{u,v} Γ s φ) (σ : Rew ℒₛₑₜ ξ k ζ l) :
    IsLevyFormula.{w,v} Γ s (σ ▹ φ) := by
  obtain ⟨ψ,hψ,hEq⟩ := hφ
  exact ⟨σ ▹ ψ,hψ.rew σ,hEq.rew σ⟩

theorem sigma {s : ℕ} {φ : Semiformula ℒₛₑₜ ξ (k + 1)}
    (hφ : IsLevyFormula.{u,v} 𝚷 s φ) : IsLevyFormula.{u,v} 𝚺 (s + 1) (∃⁰ φ) := by
  obtain ⟨ψ,hψ,hEq⟩ := hφ
  exact ⟨∃⁰ ψ,hψ.sigma,hEq.exs⟩

theorem pi {s : ℕ} {φ : Semiformula ℒₛₑₜ ξ (k + 1)}
    (hφ : IsLevyFormula.{u,v} 𝚺 s φ) : IsLevyFormula.{u,v} 𝚷 (s + 1) (∀⁰ φ) := by
  obtain ⟨ψ,hψ,hEq⟩ := hφ
  exact ⟨∀⁰ ψ,hψ.pi,hEq.all⟩

/-- Uniform classification gives the expected model-relative definition,
without introducing new free names into the uniform normal form. -/
theorem definable {Γ : Polarity} {s : ℕ} {φ : Semiformula ℒₛₑₜ ξ k}
    (hφ : IsLevyFormula.{u,v} Γ s φ)
    (V : Type v) [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙] (ε : ξ → V) :
    LevyDefinable Γ s (fun v ↦ Semiformula.Evalm V v ε φ) := by
  obtain ⟨ψ,hψ,hEq⟩ := hφ
  refine ⟨Rew.rewriteMap ε ▹ ψ,hψ.rew (Rew.rewriteMap ε),?_⟩
  intro v
  simpa only [Semiformula.eval_rewriteMap,Function.comp_def,id_eq] using hEq V v ε

end IsLevyFormula
end LO.FirstOrder.SetTheory
