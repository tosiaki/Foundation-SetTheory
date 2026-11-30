module

public import Foundation.FirstOrder.SetTheory.InternalSetSyntaxProductionCertificates

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- An arbitrary-arity literal case matrix. The test and both branches use
the same environment, so tests need not pack or store their inputs in an HF
container. In particular an erased distinguished name need not be HF. -/
def boundedSetSyntaxProductionCase {m : ℕ}
    (χ φ ψ : Semisentence ℒₛₑₜ m) : Semisentence ℒₛₑₜ m :=
  (χ ⋏ φ) ⋎ (∼χ ⋏ ψ)

theorem boundedSetSyntaxProductionCase_membershipBounded {m : ℕ}
    {χ φ ψ : Semisentence ℒₛₑₜ m}
    (hχ : IsMembershipBounded χ) (hφ : IsMembershipBounded φ)
    (hψ : IsMembershipBounded ψ) :
    IsMembershipBounded (boundedSetSyntaxProductionCase χ φ ψ) :=
  .or (.and hχ hφ) (.and hχ.neg hψ)

variable {V : Type*} [SetStructure V]

@[simp] theorem eval_boundedSetSyntaxProductionCase_iff {m : ℕ}
    (χ φ ψ : Semisentence ℒₛₑₜ m) (e : Fin m → V) :
    (V ⊧/e (boundedSetSyntaxProductionCase χ φ ψ)) ↔
      ((V ⊧/e χ) ∧ (V ⊧/e φ)) ∨ (¬ (V ⊧/e χ) ∧ (V ⊧/e ψ)) := by
  simp [boundedSetSyntaxProductionCase]

/-- Truth of the literal case is truth of the corresponding proposition-level
conditional, with no extra values or local witnesses. -/
theorem eval_boundedSetSyntaxProductionCase_if {m : ℕ}
    (χ φ ψ : Semisentence ℒₛₑₜ m) (e : Fin m → V) :
    (V ⊧/e (boundedSetSyntaxProductionCase χ φ ψ)) ↔
      @ite Prop (V ⊧/e χ) (Classical.propDecidable _)
        (V ⊧/e φ) (V ⊧/e ψ) := by
  rw [eval_boundedSetSyntaxProductionCase_iff]
  by_cases hχ : V ⊧/e χ <;> simp [hχ]

theorem eval_boundedSetSyntaxProductionCase_of_pos {m : ℕ}
    {χ φ ψ : Semisentence ℒₛₑₜ m} {e : Fin m → V} (hχ : V ⊧/e χ) :
    (V ⊧/e (boundedSetSyntaxProductionCase χ φ ψ)) ↔ (V ⊧/e φ) := by
  rw [eval_boundedSetSyntaxProductionCase_iff]
  simp only [hχ, true_and, not_true_eq_false, false_and, or_false]

theorem eval_boundedSetSyntaxProductionCase_of_neg {m : ℕ}
    {χ φ ψ : Semisentence ℒₛₑₜ m} {e : Fin m → V} (hχ : ¬ V ⊧/e χ) :
    (V ⊧/e (boundedSetSyntaxProductionCase χ φ ψ)) ↔ (V ⊧/e ψ) := by
  rw [eval_boundedSetSyntaxProductionCase_iff]
  simp only [hχ, false_and, not_false_eq_true, true_and, false_or]

/-- Raw branch soundness composes without any assumption on the test's
inputs, the output, or a support. The condition is literal matrix truth. -/
theorem boundedSetSyntaxProductionCase_sound {m : ℕ}
    {χ φ ψ : Semisentence ℒₛₑₜ m} {e : Fin m → V}
    {R : Prop} {y a b : V}
    (hχ : (V ⊧/e χ) ↔ R)
    (hφ : (V ⊧/e φ) → y = a) (hψ : (V ⊧/e ψ) → y = b)
    (h : V ⊧/e (boundedSetSyntaxProductionCase χ φ ψ)) :
    y = @ite V R (Classical.propDecidable _) a b := by
  rcases (eval_boundedSetSyntaxProductionCase_iff χ φ ψ e).mp h with
    ⟨hTest,hBranch⟩ | ⟨hTest,hBranch⟩
  · simpa only [if_pos (hχ.mp hTest)] using hφ hBranch
  · have hR : ¬ R := fun hR ↦ hTest (hχ.mpr hR)
    simpa only [if_neg hR] using hψ hBranch

/-- Transfer through a case requires preservation of the test, not merely
monotonicity of the branches. Thus a local transitivity condition cannot be
silently enlarged together with an outer support. -/
theorem boundedSetSyntaxProductionCase_mono {m : ℕ}
    {χ φ ψ : Semisentence ℒₛₑₜ m} {e d : Fin m → V}
    (hχ : (V ⊧/e χ) ↔ (V ⊧/d χ))
    (hφ : (V ⊧/e φ) → (V ⊧/d φ))
    (hψ : (V ⊧/e ψ) → (V ⊧/d ψ))
    (h : V ⊧/e (boundedSetSyntaxProductionCase χ φ ψ)) :
    V ⊧/d (boundedSetSyntaxProductionCase χ φ ψ) := by
  apply (eval_boundedSetSyntaxProductionCase_iff χ φ ψ d).mpr
  rcases (eval_boundedSetSyntaxProductionCase_iff χ φ ψ e).mp h with
    ⟨hTest,hBranch⟩ | ⟨hTest,hBranch⟩
  · exact .inl ⟨hχ.mp hTest,hφ hBranch⟩
  · exact .inr ⟨fun hd ↦ hTest (hχ.mpr hd),hψ hBranch⟩

end LO.FirstOrder.SetTheory
