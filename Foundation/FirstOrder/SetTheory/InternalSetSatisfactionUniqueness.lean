module

public import Foundation.FirstOrder.SetTheory.InternalSetSatisfactionRecursion
import Mathlib.Tactic.FinCases

@[expose] public section
namespace LO.FirstOrder.SetTheory

/-- Single-valued total graph, with the output in coordinate zero. -/
def internalSetTotalTruthGraph (Φ : Semisentence ℒₛₑₜ 5) : Sentence ℒₛₑₜ :=
  “∀ A X E p, ∃! y, !Φ y A X E p”

/-- Agreement is asserted only for admissible assignments and typed codes.
Values of a total graph outside that domain are unconstrained. -/
def internalSetTarskiAgreement (Φ : Semisentence ℒₛₑₜ 5) : Sentence ℒₛₑₜ := f“
  ∀ A X E n, n ∈ !isω → ∀ v ∈ !function.dfn A n, ∀ p,
    !IsInternalSetFormula.dfn X n p →
      (v ∈ !Φ A X E p ↔ v ∈ !internalSetTruthAssignments.dfn A X E p)”

variable {V : Type*} [SetStructure V] [Nonempty V]

theorem models_internalSetTotalTruthGraph (Φ : Semisentence ℒₛₑₜ 5) :
    V ⊧ₘ internalSetTotalTruthGraph Φ ↔
      ∀ A X E p : V, ∃! y : V, V ⊧/![y,A,X,E,p] Φ := by
  simp [internalSetTotalTruthGraph,models_iff,Matrix.comp_vecCons',Matrix.constant_eq_singleton]

private theorem exists_truthFunction_of_totalGraph {Φ : Semisentence ℒₛₑₜ 5}
    (h : V ⊧ₘ internalSetTotalTruthGraph Φ) :
    ∃ F : V → V → V → V → V, ℒₛₑₜ-function₄[V] F via Φ := by
  classical
  have ht := (models_internalSetTotalTruthGraph Φ).mp h
  let F (A X E p : V) := Classical.choose (ht A X E p)
  refine ⟨F,⟨fun e ↦ ?_⟩⟩
  have hEq : ![e 0,e 1,e 2,e 3,e 4] = e := by
    funext i
    fin_cases i <;> rfl
  change (V ⊧/e Φ) ↔ e 0 = F (e 1) (e 2) (e 3) (e 4)
  have hF := Classical.choose_spec (ht (e 1) (e 2) (e 3) (e 4))
  constructor
  · intro h
    apply hF.2
    change V ⊧/![e 0,e 1,e 2,e 3,e 4] Φ
    rwa [hEq]
  · intro he
    rw [← hEq]
    change V ⊧/![e 0,e 1,e 2,e 3,e 4] Φ
    rw [he]
    exact hF.1

/-- An actual ZF uniqueness theorem for every proposed definable
implementation of set satisfaction. The theorem quantifies over native
formula codes, not just external quotations. -/
theorem zf_proves_internalSetTarskiUniqueness (Φ : Semisentence ℒₛₑₜ 5) :
    𝗭𝗙 ⊢ internalSetTotalTruthGraph Φ ➝ (internalSetTarskiLaws Φ ➝ internalSetTarskiAgreement Φ) := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  letI : M ⊧ₘ* 𝗭 := models_of_subtheory (inferInstanceAs (M ⊧ₘ* 𝗭𝗙))
  simp only [Semantics.Imp.models_imply]
  intro hTot hLaws
  obtain ⟨F,hF⟩ := exists_truthFunction_of_totalGraph (V := M) hTot
  letI := hF
  have hT := (models_internalSetTarskiLaws Φ F).mp hLaws
  simp [internalSetTarskiAgreement,models_iff]
  intro A X E n hn v hv p hp
  exact hT.agrees hF.to_definable hp (show IsInternalAssignment A n v from ⟨hn,hv⟩)

end LO.FirstOrder.SetTheory
