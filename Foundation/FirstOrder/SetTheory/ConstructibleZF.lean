module

public import Foundation.FirstOrder.SetTheory.ConstructibleZermelo
public import Foundation.FirstOrder.SetTheory.ConstructibleReplacement

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Every external Replacement instance holds in the constructible
class, with every assignment of its free parameters in that class. -/
theorem constructible_modelsReplacement (φ : SyntacticSemiformula ℒₛₑₜ 2) :
    (Constructible V) ⊧ₘ Axiom.replacementSchema φ := by
  let M := Constructible V
  let P (ε : ℕ → M) (x y : M) : Prop := Semiformula.Evalm M ![x,y] ε φ
  suffices ∀ ε : ℕ → M, (∀ x : M, ∃! y : M, P ε x y) →
      ∀ X : M, ∃ Y : M, ∀ y : M, y ∈ Y ↔ ∃ x : M, x ∈ X ∧ P ε x y by
    simpa [M,models_iff,Axiom.replacementSchema,Matrix.constant_eq_singleton,
      Matrix.comp_vecCons',P] using this
  intro ε hUnique X
  let p : Fin φ.fvSup → M := fun i ↦ ε i.val
  have hBridge (x y : M) : P ε x y ↔
      evalInClass IsConstructible (x.val :> y.val :> (Subtype.val ∘ p))
        (Semiformula.captureParameters φ) := by
    have hCapture := Semiformula.eval_captureParameters (standardStructure M) φ ![x,y] ε
    have hClass := constructible_eval_iff (V := V) (Semiformula.captureParameters φ)
      (Matrix.appendr ![x,y] p)
    simpa only [Matrix.appendr_cons,Matrix.appendr_nil,Matrix.comp_vecCons'',p,P] using
      hCapture.symm.trans hClass
  have hUniqueAmbient : ∀ x ∈ X.val, ∃! y : V, IsConstructible y ∧
      evalInClass IsConstructible (x :> y :> (Subtype.val ∘ p))
        (Semiformula.captureParameters φ) := by
    intro x hx
    let xM : M := ⟨x,X.property.mem hx⟩
    obtain ⟨y,hy,hyUnique⟩ := hUnique xM
    refine ⟨y.val,⟨y.property,(hBridge xM y).mp hy⟩,?_⟩
    rintro z ⟨hz,hφ⟩
    exact congrArg Subtype.val (hyUnique ⟨z,hz⟩ ((hBridge xM ⟨z,hz⟩).mpr hφ))
  obtain ⟨Y,hY,hSpec⟩ := exists_constructible_replacement_on_class
    (Semiformula.captureParameters φ) (Subtype.val ∘ p) (fun i ↦ (p i).property)
    X.property hUniqueAmbient
  refine ⟨⟨Y,hY⟩,?_⟩
  intro y
  constructor
  · intro hy
    obtain ⟨x,hx,hφ⟩ := (hSpec y.val y.property).mp hy
    let xM : M := ⟨x,X.property.mem hx⟩
    exact ⟨xM,hx,(hBridge xM y).mpr hφ⟩
  · rintro ⟨x,hx,hφ⟩
    exact (hSpec y.val y.property).mpr ⟨x.val,hx,(hBridge x y).mp hφ⟩

/-- The constructible class, with inherited membership, is a model of
ZF. Both schemas range over all external formulas and all assignments
of their parameters in L. The ambient assumption is ZF alone, not AC.
This is a class-model theorem, not a uniform native class-truth predicate. -/
theorem constructible_modelsZF : (Constructible V) ⊧ₘ* 𝗭𝗙 := by
  have hZ {φ : Sentence ℒₛₑₜ} (hφ : φ ∈ 𝗭) : (Constructible V) ⊧ₘ φ :=
    modelsTheory_iff.mp (constructible_modelsZermelo (V := V)) hφ
  refine ⟨?_⟩
  intro σ hσ
  cases hσ with
  | axiom_of_equality σ hσ => exact hZ (Zermelo.axiom_of_equality σ hσ)
  | axiom_of_empty_set => exact hZ Zermelo.axiom_of_empty_set
  | axiom_of_extentionality => exact hZ Zermelo.axiom_of_extentionality
  | axiom_of_pairing => exact hZ Zermelo.axiom_of_pairing
  | axiom_of_union => exact hZ Zermelo.axiom_of_union
  | axiom_of_power_set => exact hZ Zermelo.axiom_of_power_set
  | axiom_of_infinity => exact hZ Zermelo.axiom_of_infinity
  | axiom_of_foundation => exact hZ Zermelo.axiom_of_foundation
  | axiom_of_separation φ => exact hZ (Zermelo.axiom_of_separation φ)
  | axiom_of_replacement φ => exact constructible_modelsReplacement φ

/-- Equivalent formulation using fixed-formula relativization to the
definable constructible class. It includes every ZF axiom instance. -/
theorem constructible_evalInClass_ZF {σ : Sentence ℒₛₑₜ} (hσ : σ ∈ 𝗭𝗙) :
    evalInClass (IsConstructible (V := V)) ![] σ :=
  (constructible_modelsSentence_iff σ).mp
    (modelsTheory_iff.mp (constructible_modelsZF (V := V)) hσ)

end LO.FirstOrder.SetTheory
