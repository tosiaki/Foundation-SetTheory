module

public import Foundation.FirstOrder.SetTheory.MembershipBounded
public import Foundation.FirstOrder.SetTheory.SetModelSemantics

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V]

local instance boundedSetElementStructure (A : V) : SetStructure {x : V // x ∈ A} :=
  submodel (fun x : V ↦ x ∈ A)

/-- Relativizing a membership-bounded formula to a transitive set does not
change its truth when all parameters and assigned values belong to that set.
This concerns each fixed external formula, not a uniform internal truth
definition over nonstandard syntax codes. -/
theorem IsMembershipBounded.evalInSet_iff {ξ : Type*} {n : ℕ}
    {A : V} (hA : ∀ a ∈ A, ∀ b ∈ a, b ∈ A)
    {φ : Semiformula ℒₛₑₜ ξ n} (hφ : IsMembershipBounded φ)
    (e : Fin n → V) (ε : ξ → V)
    (he : ∀ i, e i ∈ A) (hε : ∀ i, ε i ∈ A) :
    evalInSet A e ε φ ↔ Semiformula.Evalm V e ε φ := by
  let eA : Fin n → {x : V // x ∈ A} := fun i ↦ ⟨e i, he i⟩
  let εA : ξ → {x : V // x ∈ A} := fun i ↦ ⟨ε i, hε i⟩
  have hInside := evalInSet_iff_subtype A φ eA εA
  have hAbsolute := hφ.eval_subtype_iff hA eA εA
  exact hInside.symm.trans hAbsolute

/-- The sentence form of bounded absoluteness has no assignment premises. -/
theorem IsMembershipBounded.setModelsSentence_iff {A : V}
    (hA : ∀ a ∈ A, ∀ b ∈ a, b ∈ A)
    {σ : Sentence ℒₛₑₜ} (hσ : IsMembershipBounded σ) :
    setModelsSentence A σ ↔ Semiformula.Evalbm V ![] σ := by
  exact hσ.evalInSet_iff hA ![] Empty.elim (fun i ↦ Fin.elim0 i) (fun i ↦ nomatch i)

variable [Nonempty V] [V ⊧ₘ* 𝗭]

/-- For bounded formulas with parameters in a transitive set, the internal
truth-defined subset is described by ordinary ambient truth. -/
theorem IsMembershipBounded.mem_truthSet_iff {ξ : Type*} {A X z : V}
    (hA : IsTransitive A) (hXA : X ⊆ A) (ε : ξ → V)
    (hε : ∀ i, ε i ∈ A) {φ : Semiformula ℒₛₑₜ ξ 1}
    (hφ : IsMembershipBounded φ) :
    z ∈ setFormulaTruthSet A X ε φ ↔ z ∈ X ∧ Semiformula.Evalm V ![z] ε φ := by
  rw [mem_setFormulaTruthSet]
  constructor
  · rintro ⟨hz, hEval⟩
    exact ⟨hz, (hφ.evalInSet_iff (fun a ha b hb ↦ hA.transitive a ha b hb)
      ![z] ε (fun i ↦ by
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        exact hXA z hz) hε).mp hEval⟩
  · rintro ⟨hz, hEval⟩
    exact ⟨hz, (hφ.evalInSet_iff (fun a ha b hb ↦ hA.transitive a ha b hb)
      ![z] ε (fun i ↦ by
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        exact hXA z hz) hε).mpr hEval⟩

end LO.FirstOrder.SetTheory

