module

public import Foundation.FirstOrder.SetTheory.ClassFoundation

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Closure of a class under taking members. -/
def IsTransitiveClass (C : V → Prop) : Prop := ∀ x : V, C x → ∀ y ∈ x, C y

/-- Membership induction on a definable transitive class. The empty-set
case is included in the step, whose premise is then vacuous. -/
theorem membership_induction_on_class (C P : V → Prop)
    (hC : ℒₛₑₜ-predicate[V] C) (hP : ℒₛₑₜ-predicate[V] P)
    (hTrans : IsTransitiveClass C)
    (hStep : ∀ x : V, C x → (∀ y ∈ x, P y) → P x) : ∀ x : V, C x → P x := by
  letI := hC
  letI := hP
  by_contra! hNo
  obtain ⟨x, ⟨hxC, hxP⟩, hMin⟩ := exists_mem_minimal_of_definable
    (fun x ↦ C x ∧ ¬ P x) (by definability) hNo
  apply hxP
  apply hStep x hxC
  intro y hy
  by_contra hn
  exact hMin y hy ⟨hTrans x hxC y hy, hn⟩

theorem membership_induction (P : V → Prop) (hP : ℒₛₑₜ-predicate[V] P)
    (hStep : ∀ x : V, (∀ y ∈ x, P y) → P x) : ∀ x : V, P x := by
  exact fun x ↦ membership_induction_on_class (fun _ ↦ True) P (by definability) hP
    (fun _ _ _ _ ↦ trivial) (fun x _ ↦ hStep x) x trivial

end LO.FirstOrder.SetTheory
