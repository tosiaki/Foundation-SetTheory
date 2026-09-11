module

public import Foundation.FirstOrder.SetTheory.WellFoundedClassRelation

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Internal induction along a definable, set-like well-founded class
relation. There is no separate base case: the predecessor premise is
vacuous at a minimal element. -/
theorem classRelation_induction (C : V → Prop) (R : V → V → Prop)
    (hC : ℒₛₑₜ-predicate[V] C) (hR : ℒₛₑₜ-relation[V] R)
    (hWF : IsWellFoundedClassRelation C R)
    (P : V → Prop) (hP : ℒₛₑₜ-predicate[V] P)
    (hStep : ∀ x : V, C x → (∀ y : V, C y → R y x → P y) → P x) :
    ∀ x : V, C x → P x := by
  letI := hC
  letI := hP
  by_contra! hn
  obtain ⟨x, ⟨hx, hnx⟩, hMin⟩ := hWF.exists_minimal_subclass hC hR
    (fun x ↦ C x ∧ ¬ P x) (by definability) (fun _ h ↦ h.1) hn
  apply hnx
  apply hStep x hx
  intro y hy hyx
  by_contra hny
  exact hMin y ⟨hy, hny⟩ hyx

omit [V ⊧ₘ* 𝗭𝗙] in
theorem IsWellFoundedClassRelation.irrefl {C : V → Prop} {R : V → V → Prop}
    (hWF : IsWellFoundedClassRelation C R) {x : V} (hx : C x) : ¬ R x x := by
  obtain ⟨y, hy, hMin⟩ := hWF.minimal ({x} : V)
    (fun y hy ↦ (show y = x by simpa using hy).symm ▸ hx) ⟨x, by simp⟩
  have he : y = x := by simpa using hy
  subst y
  exact hMin x (by simp)

end LO.FirstOrder.SetTheory
