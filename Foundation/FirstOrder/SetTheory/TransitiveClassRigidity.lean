module

public import Foundation.FirstOrder.SetTheory.MembershipInduction

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A surjective map between transitive classes which preserves and reflects
membership is the identity on its source. Injectivity need not be assumed:
it follows from the conclusion. Only the source and the map need explicit
definability hypotheses. No assertion is made outside the source class. -/
theorem transitiveClass_map_eq_self (C D : V → Prop) (F : V → V)
    (hC : ℒₛₑₜ-predicate[V] C) (hF : ℒₛₑₜ-function₁[V] F)
    (hTC : IsTransitiveClass C) (hTD : IsTransitiveClass D)
    (hMap : ∀ x : V, C x → D (F x))
    (hOnto : ∀ y : V, D y → ∃ x : V, C x ∧ F x = y)
    (hMem : ∀ x : V, C x → ∀ y : V, C y → (x ∈ y ↔ F x ∈ F y)) :
    ∀ x : V, C x → F x = x := by
  letI := hF
  apply membership_induction_on_class C (fun x ↦ F x = x) hC (by definability) hTC
  intro x hx ih
  apply mem_ext
  intro y
  constructor
  · intro hy
    obtain ⟨z, hz, he⟩ := hOnto y (hTD (F x) (hMap x hx) y hy)
    have hzx : z ∈ x := (hMem z hz x hx).mpr (he.symm ▸ hy)
    have hzy : z = y := (ih z hzx).symm.trans he
    exact hzy ▸ hzx
  · intro hy
    have hFy : F y ∈ F x := (hMem y (hTC x hx y hy) x hx).mp hy
    exact ih y hy ▸ hFy

/-- Membership-isomorphic transitive classes coincide, and the isomorphism
is their identity. The hypotheses are slightly weaker than bijectivity. -/
theorem transitiveClass_rigidity (C D : V → Prop) (F : V → V)
    (hC : ℒₛₑₜ-predicate[V] C) (hF : ℒₛₑₜ-function₁[V] F)
    (hTC : IsTransitiveClass C) (hTD : IsTransitiveClass D)
    (hMap : ∀ x : V, C x → D (F x))
    (hOnto : ∀ y : V, D y → ∃ x : V, C x ∧ F x = y)
    (hMem : ∀ x : V, C x → ∀ y : V, C y → (x ∈ y ↔ F x ∈ F y)) :
    (∀ x : V, C x → F x = x) ∧ C = D := by
  have hId := transitiveClass_map_eq_self C D F hC hF hTC hTD hMap hOnto hMem
  refine ⟨hId, ?_⟩
  funext x
  apply propext
  constructor
  · intro hx
    exact hId x hx ▸ hMap x hx
  · intro hx
    obtain ⟨y, hy, he⟩ := hOnto x hx
    have hyx : y = x := (hId y hy).symm.trans he
    exact hyx ▸ hy

end LO.FirstOrder.SetTheory
