module

public import Foundation.FirstOrder.SetTheory.RelativeConstructibleWellOrder
public import Foundation.FirstOrder.SetTheory.RelativeConstructibleSelfModel
public import Foundation.FirstOrder.SetTheory.WellOrderRestriction

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- If every set in a `ZF` universe belongs to `L[A]`, then every set is well-orderable
(since every set is a subset of some stage `L_α[A]`, which carries a canonical well-order). -/
theorem hasWellOrdering_of_relativeConstructible {A : V}
    (hVLA : ∀ X : V, IsRelativeConstructible A X) : HasWellOrdering V := by
  intro X
  obtain ⟨α, hα, hX⟩ := hVLA X
  apply (relativeConstructibleHierarchy_isWellOrderable A hα).of_subset
  intro x hx
  exact (relativeConstructibleHierarchy_isTransitive A hα).transitive X hX x hx

/-- `V = L[A]` implies the Axiom of Choice in `ZF`. -/
theorem hasChoice_of_relativeConstructible {A : V}
    (hVLA : ∀ X : V, IsRelativeConstructible A X) : HasChoice V :=
  (hasWellOrdering_of_relativeConstructible hVLA).hasChoice

theorem modelsZFC_of_relativeConstructible {A : V}
    (hVLA : ∀ X : V, IsRelativeConstructible A X) : V ⊧ₘ* 𝗭𝗙𝗖 :=
  ModelsTheory.add_iff.mpr ⟨inferInstance,
    models_AC_iff.mpr (hasChoice_of_relativeConstructible hVLA)⟩

section RelativeConstructibleModel
attribute [local instance] relativeConstructible_modelsZermelo relativeConstructible_modelsZF

/-- Inside `L[A]`, every set is well-orderable (witnessed by `V = L[A ∩ L[A]]` inside `L[A]`). -/
theorem relativeConstructible_hasWellOrdering (A : V) :
    HasWellOrdering (RelativeConstructible V A) :=
  hasWellOrdering_of_relativeConstructible
    (relativeConstructible_isInternallyRelativeConstructible A)

/-- Inside `L[A]`, the Axiom of Choice holds. -/
theorem relativeConstructible_hasChoice (A : V) :
    HasChoice (RelativeConstructible V A) :=
  (relativeConstructible_hasWellOrdering A).hasChoice

/-- **`L[A] ⊧ ZFC`**: for any set `A` in any model of `ZF`, the relative constructible
universe `L[A]` satisfies full `ZFC`. -/
theorem relativeConstructible_modelsZFC (A : V) :
    (RelativeConstructible V A) ⊧ₘ* 𝗭𝗙𝗖 :=
  ModelsTheory.add_iff.mpr
    ⟨relativeConstructible_modelsZF A, models_AC_iff.mpr (relativeConstructible_hasChoice A)⟩

end RelativeConstructibleModel

end LO.FirstOrder.SetTheory
