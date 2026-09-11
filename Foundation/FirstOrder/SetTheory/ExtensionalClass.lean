module

public import Foundation.FirstOrder.SetTheory.WellFoundedClassRelation
public import Foundation.FirstOrder.SetTheory.MembershipInduction

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Points of C are determined by their predecessors within C. -/
def IsExtensionalClassRelation (C : V → Prop) (R : V → V → Prop) : Prop :=
  ∀ x : V, C x → ∀ y : V, C y → (∀ z : V, C z → (R z x ↔ R z y)) → x = y

/-- Extensionality of membership restricted to a class. -/
def IsExtensionalClass (C : V → Prop) : Prop :=
  IsExtensionalClassRelation C (fun z x ↦ z ∈ x)

omit [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] in
theorem IsExtensionalClassRelation.eq_iff {C : V → Prop} {R : V → V → Prop}
    (hE : IsExtensionalClassRelation C R) {x y : V} (hx : C x) (hy : C y) :
    x = y ↔ ∀ z : V, C z → (R z x ↔ R z y) :=
  ⟨fun h ↦ by subst y; simp, hE x hx y hy⟩

omit [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] in
theorem IsExtensionalClassRelation.extension_eq_iff {C : V → Prop} {R : V → V → Prop}
    (hE : IsExtensionalClassRelation C R) {x y : V} (hx : C x) (hy : C y) :
    relationExtension C R x = relationExtension C R y ↔ x = y := by
  constructor
  · intro he
    apply hE x hx y hy
    intro z hz
    have h := congrFun he z
    change (C z ∧ R z x) = (C z ∧ R z y) at h
    simpa only [hz, true_and] using Iff.of_eq h
  · rintro rfl
    rfl

theorem IsTransitiveClass.isExtensional {C : V → Prop} (hT : IsTransitiveClass C) :
    IsExtensionalClass C := by
  intro x hx y hy he
  apply mem_ext
  intro z
  exact ⟨fun hz ↦ (he z (hT x hx z hz)).mp hz,
    fun hz ↦ (he z (hT y hy z hz)).mpr hz⟩

end LO.FirstOrder.SetTheory
