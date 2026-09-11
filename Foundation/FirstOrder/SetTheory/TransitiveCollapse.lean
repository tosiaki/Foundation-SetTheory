module

public import Foundation.FirstOrder.SetTheory.WellFoundedClassRecursion

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

section
variable (C : V → Prop) (R : V → V → Prop)
    (hC : ℒₛₑₜ-predicate[V] C) (hR : ℒₛₑₜ-relation[V] R)
    (hWF : IsWellFoundedClassRelation C R)

/-- The collapse sends x to the set of collapses of its predecessors.
Without an extensionality assumption on R, this need not be injective
and need not reflect membership. -/
noncomputable def transitiveCollapse : V → V :=
  classRecursion C R hC hR hWF (fun _ f ↦ range f) (by definability)

instance transitiveCollapse.definable : ℒₛₑₜ-function₁[V] (transitiveCollapse C R hC hR hWF) :=
  classRecursion.definable C R hC hR hWF (fun _ f ↦ range f) (by definability)

theorem transitiveCollapse_eq {x : V} (hx : C x) :
    transitiveCollapse C R hC hR hWF x =
      range (classFunctionRestriction (transitiveCollapse C R hC hR hWF)
        (transitiveCollapse.definable C R hC hR hWF) (relationExtensionSet C R hWF.setLike x)) :=
  classRecursion_eq C R hC hR hWF (fun _ f ↦ range f) (by definability) hx

theorem mem_transitiveCollapse {x z : V} (hx : C x) :
    z ∈ transitiveCollapse C R hC hR hWF x ↔
      ∃ y : V, C y ∧ R y x ∧ z = transitiveCollapse C R hC hR hWF y := by
  rw [transitiveCollapse_eq C R hC hR hWF hx, mem_range_iff]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨hy, he⟩ := kpair_mem_classFunctionRestriction.mp hy
    have hyR := (mem_relationExtensionSet C R hWF.setLike x y).mp hy
    exact ⟨y, hyR.2.1, hyR.2.2, he⟩
  · rintro ⟨y, hyC, hyR, he⟩
    exact ⟨y, kpair_mem_classFunctionRestriction.mpr
      ⟨(mem_relationExtensionSet C R hWF.setLike x y).mpr ⟨hx, hyC, hyR⟩, he⟩⟩

theorem transitiveCollapse_mem_of_rel {x y : V} (hx : C x) (hy : C y) (hxy : R x y) :
    transitiveCollapse C R hC hR hWF x ∈ transitiveCollapse C R hC hR hWF y :=
  (mem_transitiveCollapse C R hC hR hWF hy).mpr ⟨x, hx, hxy, rfl⟩

/-- The image is a definable class, not necessarily a set. -/
def transitiveCollapseImage (z : V) : Prop :=
  ∃ x : V, C x ∧ transitiveCollapse C R hC hR hWF x = z

instance transitiveCollapseImage.definable :
    ℒₛₑₜ-predicate[V] (transitiveCollapseImage C R hC hR hWF) := by
  letI := hC
  unfold transitiveCollapseImage
  definability

/-- The image class is transitive for every well-founded class relation;
the source class itself need not be transitive. -/
theorem transitiveCollapseImage_isTransitive :
    IsTransitiveClass (transitiveCollapseImage C R hC hR hWF) := by
  rintro z ⟨x, hx, rfl⟩ w hw
  obtain ⟨y, hy, _, he⟩ := (mem_transitiveCollapse C R hC hR hWF hx).mp hw
  exact ⟨y, hy, he.symm⟩

theorem transitiveCollapse_eq_empty_of_no_predecessors {x : V} (hx : C x)
    (hMin : ∀ y : V, C y → ¬ R y x) : transitiveCollapse C R hC hR hWF x = ∅ := by
  apply mem_ext
  intro z
  rw [mem_transitiveCollapse C R hC hR hWF hx]
  simp only [not_mem_empty, iff_false]
  rintro ⟨y, hy, hyx, _⟩
  exact hMin y hy hyx

end
end LO.FirstOrder.SetTheory
