module

public import Foundation.FirstOrder.SetTheory.WellFoundedClassRecursion

@[expose] public section

namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Successors of the values in a set-sized recursive history. -/
noncomputable def classRankSuccessors (f : V) : V :=
  repl (range f) (fun α β ↦ β = succ α) (by definability)
    (fun α ↦ ⟨succ α, rfl, fun _ h ↦ h⟩)

lemma mem_classRankSuccessors (f β : V) :
    β ∈ classRankSuccessors f ↔ ∃ α ∈ range f, β = succ α := mem_repl_iff

instance classRankSuccessors.definable : ℒₛₑₜ-function₁[V] classRankSuccessors := by
  have hd : Language.Definable ℒₛₑₜ (fun v : Fin 2 → V ↦
      ∀ β : V, β ∈ v 0 ↔ ∃ α ∈ range (v 1), β = succ α) := by definability
  apply hd.of_iff
  intro v
  change v 0 = classRankSuccessors (v 1) ↔ _
  rw [mem_ext_iff]
  simp only [mem_classRankSuccessors]

/-- The supremum of successor ranks, with supremum of the empty family 0. -/
noncomputable def classRankStep (_x f : V) : V := ⋃ˢ classRankSuccessors f

instance classRankStep.definable : ℒₛₑₜ-function₂[V] classRankStep := by
  unfold classRankStep
  definability

lemma mem_classRankStep (x f β : V) :
    β ∈ classRankStep x f ↔ ∃ α ∈ range f, β ∈ succ α := by
  simp only [classRankStep, mem_sUnion_iff, mem_classRankSuccessors]
  constructor
  · rintro ⟨γ, ⟨α, hα, rfl⟩, hβ⟩
    exact ⟨α, hα, hβ⟩
  · rintro ⟨α, hα, hβ⟩
    exact ⟨_, ⟨α, hα, rfl⟩, hβ⟩

theorem classRankStep_isOrdinal (x f : V) (h : ∀ α ∈ range f, IsOrdinal α) :
    IsOrdinal (classRankStep x f) := by
  apply IsOrdinal.sUnion
  intro β hβ
  obtain ⟨α, hα, rfl⟩ := (mem_classRankSuccessors f β).mp hβ
  letI := h α hα
  exact IsOrdinal.succ

section
variable (C : V → Prop) (R : V → V → Prop)
    (hC : ℒₛₑₜ-predicate[V] C) (hR : ℒₛₑₜ-relation[V] R)
    (hWF : IsWellFoundedClassRelation C R)

noncomputable def classRank : V → V :=
  classRecursion C R hC hR hWF classRankStep classRankStep.definable

instance classRank.definable : ℒₛₑₜ-function₁[V] (classRank C R hC hR hWF) :=
  classRecursion.definable C R hC hR hWF classRankStep classRankStep.definable

theorem classRank_eq {x : V} (hx : C x) :
    classRank C R hC hR hWF x = classRankStep x
      (classFunctionRestriction (classRank C R hC hR hWF) (classRank.definable C R hC hR hWF)
        (relationExtensionSet C R hWF.setLike x)) :=
  classRecursion_eq C R hC hR hWF classRankStep classRankStep.definable hx

/-- Explicit supremum equation: β is below the rank exactly when it is
below the successor rank of some predecessor. -/
theorem mem_classRank {x β : V} (hx : C x) :
    β ∈ classRank C R hC hR hWF x ↔
      ∃ y : V, C y ∧ R y x ∧ β ∈ succ (classRank C R hC hR hWF y) := by
  rw [classRank_eq C R hC hR hWF hx, mem_classRankStep]
  constructor
  · rintro ⟨α, hα, hβ⟩
    obtain ⟨y, hy⟩ := mem_range_iff.mp hα
    obtain ⟨hyPred, rfl⟩ := kpair_mem_classFunctionRestriction.mp hy
    have hyR := (mem_relationExtensionSet C R hWF.setLike x y).mp hyPred
    exact ⟨y, hyR.2.1, hyR.2.2, hβ⟩
  · rintro ⟨y, hyC, hyR, hβ⟩
    refine ⟨classRank C R hC hR hWF y, ?_, hβ⟩
    apply mem_range_iff.mpr
    exact ⟨y, kpair_mem_classFunctionRestriction.mpr
      ⟨(mem_relationExtensionSet C R hWF.setLike x y).mpr ⟨hx, hyC, hyR⟩, rfl⟩⟩

theorem classRank_isOrdinal : ∀ x : V, C x → IsOrdinal (classRank C R hC hR hWF x) := by
  apply classRelation_induction C R hC hR hWF
    (fun x ↦ IsOrdinal (classRank C R hC hR hWF x)) (by definability)
  intro x hx ih
  rw [classRank_eq C R hC hR hWF hx]
  apply classRankStep_isOrdinal
  intro α hα
  obtain ⟨y, hy⟩ := mem_range_iff.mp hα
  obtain ⟨hyPred, rfl⟩ := kpair_mem_classFunctionRestriction.mp hy
  have hyR := (mem_relationExtensionSet C R hWF.setLike x y).mp hyPred
  exact ih y hyR.2.1 hyR.2.2

/-- Strict inequality of ordinals is represented by membership. -/
theorem classRank_lt_of_rel {x y : V} (hx : C x) (hy : C y) (hxy : R x y) :
    classRank C R hC hR hWF x ∈ classRank C R hC hR hWF y :=
  (mem_classRank C R hC hR hWF hy).mpr ⟨x, hx, hxy, by simp⟩

theorem classRank_eq_zero_of_no_predecessors {x : V} (hx : C x)
    (hMin : ∀ y : V, C y → ¬ R y x) : classRank C R hC hR hWF x = 0 := by
  apply mem_ext
  intro β
  rw [mem_classRank C R hC hR hWF hx]
  simp only [zero_def, not_mem_empty, iff_false]
  rintro ⟨y, hy, hyx, _⟩
  exact hMin y hy hyx

end
end LO.FirstOrder.SetTheory
