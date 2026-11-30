module

public import Foundation.FirstOrder.SetTheory.LevyRelativeConstructibleHierarchy
public import Foundation.FirstOrder.SetTheory.LevyAbsoluteness
public import Foundation.FirstOrder.SetTheory.RelativeConstructibleZF
public import Foundation.FirstOrder.SetTheory.ConstructibleSelfModel

@[expose] public section
namespace LO.FirstOrder.SetTheory

universe v
variable {V : Type v} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

section TransitiveZFModels
variable {U : Set V} [Nonempty U] [U ⊧ₘ* 𝗭] [U ⊧ₘ* 𝗭𝗙]

/-- The ordinal-guarded relative constructible hierarchy graph `Y = L_α[B]` is absolute
between a ZF model and any transitive ZF submodel `U`. -/
theorem relativeConstructibleHierarchy_graph_absolute
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (e : Fin 3 → U) :
    (IsOrdinal (e 2) ∧ e 0 = relativeConstructibleHierarchy (e 1) (e 2)) ↔
      (IsOrdinal (e 2).val ∧ (e 0).val = relativeConstructibleHierarchy (e 1).val (e 2).val) := by
  have hAbs := relativeConstructibleHierarchyFormula_deltaOne.1.delta_one_absolute hU
    relativeConstructibleHierarchyFormula_deltaOne.2 e (Empty.elim : Empty → U)
  exact (eval_relativeConstructibleHierarchyFormula e Empty.elim).symm.trans
    (hAbs.trans (eval_relativeConstructibleHierarchyFormula _ _))

/-- At every parameter `B ∈ U` and ordinal `α ∈ U`, `U` computes the exact same stage
`L_α[B]` as the ambient universe. -/
theorem relativeConstructibleHierarchy_values_agree
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (B α : U) (hα : IsOrdinal α.val) :
    (relativeConstructibleHierarchy B α).val = relativeConstructibleHierarchy B.val α.val := by
  have hαSmall : IsOrdinal α := (isOrdinal_subtype_iff hU α).mpr hα
  exact ((relativeConstructibleHierarchy_graph_absolute hU
    ![relativeConstructibleHierarchy B α, B, α]).mp ⟨hαSmall, rfl⟩).2

/-- **Inner-model minimality of `L[A]`**: for any transitive inner model `U` of `ZF`
containing all ordinals such that `A ∩ U ∈ U` (witnessed by `B ∈ U`), every element of
`L[A]` belongs to `U`. -/
theorem relativeConstructible_subset_innerModel
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hOrd : ∀ α : V, IsOrdinal α → α ∈ U)
    {A B : V} (hBU : B ∈ U) (hTrace : ∀ x : V, x ∈ B ↔ x ∈ A ∧ x ∈ U) :
    ∀ x : V, IsRelativeConstructible A x → x ∈ U := by
  have hStageMem (α : V) (hα : IsOrdinal α) :
      relativeConstructibleHierarchy B α ∈ U := by
    let BU : U := ⟨B, hBU⟩
    let αU : U := ⟨α, hOrd α hα⟩
    have hEq := relativeConstructibleHierarchy_values_agree hU BU αU hα
    exact hEq ▸ (relativeConstructibleHierarchy BU αU).property
  have hStageEq : ∀ α : Ordinal V,
      relativeConstructibleHierarchy A α.val = relativeConstructibleHierarchy B α.val := by
    apply transfinite_induction
      (P := fun α ↦ relativeConstructibleHierarchy A α = relativeConstructibleHierarchy B α)
      (by definability)
    intro α ih
    by_cases hz : α.val = 0
    · rw [hz, relativeConstructibleHierarchy_zero, relativeConstructibleHierarchy_zero]
    by_cases hs : ∃ β, α.val = succ β
    · obtain ⟨β, he⟩ := hs
      have hβα : β ∈ α.val := by rw [he]; simp
      have hβ := α.ordinal.of_mem hβα
      have hPrev := ih ⟨β, hβ⟩ (Ordinal.lt_def.mpr hβα)
      rw [he, relativeConstructibleHierarchy_succ A hβ,
        relativeConstructibleHierarchy_succ B hβ, hPrev]
      apply relativeDefinablePowerSet_congr
      have hStageU : relativeConstructibleHierarchy B β ∈ U := hStageMem β hβ
      apply mem_ext
      intro x
      simp only [mem_inter_iff]
      exact ⟨fun ⟨hxA, hxL⟩ ↦ ⟨(hTrace x).mpr ⟨hxA, hU _ hStageU x hxL⟩, hxL⟩,
        fun ⟨hxB, hxL⟩ ↦ ⟨((hTrace x).mp hxB).1, hxL⟩⟩
    · have hl : IsLimitOrdinal α.val := ⟨α.ordinal, hz, hs⟩
      apply mem_ext
      intro x
      rw [mem_relativeConstructibleHierarchy_limit A hl,
        mem_relativeConstructibleHierarchy_limit B hl]
      constructor
      · rintro ⟨β, hβα, hxβ⟩
        exact ⟨β, hβα, ih ⟨β, α.ordinal.of_mem hβα⟩ (Ordinal.lt_def.mpr hβα) ▸ hxβ⟩
      · rintro ⟨β, hβα, hxβ⟩
        exact ⟨β, hβα, (ih ⟨β, α.ordinal.of_mem hβα⟩ (Ordinal.lt_def.mpr hβα)).symm ▸ hxβ⟩
  intro x ⟨α, hα, hx⟩
  rw [hStageEq ⟨α, hα⟩] at hx
  exact hU _ (hStageMem α hα) x hx

end TransitiveZFModels

/-- The first-order sentence asserting `∃ B, V = L[B]`. -/
def axiomOfRelativeConstructibility : Sentence ℒₛₑₜ :=
  ∃⁰ ∀⁰ isRelativeConstructibleFormula

theorem eval_axiomOfRelativeConstructibility :
    (V ⊧ₘ axiomOfRelativeConstructibility) ↔ ∃ B : V, ∀ x : V, IsRelativeConstructible B x := by
  simp only [models_iff, axiomOfRelativeConstructibility, Semiformula.eval_ex,
    Semiformula.eval_all, eval_isRelativeConstructibleFormula,
    Matrix.cons_val_zero, Matrix.cons_val_one]

section RelativeConstructibleModel
attribute [local instance] relativeConstructible_modelsZermelo relativeConstructible_modelsZF
local instance (A : V) : Nonempty (relativeConstructibleClass A) := relativeConstructibleNonempty A
local instance (A : V) : (relativeConstructibleClass A) ⊧ₘ* 𝗭 := relativeConstructible_modelsZermelo A
local instance (A : V) : (relativeConstructibleClass A) ⊧ₘ* 𝗭𝗙 := relativeConstructible_modelsZF A

/-- Every constructible set lies in `L[A]` (`L ⊆ L[A]`). -/
theorem isRelativeConstructible_of_isConstructible (A : V) {x : V} (hx : IsConstructible x) :
    IsRelativeConstructible A x := by
  obtain ⟨α, hα, hxα⟩ := hx
  let αL : RelativeConstructible V A := ⟨α, isRelativeConstructible_of_isOrdinal A hα⟩
  have hAgree := constructibleHierarchy_values_agree (U := relativeConstructibleClass A)
    (relativeConstructibleClass_isTransitive A) αL hα
  have hxIn : x ∈ (constructibleHierarchy αL).val := hAgree.symm ▸ hxα
  exact relativeConstructibleClass_isTransitive A _ (constructibleHierarchy αL).property x hxIn

/-- Global `L[A]` computes the same hierarchy `L_α[B]` for every parameter `B ∈ L[A]`
and every ordinal `α ∈ L[A]`. -/
theorem relativeConstructibleHierarchy_in_relativeConstructible (A : V)
    (B α : RelativeConstructible V A) (hα : IsOrdinal α.val) :
    (relativeConstructibleHierarchy B α).val = relativeConstructibleHierarchy B.val α.val :=
  relativeConstructibleHierarchy_values_agree (U := relativeConstructibleClass A)
    (relativeConstructibleClass_isTransitive A) B α hα

/-- The trace `A ∩ L[A]` as an element of the model `RelativeConstructible V A`. -/
noncomputable def relativeConstructibleTraceElem (A : V) : RelativeConstructible V A :=
  ⟨relativeConstructibleTrace A, isRelativeConstructible_trace A⟩

/-- Inside `L[A]`, every set belongs to `L[A ∩ L[A]]`. -/
theorem relativeConstructible_isInternallyRelativeConstructible (A : V)
    (x : RelativeConstructible V A) :
    IsRelativeConstructible (relativeConstructibleTraceElem A) x := by
  obtain ⟨α, hα, hx⟩ := x.property
  let αL : RelativeConstructible V A := ⟨α, isRelativeConstructible_of_isOrdinal A hα⟩
  refine ⟨αL, (isOrdinal_subtype_iff (relativeConstructibleClass_isTransitive A) αL).mpr hα, ?_⟩
  change x.val ∈ (relativeConstructibleHierarchy (relativeConstructibleTraceElem A) αL).val
  rw [relativeConstructibleHierarchy_in_relativeConstructible A
    (relativeConstructibleTraceElem A) αL hα]
  change x.val ∈ relativeConstructibleHierarchy (relativeConstructibleTrace A) α
  rwa [← relativeConstructibleHierarchy_trace_eq A hα]

/-- `L[A]` satisfies the first-order sentence `∃ B, V = L[B]`. -/
theorem relativeConstructible_modelsAxiomOfRelativeConstructibility (A : V) :
    (RelativeConstructible V A) ⊧ₘ axiomOfRelativeConstructibility :=
  eval_axiomOfRelativeConstructibility.mpr
    ⟨relativeConstructibleTraceElem A, relativeConstructible_isInternallyRelativeConstructible A⟩

end RelativeConstructibleModel

end LO.FirstOrder.SetTheory
