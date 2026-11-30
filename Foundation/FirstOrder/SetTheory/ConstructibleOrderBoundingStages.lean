module

public import Foundation.FirstOrder.SetTheory.CardinalLimitOrdinals

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A uniform working limit for constructing the canonical order at alpha.
It is an actual ordinal-arithmetic bound, not a bound inferred from rank. -/
noncomputable def constructibleOrderBoundingStage (α : V) : V :=
  IsOrdinal.ordinalMulValue (ω : V) (succ α)

instance constructibleOrderBoundingStage.definable :
    ℒₛₑₜ-function₁[V] (constructibleOrderBoundingStage (V := V)) :=
  Language.DefinableFunction₁.comp (F := IsOrdinal.ordinalMulValue (ω : V))
    (Language.DefinableFunction₁.comp (F := succ) (Language.DefinableFunction.projection 0))

private theorem boundingMul_extend (u x : V) (hux : u ∈ x) :
    u ∈ IsOrdinal.OrdinalMulSuccStep (ω : V) x := by
  exact IsOrdinal.ordinalAddValue_extend_left_of_pos
    (ω : V) (show IsOrdinal (ω : V) from inferInstance) zero_mem_ω u x hux

private theorem boundingMul_strict {β γ : V} (hγ : IsOrdinal γ) (hβγ : β ∈ γ) :
    IsOrdinal.ordinalMulValue (ω : V) β ∈ IsOrdinal.ordinalMulValue (ω : V) γ :=
  IsOrdinal.ordinalMulValue_strictIncreasing_right_of_left_pos
    (ω : V) (show IsOrdinal (ω : V) from inferInstance) zero_mem_ω
    boundingMul_extend hγ hβγ

private theorem boundingMul_dominates {α : V} (hα : IsOrdinal α) :
    α ⊆ IsOrdinal.ordinalMulValue (ω : V) α :=
  strictIncreasing_function_subset_value (IsOrdinal.ordinalMulValue (ω : V))
    (IsOrdinal.ordinalMulValue_definable (ω : V))
    (fun _ _ _ hγ hβγ ↦ boundingMul_strict hγ hβγ)
    (fun α hα ↦ IsOrdinal.ordinalMulValue_isOrdinal (ω : V) α inferInstance hα) α hα

/-- The working bound is always a nonzero limit ordinal. -/
theorem constructibleOrderBoundingStage_isLimit {α : V} (hα : IsOrdinal α) :
    IsLimitOrdinal (constructibleOrderBoundingStage α) := by
  rw [constructibleOrderBoundingStage,IsOrdinal.ordinalMulValue_succ (ω : V) α hα]
  exact ordinalAdd_omega_isLimit
    (IsOrdinal.ordinalMulValue_isOrdinal (ω : V) α inferInstance hα)

/-- The ordinal being constructed is strictly below its working limit. -/
theorem ordinal_mem_constructibleOrderBoundingStage {α : V} (hα : IsOrdinal α) :
    α ∈ constructibleOrderBoundingStage α :=
  boundingMul_dominates hα.succ α (mem_succ_self α)

/-- Even the next carrier index is available inside the working limit. -/
theorem succ_mem_constructibleOrderBoundingStage {α : V} (hα : IsOrdinal α) :
    succ α ∈ constructibleOrderBoundingStage α :=
  (constructibleOrderBoundingStage_isLimit hα).succ_mem
    (ordinal_mem_constructibleOrderBoundingStage hα)

theorem constructibleOrderBoundingStage_strict {α β : V}
    (hα : IsOrdinal α) (hβα : β ∈ α) :
    constructibleOrderBoundingStage β ∈ constructibleOrderBoundingStage α := by
  have hβ := hα.of_mem hβα
  letI := hα
  letI := hβ
  have hSucc : succ β ∈ succ α :=
    mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (IsOrdinal.succ_subset_of_mem hβα))
  exact boundingMul_strict hα.succ hSucc

/-- Earlier admitted order values remain inside the next working limit:
the extra Def successor on an earlier bound is still strictly below it. -/
theorem succ_constructibleOrderBoundingStage_mem {α β : V}
    (hα : IsOrdinal α) (hβα : β ∈ α) :
    succ (constructibleOrderBoundingStage β) ∈ constructibleOrderBoundingStage α :=
  (constructibleOrderBoundingStage_isLimit hα).succ_mem
    (constructibleOrderBoundingStage_strict hα hβα)

theorem succ_constructibleOrderBoundingStage_subset {α β : V}
    (hα : IsOrdinal α) (hβα : β ∈ α) :
    succ (constructibleOrderBoundingStage β) ⊆ constructibleOrderBoundingStage α :=
  (constructibleOrderBoundingStage_isLimit hα).1.transitive
    _ (succ_constructibleOrderBoundingStage_mem hα hβα)

theorem constructibleOrderBoundingStage_mono {α β : V}
    (hα : IsOrdinal α) (hβ : IsOrdinal β) (hαβ : α ⊆ β) :
    constructibleOrderBoundingStage α ⊆ constructibleOrderBoundingStage β := by
  letI := hα
  letI := hβ
  rcases IsOrdinal.subset_iff.mp hαβ with rfl | hαβ
  · exact subset_refl _
  · exact (constructibleOrderBoundingStage_isLimit hβ).1.transitive
      _ (constructibleOrderBoundingStage_strict hβ hαβ)

end LO.FirstOrder.SetTheory
