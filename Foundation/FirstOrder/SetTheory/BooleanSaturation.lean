module

public import Foundation.FirstOrder.SetTheory.BooleanAntichain
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Saturation is indexed by infinite cardinals. A partition means a
pairwise disjoint family of nonzero elements with join one. -/
def IsCardinalSaturatedBooleanAlgebraOn (B m c z o κ : V) : Prop :=
  IsCardinal κ ∧ (ω : V) ⊆ κ ∧
    ∀ H : V, IsBooleanPartitionOf H B m c z o → ¬ H ≋ κ

instance IsCardinalSaturatedBooleanAlgebraOn.definable :
    Language.DefinableRel₆ ℒₛₑₜ (IsCardinalSaturatedBooleanAlgebraOn (V := V)) := by
  unfold IsCardinalSaturatedBooleanAlgebraOn
  apply Language.Definable.and
  · definability
  apply Language.Definable.and
  · definability
  apply Language.Definable.all
  apply Language.Definable.imp
  · exact IsBooleanPartitionOf.definable.retraction ![0, 1, 2, 3, 4, 5]
  · definability

/-- The least infinite cardinal at which there is no partition. -/
def IsBooleanSaturation (B m c z o κ : V) : Prop :=
  IsCardinalSaturatedBooleanAlgebraOn B m c z o κ ∧
    ∀ μ : V, IsCardinalSaturatedBooleanAlgebraOn B m c z o μ → κ ⊆ μ

instance IsBooleanSaturation.definable :
    Language.DefinableRel₆ ℒₛₑₜ (IsBooleanSaturation (V := V)) := by
  unfold IsBooleanSaturation
  apply Language.Definable.and
  · exact IsCardinalSaturatedBooleanAlgebraOn.definable
  apply Language.Definable.all
  apply Language.Definable.imp
  · exact IsCardinalSaturatedBooleanAlgebraOn.definable.retraction ![1, 2, 3, 4, 5, 0]
  · definability

theorem IsBooleanSaturation.unique {B m c z o κ μ : V}
    (hκ : IsBooleanSaturation B m c z o κ)
    (hμ : IsBooleanSaturation B m c z o μ) : κ = μ :=
  subset_antisymm (hκ.2 μ hμ.1) (hμ.2 κ hκ.1)

section ZF
variable [V ⊧ₘ* 𝗭𝗙]

/-- Hartogs gives a saturation bound even when the carrier is not
well-orderable. Including omega makes the bound an infinite cardinal. -/
theorem booleanSaturated_hartogs (B m c z o : V) :
    IsCardinalSaturatedBooleanAlgebraOn B m c z o (hartogs (B ∪ ω)) := by
  have hω : (ω : V) ⊆ B ∪ ω := fun x hx ↦ mem_union_iff.mpr (Or.inr hx)
  letI : IsOrdinal (hartogs (B ∪ ω)) := hartogs_isOrdinal _
  refine ⟨hartogs_isCardinal _, ?_, ?_⟩
  · rcases IsOrdinal.subset_or_supset (α := (ω : V)) (β := hartogs (B ∪ ω)) with h | h
    · exact h
    · exact False.elim (hartogs_not_cardLE (B ∪ ω) (cardLE_of_subset (subset_trans h hω)))
  · intro H hH he
    apply hartogs_not_cardLE (B ∪ ω)
    exact he.ge.trans (cardLE_of_subset (fun x hx ↦ mem_union_iff.mpr (Or.inl (hH.1.1 x hx))))

theorem existsUnique_booleanSaturation (B m c z o : V) :
    ∃! κ : V, IsBooleanSaturation B m c z o κ := by
  have hDef : ℒₛₑₜ-predicate[V] (fun κ ↦ IsCardinalSaturatedBooleanAlgebraOn B m c z o κ) := by
    exact Language.Definable.substitution
      (f := ![(fun _ : Fin 1 → V ↦ B), (fun _ ↦ m), (fun _ ↦ c),
        (fun _ ↦ z), (fun _ ↦ o), (fun v ↦ v 0)])
      IsCardinalSaturatedBooleanAlgebraOn.definable
      (by intro i; fin_cases i <;> definability)
  obtain ⟨κ, _, hκ, hLeast⟩ := exists_least_ordinal_of_exists
    (fun κ ↦ IsCardinalSaturatedBooleanAlgebraOn B m c z o κ) hDef
    ⟨hartogs (B ∪ ω), hartogs_isOrdinal _, booleanSaturated_hartogs B m c z o⟩
  have hSat : IsBooleanSaturation B m c z o κ :=
    ⟨hκ, fun μ hμ ↦ hLeast μ hμ.1.1 hμ⟩
  exact ⟨κ, hSat, fun μ hμ ↦ hμ.unique hSat⟩

noncomputable def booleanSaturation (B m c z o : V) : V :=
  Classical.choose (existsUnique_booleanSaturation B m c z o)

theorem booleanSaturation_spec (B m c z o : V) :
    IsBooleanSaturation B m c z o (booleanSaturation B m c z o) :=
  (Classical.choose_spec (existsUnique_booleanSaturation B m c z o)).1

theorem booleanSaturation_isCardinal (B m c z o : V) :
    IsCardinal (booleanSaturation B m c z o) :=
  (booleanSaturation_spec B m c z o).1.1

theorem omega_subset_booleanSaturation (B m c z o : V) :
    (ω : V) ⊆ booleanSaturation B m c z o :=
  (booleanSaturation_spec B m c z o).1.2.1

theorem booleanSaturation_subset_hartogs (B m c z o : V) :
    booleanSaturation B m c z o ⊆ hartogs (B ∪ ω) :=
  (booleanSaturation_spec B m c z o).2 _ (booleanSaturated_hartogs B m c z o)

theorem booleanSaturation_eq_iff (B m c z o κ : V) :
    κ = booleanSaturation B m c z o ↔ IsBooleanSaturation B m c z o κ :=
  ⟨fun he ↦ he ▸ booleanSaturation_spec B m c z o,
    fun hκ ↦ hκ.unique (booleanSaturation_spec B m c z o)⟩

instance booleanSaturation.definable : Language.DefinableFunction₅ ℒₛₑₜ
    (booleanSaturation (V := V)) := by
  apply (IsBooleanSaturation.definable.retraction ![1, 2, 3, 4, 5, 0]).of_iff
  intro v
  exact booleanSaturation_eq_iff (v 1) (v 2) (v 3) (v 4) (v 5) (v 0)

/-- Every smaller infinite cardinal is realized by a partition. -/
theorem partition_exists_below_booleanSaturation {B m c z o κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hκs : κ ∈ booleanSaturation B m c z o) :
    ∃ H : V, IsBooleanPartitionOf H B m c z o ∧ H ≋ κ := by
  by_contra hNo
  have hSat : IsCardinalSaturatedBooleanAlgebraOn B m c z o κ := by
    refine ⟨hκ, hωκ, ?_⟩
    intro H hH he
    exact hNo ⟨H, hH, he⟩
  exact mem_irrefl κ ((booleanSaturation_spec B m c z o).2 κ hSat κ hκs)

end ZF
end LO.FirstOrder.SetTheory
