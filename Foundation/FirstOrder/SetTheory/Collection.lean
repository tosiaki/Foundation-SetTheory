module

public import Foundation.FirstOrder.SetTheory.Rank

@[expose] public section

namespace LO.FirstOrder.SetTheory

namespace Axiom

/-- Collection for a ternary formula, with its third argument a parameter.
Inputs with no related object impose no requirement on the collecting set. -/
def collectionSchema (φ : Semisentence ℒₛₑₜ 3) : Sentence ℒₛₑₜ :=
  “∀ p A, ∃ B, ∀ x ∈ A, (∃ y, !φ x y p) → ∃ y ∈ B, !φ x y p”

end Axiom

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A single hierarchy stage contains a witness for each input for which
one exists. Replacement collects least witness ranks, not chosen witnesses. -/
theorem collection_rank_bound (R : V → V → Prop) (hR : ℒₛₑₜ-relation[V] R) (A : V) :
    ∃ γ : V, IsOrdinal γ ∧
      ∀ x ∈ A, (∃ y : V, R x y) → ∃ y ∈ cumulativeHierarchy γ, R x y := by
  letI := hR
  let D : V := {x ∈ A ; ∃ y, R x y}
  let L : V → V → Prop := fun x α ↦ IsOrdinal α ∧
    (∃ y : V, R x y ∧ rank y = α) ∧
    ∀ β : V, IsOrdinal β → (∃ y : V, R x y ∧ rank y = β) → α ⊆ β
  have hL : ℒₛₑₜ-relation[V] L := by unfold L; definability
  have hUnique : ∀ x ∈ D, ∃! α : V, L x α := by
    intro x hx
    obtain ⟨_, y, hy⟩ := mem_sep_iff.mp hx
    obtain ⟨α, ho, hw, hl⟩ := exists_least_ordinal_of_exists
      (fun α ↦ ∃ y : V, R x y ∧ rank y = α) (by definability)
      ⟨rank y, rank_isOrdinal y, y, hy, rfl⟩
    refine ⟨α, ⟨ho, hw, hl⟩, ?_⟩
    intro β hb
    exact subset_antisymm (hb.2.2 α ho hw) (hl β hb.1 hb.2.1)
  obtain ⟨S, hS⟩ := replacement_exists_on D L hL hUnique
  have hOrd : IsOrdinal (⋃ˢ S) := IsOrdinal.sUnion (fun α hα ↦ by
    obtain ⟨x, _, hx⟩ := (hS α).mp hα
    exact hx.1)
  letI := hOrd
  refine ⟨succ (⋃ˢ S), inferInstance, ?_⟩
  intro x hxA hx
  have hxD : x ∈ D := mem_sep_iff.mpr ⟨hxA, hx⟩
  obtain ⟨α, hα, _⟩ := hUnique x hxD
  have hαS := (hS α).mpr ⟨x, hxD, hα⟩
  obtain ⟨y, hy, hry⟩ := hα.2.1
  refine ⟨y, ?_, hy⟩
  rw [cumulativeHierarchy_succ hOrd, mem_power_iff]
  apply (subset_cumulativeHierarchy_iff_rank_le hOrd).mpr
  rw [hry]
  exact subset_sUnion_of_mem hαS

theorem collection_of_definable (R : V → V → Prop) (hR : ℒₛₑₜ-relation[V] R) (A : V) :
    ∃ B : V, ∀ x ∈ A, (∃ y : V, R x y) → ∃ y ∈ B, R x y := by
  obtain ⟨γ, _, hγ⟩ := collection_rank_bound R hR A
  exact ⟨cumulativeHierarchy γ, hγ⟩

/-- The requested parameterized schema, with argument order input, witness,
parameter. Definability may also carry additional fixed parameters. -/
theorem collection_with_parameter (R : V → V → V → Prop)
    (hR : ℒₛₑₜ-relation₃[V] R) (p A : V) :
    ∃ B : V, ∀ x ∈ A, (∃ y : V, R x y p) → ∃ y ∈ B, R x y p := by
  letI := hR
  exact collection_of_definable (fun x y ↦ R x y p) (by definability) A

/-- Usual total-on-the-domain formulation of Collection. -/
theorem collection_of_total (R : V → V → Prop) (hR : ℒₛₑₜ-relation[V] R) {A : V}
    (hTotal : ∀ x ∈ A, ∃ y : V, R x y) :
    ∃ B : V, ∀ x ∈ A, ∃ y ∈ B, R x y := by
  obtain ⟨B, hB⟩ := collection_of_definable R hR A
  exact ⟨B, fun x hx ↦ hB x hx (hTotal x hx)⟩

theorem models_collectionSchema_of_defined (φ : Semisentence ℒₛₑₜ 3)
    (R : V → V → V → Prop) (hR : ℒₛₑₜ-relation₃[V] R via φ) :
    V ⊧ₘ Axiom.collectionSchema φ := by
  letI := hR
  simpa [models_iff, Axiom.collectionSchema] using
    (fun p A : V ↦ collection_with_parameter R hR.to_definable p A)

/-- Every instance is a theorem of the semantics of ZF, not a new axiom
assumed by this development. -/
theorem models_collectionSchema (φ : Semisentence ℒₛₑₜ 3) : V ⊧ₘ Axiom.collectionSchema φ := by
  let R : V → V → V → Prop := fun x y p ↦ Semiformula.Evalbm V ![x, y, p] φ
  have hR : ℒₛₑₜ-relation₃[V] R via φ := ⟨fun v ↦ by
    have hv : ![v 0, v 1, v 2] = v := Matrix.fun_eq_vec_three.symm
    change Semiformula.Evalbm V v φ ↔ Semiformula.Evalbm V ![v 0, v 1, v 2] φ
    rw [hv]⟩
  exact models_collectionSchema_of_defined φ R hR

end LO.FirstOrder.SetTheory
