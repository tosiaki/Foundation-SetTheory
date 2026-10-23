module

public import Foundation.FirstOrder.SetTheory.BoundedSetPredicates

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]
variable {U : Set V}

/-- Extensionality for the inclusion of a transitive induced subtype.
The ambient target only needs all its members to belong to the subtype. -/
theorem transitiveSubtype_val_eq_of_mem_iff
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (a : U) (b : V)
    (hb : ∀ x ∈ b, x ∈ U) (h : ∀ x : U, x ∈ a ↔ x.val ∈ b) :
    a.val = b := by
  apply mem_ext_iff.mpr
  intro x
  constructor
  · intro hx
    let xU : U := ⟨x, hU a.val a.property x hx⟩
    exact (h xU).mp hx
  · intro hx
    let xU : U := ⟨x, hb x hx⟩
    exact (h xU).mpr hx

/-- Full ambient power-set closure and transitivity imply closure under
all ambient subsets, without a definability requirement on the subset. -/
theorem transitiveSubtype_mem_of_subset
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hPow : ∀ a : U, ℘ a.val ∈ U) (a : U) {b : V} (hb : b ⊆ a.val) : b ∈ U :=
  hU (℘ a.val) (hPow a) b (mem_power_iff.mpr hb)

variable [Nonempty U] [U ⊧ₘ* 𝗭]

theorem transitiveSubtype_empty_val
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) :
    (∅ : U).val = (∅ : V) :=
  isEmpty_iff_eq_empty.mp ((isEmpty_subtype_iff hU (∅ : U)).mp IsEmpty.empty)

theorem transitiveSubtype_zero_val
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) : (0 : U).val = (0 : V) :=
  transitiveSubtype_empty_val hU

theorem transitiveSubtype_doubleton_val
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (a b : U) :
    (doubleton a b).val = doubleton a.val b.val := by
  apply transitiveSubtype_val_eq_of_mem_iff hU
  · intro x hx
    rcases mem_doubleton_iff.mp hx with rfl | rfl
    · exact a.property
    · exact b.property
  · intro x
    rw [mem_doubleton_iff, mem_doubleton_iff]
    exact or_congr Subtype.val_injective.eq_iff.symm Subtype.val_injective.eq_iff.symm

theorem transitiveSubtype_singleton_val
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (a : U) :
    ({a} : U).val = ({a.val} : V) :=
  transitiveSubtype_doubleton_val hU a a

theorem transitiveSubtype_kpair_val
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (a b : U) :
    (⟨a, b⟩ₖ : U).val = (⟨a.val, b.val⟩ₖ : V) := by
  simp only [kpair, pair_eq_doubleton, transitiveSubtype_doubleton_val hU,
    transitiveSubtype_singleton_val hU]

theorem transitiveSubtype_sUnion_val
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (a : U) :
    (⋃ˢ a).val = ⋃ˢ a.val := by
  apply transitiveSubtype_val_eq_of_mem_iff hU
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
    exact hU y (hU a.val a.property y hy) x hxy
  · intro x
    constructor
    · intro hx
      obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
      exact mem_sUnion_iff.mpr ⟨y.val, hy, hxy⟩
    · intro hx
      obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
      exact mem_sUnion_iff.mpr ⟨⟨y, hU a.val a.property y hy⟩, hy, hxy⟩

theorem transitiveSubtype_union_val
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (a b : U) :
    (a ∪ b).val = a.val ∪ b.val := by
  simp only [union_def, transitiveSubtype_sUnion_val hU, transitiveSubtype_doubleton_val hU]

theorem transitiveSubtype_sdiff_val
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (a b : U) :
    (a \ b).val = a.val \ b.val := by
  apply transitiveSubtype_val_eq_of_mem_iff hU
  · intro x hx
    exact hU a.val a.property x (mem_sdiff_iff.mp hx).1
  · intro x
    simp only [mem_sdiff_iff]
    rfl

theorem transitiveSubtype_succ_val
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (a : U) :
    (succ a).val = succ a.val := by
  apply transitiveSubtype_val_eq_of_mem_iff hU
  · intro x hx
    rcases mem_succ_iff.mp hx with rfl | hx
    · exact a.property
    · exact hU a.val a.property x hx
  · intro x
    rw [mem_succ_iff, mem_succ_iff]
    exact or_congr Subtype.val_injective.eq_iff.symm Iff.rfl

theorem transitiveSubtype_prod_val
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (a b : U) :
    (a ×ˢ b).val = a.val ×ˢ b.val := by
  apply mem_ext_iff.mpr
  intro p
  constructor
  · intro hp
    let pU : U := ⟨p, hU _ (a ×ˢ b).property p hp⟩
    obtain ⟨x, hx, y, hy, he⟩ := mem_prod_iff.mp (show pU ∈ a ×ˢ b from hp)
    exact mem_prod_iff.mpr ⟨x.val, hx, y.val, hy,
      (congrArg Subtype.val he).trans (transitiveSubtype_kpair_val hU x y)⟩
  · intro hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hp
    let xU : U := ⟨x, hU a.val a.property x hx⟩
    let yU : U := ⟨y, hU b.val b.property y hy⟩
    have hm : (⟨xU, yU⟩ₖ : U) ∈ a ×ˢ b :=
      mem_prod_iff.mpr ⟨xU, hx, yU, hy, rfl⟩
    exact (transitiveSubtype_kpair_val hU xU yU) ▸ hm

/-- The subtype power set agrees with the full ambient power set exactly
under the stated ambient power-set closure assumption. -/
theorem transitiveSubtype_power_val
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hPow : ∀ a : U, ℘ a.val ∈ U) (a : U) :
    (℘ a).val = ℘ a.val := by
  apply transitiveSubtype_val_eq_of_mem_iff hU
  · intro b hb
    exact transitiveSubtype_mem_of_subset hU hPow a (mem_power_iff.mp hb)
  · intro b
    rw [mem_power_iff, mem_power_iff]
    exact subset_subtype_iff hU b a

/-- Inductiveness is absolute once the actual empty and successor
operations have been identified. -/
theorem isInductive_transitiveSubtype_iff
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (a : U) :
    IsInductive a ↔ IsInductive a.val := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · exact (transitiveSubtype_empty_val hU) ▸ h.1
    · intro x hx
      let xU : U := ⟨x, hU a.val a.property x hx⟩
      exact (transitiveSubtype_succ_val hU xU) ▸ h.2 xU hx
  · intro h
    refine ⟨?_, ?_⟩
    · change (∅ : U).val ∈ a.val
      rw [transitiveSubtype_empty_val hU]
      exact h.1
    · intro x hx
      change (succ x).val ∈ a.val
      rw [transitiveSubtype_succ_val hU]
      exact h.2 x.val hx

/-- Omega agreement only needs the ambient omega to be present.
No ambient choice or Replacement is used. -/
theorem transitiveSubtype_omega_val
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (hω : (ω : V) ∈ U) :
    (ω : U).val = (ω : V) := by
  let omegaU : U := ⟨ω, hω⟩
  have hIndU : IsInductive omegaU :=
    (isInductive_transitiveSubtype_iff hU omegaU).mpr ω_isInductive
  have hIndV : IsInductive (ω : U).val :=
    (isInductive_transitiveSubtype_iff hU (ω : U)).mp ω_isInductive
  exact subset_antisymm
    ((subset_subtype_iff hU (ω : U) omegaU).mp hIndU.ω_subset)
    hIndV.ω_subset

end LO.FirstOrder.SetTheory

