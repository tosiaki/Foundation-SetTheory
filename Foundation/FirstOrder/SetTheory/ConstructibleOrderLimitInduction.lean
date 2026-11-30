module

public import Foundation.FirstOrder.SetTheory.ConstructibleOrderMembership

@[expose] public section
namespace LO.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- At a native finite stage the canonical relation is hereditarily finite:
its carrier is HF and the relation is a subset of the square of the carrier. -/
theorem constructibleWellOrder_mem_hf_of_mem_omega {a : V} (ha : a ∈ (ω : V)) :
    constructibleWellOrder a ∈ cumulativeHierarchy (ω : V) := by
  have hA : constructibleHierarchy a ∈ cumulativeHierarchy (ω : V) := by
    rw [constructibleHierarchy_eq_cumulativeHierarchy_of_mem_omega ha]
    exact cumulativeHierarchy_mem_of_mem IsOrdinal.ω ha
  exact isLimitOrdinal_omega.mem_cumulativeHierarchy_of_subset
    (isLimitOrdinal_omega.prod_mem_cumulativeHierarchy hA hA)
    (constructibleWellOrder_isWellOrderOn (IsOrdinal.nat ha)).1.subset_prod

/-- The only nonformal step in sharp admission is passing from an infinite
stage to its successor strictly inside the same later limit. At limit indices
one instead works over the index itself, so the next Def stage still fits. -/
theorem constructibleWellOrder_mem_laterLimit_of_succStep
    (hStep : ∀ {a δ : V}, IsOrdinal a → IsLimitOrdinal δ → a ∈ δ →
      (ω : V) ⊆ constructibleHierarchy a → constructibleWellOrder a ∈ constructibleHierarchy δ →
      constructibleWellOrder (succ a) ∈ constructibleHierarchy δ)
    {a δ : V} (hδ : IsLimitOrdinal δ) (haδ : a ∈ δ) :
    constructibleWellOrder a ∈ constructibleHierarchy δ := by
  have hAll : ∀ a : Ordinal V, ∀ δ : V, IsLimitOrdinal δ → a.val ∈ δ →
      constructibleWellOrder a.val ∈ constructibleHierarchy δ := by
    apply transfinite_induction (P := fun a : V ↦ ∀ δ : V, IsLimitOrdinal δ → a ∈ δ →
      constructibleWellOrder a ∈ constructibleHierarchy δ) (by definability)
    intro a ih θ hθ haθ
    by_cases hFin : a.val ∈ (ω : V)
    · exact mem_constructibleHierarchy_limit_of_hf hθ (constructibleWellOrder_mem_hf_of_mem_omega hFin)
    by_cases hSucc : ∃ b, a.val = succ b
    · obtain ⟨b,hb⟩ := hSucc
      have hba : b ∈ a.val := hb.symm ▸ mem_succ_self b
      letI : IsOrdinal b := a.ordinal.of_mem hba
      have hbθ := hθ.1.transitive _ haθ _ hba
      have hωb : (ω : V) ⊆ b := by
        rcases IsOrdinal.mem_trichotomy (α := ω) (β := b) with h | h | h
        · exact (a.ordinal.of_mem hba).transitive _ h
        · exact h ▸ subset_refl _
        · exact (hFin (hb.symm ▸ ω_succ_closed h)).elim
      rw [hb]
      exact hStep inferInstance hθ hbθ (subset_trans hωb (ordinal_subset_constructibleHierarchy inferInstance))
        (ih ⟨b,inferInstance⟩ (Ordinal.lt_def.mpr hba) θ hθ hbθ)
    · have hLim : IsLimitOrdinal a.val :=
        ⟨a.ordinal,fun h ↦ hFin (h.symm ▸ zero_mem_ω),hSucc⟩
      have hEarlier : ∀ b ∈ a.val, constructibleWellOrder b ∈ constructibleHierarchy a.val :=
        fun b hb ↦ ih ⟨b,a.ordinal.of_mem hb⟩ (Ordinal.lt_def.mpr hb) a.val hLim hb
      exact constructibleHierarchy_subset_of_mem hθ.1 (hθ.succ_mem haθ) _
        (constructibleWellOrder_mem_constructibleHierarchy_succ_limit hLim hEarlier)
  exact hAll ⟨a,hδ.1.of_mem haδ⟩ δ hδ haδ

end LO.FirstOrder.SetTheory
