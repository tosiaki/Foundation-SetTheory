module

public import Foundation.FirstOrder.SetTheory.AlmostDisjointCardinality

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Replace values outside b by zero, retaining the entire domain. -/
noncomputable def truncatedFunction (f b μ : V) : V :=
  sep (μ ×ˢ (b ∪ {0})) (fun p ↦
    (f ‘ (kpair.π₁ p) ∈ b ∧ kpair.π₂ p = f ‘ (kpair.π₁ p)) ∨
    (f ‘ (kpair.π₁ p) ∉ b ∧ kpair.π₂ p = 0)) (by definability)

theorem kpair_mem_truncatedFunction {f b μ i y : V} :
    ⟨i, y⟩ₖ ∈ truncatedFunction f b μ ↔ i ∈ μ ∧ y ∈ b ∪ {0} ∧
      ((f ‘ i ∈ b ∧ y = f ‘ i) ∨ (f ‘ i ∉ b ∧ y = 0)) := by
  simp [truncatedFunction, and_assoc]

instance truncatedFunction.definable : ℒₛₑₜ-function₃[V] truncatedFunction := by
  have hd : ℒₛₑₜ-relation₄[V] (fun A f b μ ↦ ∀ p, p ∈ A ↔
    p ∈ μ ×ˢ (b ∪ {0}) ∧ ((f ‘ (kpair.π₁ p) ∈ b ∧ kpair.π₂ p = f ‘ (kpair.π₁ p)) ∨
    (f ‘ (kpair.π₁ p) ∉ b ∧ kpair.π₂ p = 0))) := by definability
  apply hd.of_iff
  intro v
  change v 0 = truncatedFunction (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, truncatedFunction, mem_sep_iff]

theorem truncatedFunction_mem (f b μ : V) : truncatedFunction f b μ ∈ (b ∪ {0}) ^ μ := by
  classical
  apply mem_function.intro sep_subset
  intro i hi
  by_cases hb : f ‘ i ∈ b
  · refine ⟨f ‘ i, kpair_mem_truncatedFunction.mpr ⟨hi, mem_union_iff.mpr (Or.inl hb), Or.inl ⟨hb, rfl⟩⟩, ?_⟩
    intro y hy
    exact ((kpair_mem_truncatedFunction.mp hy).2.2).elim (fun h ↦ h.2) (fun h ↦ (h.1 hb).elim)
  · refine ⟨0, kpair_mem_truncatedFunction.mpr ⟨hi, by simp, Or.inr ⟨hb, rfl⟩⟩, ?_⟩
    intro y hy
    exact ((kpair_mem_truncatedFunction.mp hy).2.2).elim (fun h ↦ (hb h.1).elim) (fun h ↦ h.2)

theorem truncatedFunction_value_of_mem {f b μ i : V} (hi : i ∈ μ) (hb : f ‘ i ∈ b) :
    (truncatedFunction f b μ) ‘ i = f ‘ i :=
  value_eq_of_kpair_mem (truncatedFunction_mem _ _ _)
    (kpair_mem_truncatedFunction.mpr ⟨hi, mem_union_iff.mpr (Or.inl hb), Or.inl ⟨hb, rfl⟩⟩)

theorem function_ne_has_different_value {f g X Y : V} (hf : f ∈ Y ^ X) (hg : g ∈ Y ^ X)
    (hne : f ≠ g) : ∃ x ∈ X, f ‘ x ≠ g ‘ x := by
  by_contra hh
  push_neg at hh
  apply hne
  apply function_ext hf hg
  intro x hx y _ hxy
  obtain ⟨z, _, hxz⟩ := exists_of_mem_function hg x hx
  have he : z = y := (value_eq_of_kpair_mem hg hxz).symm.trans ((hh x hx).symm.trans (value_eq_of_kpair_mem hf hxy))
  exact he ▸ hxz

theorem injective_function_value_eq {e A B x y : V} (he : e ∈ B ^ A) (hinj : Injective e)
    (hx : x ∈ A) (hy : y ∈ A) (hv : e ‘ x = e ‘ y) : x = y := by
  obtain ⟨a, ha, _⟩ := exists_unique_of_mem_function he x hx
  obtain ⟨b, hb, _⟩ := exists_unique_of_mem_function he y hy
  have hab := (value_eq_of_kpair_mem he ha).symm.trans (hv.trans (value_eq_of_kpair_mem he hb))
  subst b
  exact hinj x y a ha hb

/-- Two values in κ are eventually captured simultaneously by a cofinal increasing sequence. -/
theorem IsCofinalFunction.eventually_contains_pair {c μ κ x y : V}
    (hc : IsCofinalFunction c μ κ) (hμ : IsOrdinal μ) (hκ : IsOrdinal κ)
    (hx : x ∈ κ) (hy : y ∈ κ) :
    ∃ β ∈ μ, ∀ i ∈ μ, β ∈ i → x ∈ c ‘ i ∧ y ∈ c ‘ i := by
  have hget (z : V) (hz : z ∈ κ) : ∃ j ∈ μ, z ∈ c ‘ j := by
    obtain ⟨a, ha, hza⟩ := mem_sUnion_iff.mp (hc.2.2.symm ▸ hz)
    obtain ⟨j, hja⟩ := mem_range_iff.mp ha
    exact ⟨j, (mem_of_mem_functions hc.1.1 hja).1, (value_eq_of_kpair_mem hc.1.1 hja).symm ▸ hza⟩
  obtain ⟨j, hj, hxj⟩ := hget x hx
  obtain ⟨k, hk, hyk⟩ := hget y hy
  letI := hμ.of_mem hj
  letI := hμ.of_mem hk
  obtain ⟨β, hβ, hjβ, hkβ⟩ : ∃ β ∈ μ, j ⊆ β ∧ k ⊆ β := by
    rcases IsOrdinal.subset_or_supset j k with h | h
    · exact ⟨k, hk, h, subset_refl _⟩
    · exact ⟨j, hj, subset_refl _, h⟩
  refine ⟨β, hβ, fun i hi hβi ↦ ?_⟩
  have hji (a : V) (ha : a ∈ μ) (hab : a ⊆ β) : a ∈ i := by
    letI := hμ.of_mem ha
    letI := hμ.of_mem hβ
    rcases IsOrdinal.subset_iff.mp hab with he | hm
    · exact he.symm ▸ hβi
    · exact (hμ.of_mem hi).transitive β hβi a hm
  have hci := hκ.of_mem (range_subset_of_mem_function hc.1.1 _ (value_mem_range hc.1.1 hi))
  exact ⟨hci.transitive _ (hc.1.2 j hj i hi (hji j hj hjβ)) _ hxj,
    hci.transitive _ (hc.1.2 k hk i hi (hji k hk hkβ)) _ hyk⟩

theorem truncation_codes_almostDisjoint {f g a b c E μ κ : V}
    (hμ : IsOrdinal μ) (hκ : IsOrdinal κ) (hc : IsCofinalFunction c μ κ)
    (hf : f ∈ κ ^ μ) (hg : g ∈ κ ^ μ) (hne : f ≠ g)
    (ha : a ∈ κ ^ μ) (hb : b ∈ κ ^ μ)
    (hE : ∀ i ∈ μ, E ‘ i ∈ κ ^ ((c ‘ i ∪ {0}) ^ μ) ∧ Injective (E ‘ i))
    (hav : ∀ i ∈ μ, a ‘ i = (E ‘ i) ‘ (truncatedFunction f (c ‘ i) μ))
    (hbv : ∀ i ∈ μ, b ‘ i = (E ‘ i) ‘ (truncatedFunction g (c ‘ i) μ)) :
    AreAlmostDisjointOn a b μ := by
  obtain ⟨x, hx, hdiff⟩ := function_ne_has_different_value hf hg hne
  obtain ⟨β, hβ, hcap⟩ := hc.eventually_contains_pair hμ hκ
    (range_subset_of_mem_function hf _ (value_mem_range hf hx))
    (range_subset_of_mem_function hg _ (value_mem_range hg hx))
  refine ⟨hμ, mem_function_range_of_mem_function ha, mem_function_range_of_mem_function hb, β, hβ, ?_⟩
  intro i hi hβi he
  rw [hav i hi, hbv i hi] at he
  have ht := injective_function_value_eq (hE i hi).1 (hE i hi).2
    (truncatedFunction_mem f (c ‘ i) μ) (truncatedFunction_mem g (c ‘ i) μ) he
  have hv := congrArg (fun t : V ↦ t ‘ x) ht
  change (truncatedFunction f (c ‘ i) μ) ‘ x = (truncatedFunction g (c ‘ i) μ) ‘ x at hv
  rw [truncatedFunction_value_of_mem hx (hcap i hi hβi).1,
    truncatedFunction_value_of_mem hx (hcap i hi hβi).2] at hv
  exact hdiff hv

end LO.FirstOrder.SetTheory
