module

public import Foundation.FirstOrder.SetTheory.NonstationaryDiagonal

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

theorem diagonalUnion_upper_mod_nonstationary {D κ i : V}
    (hκ : IsCardinal κ) (hω : (ω : V) ∈ κ) (hi : i ∈ κ) (hD : D ‘ i ⊆ κ) :
    (D ‘ i) \ diagonalUnion D κ ∈ nonstationaryIdeal κ := by
  apply bounded_nonstationary hκ hω hi
  intro x hx
  obtain ⟨hxD, hn⟩ := mem_sdiff_iff.mp hx
  letI := hκ.1.of_mem hi
  letI := hκ.1.of_mem (hD x hxD)
  rcases IsOrdinal.mem_trichotomy (α := i) (β := x) with hh | hh | hh
  · exact (hn (mem_diagonalUnion.mpr ⟨hD x hxD, i, hh, hxD⟩)).elim
  · exact mem_succ_iff.mpr (Or.inl hh.symm)
  · exact mem_succ_iff.mpr (Or.inr hh)

theorem diagonalIntersection_lower_mod_nonstationary {D κ i : V}
    (hκ : IsCardinal κ) (hω : (ω : V) ∈ κ) (hi : i ∈ κ) :
    diagonalIntersection D κ \ (D ‘ i) ∈ nonstationaryIdeal κ := by
  apply bounded_nonstationary hκ hω hi
  intro x hx
  obtain ⟨hxD, hn⟩ := mem_sdiff_iff.mp hx
  obtain ⟨hxκ, hall⟩ := mem_diagonalIntersection.mp hxD
  letI := hκ.1.of_mem hi
  letI := hκ.1.of_mem hxκ
  rcases IsOrdinal.mem_trichotomy (α := i) (β := x) with hh | hh | hh
  · exact (hn (hall i hh)).elim
  · exact mem_succ_iff.mpr (Or.inl hh.symm)
  · exact mem_succ_iff.mpr (Or.inr hh)

theorem diagonalUnion_least_mod_nonstationary (hAC : HasChoice V) {D κ B : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hD : ∀ i ∈ κ, (D ‘ i) \ B ∈ nonstationaryIdeal κ) :
    diagonalUnion D κ \ B ∈ nonstationaryIdeal κ := by
  obtain ⟨e, he, hSpec⟩ := graph_exists_mem_function_of_definableFunction κ (℘ κ)
    (fun i ↦ (D ‘ i) \ B) (by definability)
    (fun i hi ↦ mem_power_iff.mpr (mem_nonstationaryIdeal.mp (hD i hi)).1)
  have hv (i : V) (hi : i ∈ κ) : e ‘ i = (D ‘ i) \ B :=
    value_eq_of_kpair_mem he ((hSpec i hi _).mpr rfl)
  have hNS := diagonalUnion_nonstationary hAC hκ hreg hω (fun i hi ↦ (hv i hi).symm ▸ hD i hi)
  apply (nonstationaryIdeal_isIdeal hκ hreg hω).downward _ hNS
  intro x hx
  obtain ⟨hxD, hn⟩ := mem_sdiff_iff.mp hx
  obtain ⟨hxκ, i, hi, hxi⟩ := mem_diagonalUnion.mp hxD
  exact mem_diagonalUnion.mpr ⟨hxκ, i, hi, (hv i (hκ.1.transitive x hxκ i hi)).symm ▸
    mem_sdiff_iff.mpr ⟨hxi, hn⟩⟩

theorem diagonalIntersection_greatest_mod_nonstationary (hAC : HasChoice V) {D κ B : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) (hB : B ⊆ κ)
    (hD : ∀ i ∈ κ, B \ (D ‘ i) ∈ nonstationaryIdeal κ) :
    B \ diagonalIntersection D κ ∈ nonstationaryIdeal κ := by
  obtain ⟨e, he, hSpec⟩ := graph_exists_mem_function_of_definableFunction κ (℘ κ)
    (fun i ↦ B \ (D ‘ i)) (by definability)
    (fun _ _ ↦ mem_power_iff.mpr (fun x hx ↦ hB x (mem_sdiff_iff.mp hx).1))
  have hv (i : V) (hi : i ∈ κ) : e ‘ i = B \ (D ‘ i) :=
    value_eq_of_kpair_mem he ((hSpec i hi _).mpr rfl)
  have hNS := diagonalUnion_nonstationary hAC hκ hreg hω (fun i hi ↦ (hv i hi).symm ▸ hD i hi)
  apply (nonstationaryIdeal_isIdeal hκ hreg hω).downward _ hNS
  intro x hx
  obtain ⟨hxB, hn⟩ := mem_sdiff_iff.mp hx
  have hex : ∃ i ∈ x, x ∉ D ‘ i := by
    by_contra h
    push_neg at h
    exact hn (mem_diagonalIntersection.mpr ⟨hB x hxB, h⟩)
  obtain ⟨i, hi, hxi⟩ := hex
  exact mem_diagonalUnion.mpr ⟨hB x hxB, i, hi, (hv i (hκ.1.transitive x (hB x hxB) i hi)).symm ▸
    mem_sdiff_iff.mpr ⟨hxB, hxi⟩⟩

end LO.FirstOrder.SetTheory
