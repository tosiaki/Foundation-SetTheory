module

public import Foundation.FirstOrder.SetTheory.ClubIntersectionHelpers

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A common point above any prescribed bound, with all selections canonical. -/
theorem club_indexed_intersection_above {D α κ x : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) (hα : α ∈ κ)
    (hD : D ∈ (℘ κ) ^ α) (hClubs : ∀ i ∈ α, IsClubInOrdinal (D ‘ i) κ) (hx : x ∈ κ) :
    ∃ δ ∈ intersectionWithin κ (range D), x ∈ δ := by
  have hStep (y : V) (hy : y ∈ κ) := clubFamilyStep_spec hκ hreg (hκ.1.transitive _ hω)
    hα hy (fun i hi ↦ (hClubs i hi).2)
  obtain ⟨f, hf, hf0, hfs⟩ := exists_bounded_omega_iteration (clubFamilyStep D α κ)
    (by
      exact Language.DefinableFunction₄.comp (F := clubFamilyStep)
        (by definability) (by definability) (by definability) (by definability)) hx
    (fun y hy ↦ (hStep y hy).1)
  let δ := ⋃ˢ range f
  have hδκ : δ ∈ κ := hreg.sup_range_mem hκ (hκ.1.transitive _ hω) hω hf
  have hδord := hκ.1.of_mem hδκ
  have hfn (n : V) (hn : n ∈ (ω : V)) : f ‘ n ∈ κ :=
    range_subset_of_mem_function hf _ (value_mem_range hf hn)
  have hGrow (n : V) (hn : n ∈ (ω : V)) : f ‘ n ∈ f ‘ (succ n) :=
    (hfs n hn).symm ▸ (hStep _ (hfn n hn)).2.1
  have hfδ (n : V) (hn : n ∈ (ω : V)) : f ‘ n ∈ δ :=
    mem_sUnion_iff.mpr ⟨f ‘ (succ n), value_mem_range hf (ω_succ_closed hn), hGrow n hn⟩
  have hxδ : x ∈ δ := hf0 ▸ hfδ 0 zero_mem_ω
  have hδne : δ ≠ 0 := by
    intro he
    have hh : x ∈ (0 : V) := he ▸ hxδ
    simpa [zero_def] using hh
  have hIn (i : V) (hi : i ∈ α) : δ ∈ D ‘ i := by
    apply (hClubs i hi).1.2.2 δ hδκ
    refine ⟨hδord, hδne, subset_antisymm ?_ ?_⟩
    · intro z hz
      obtain ⟨y, hy, hzy⟩ := mem_sUnion_iff.mp hz
      exact hδord.transitive y (mem_inter_iff.mp hy).2 z hzy
    · intro z hz
      obtain ⟨y, hy, hzy⟩ := mem_sUnion_iff.mp hz
      obtain ⟨n, hny⟩ := mem_range_iff.mp hy
      have hn := (mem_of_mem_functions hf hny).1
      have he := value_eq_of_kpair_mem hf hny
      rw [← he] at hzy
      have hc := (hClubs i hi).2.next_spec (hfn n hn)
      have hcNext : nextClubPoint (D ‘ i) (f ‘ n) ∈ f ‘ (succ n) :=
        (hfs n hn).symm ▸ (hStep _ (hfn n hn)).2.2 i hi
      have hcδ := hδord.transitive _ (hfδ (succ n) (ω_succ_closed hn)) _ hcNext
      exact mem_sUnion_iff.mpr ⟨nextClubPoint (D ‘ i) (f ‘ n), mem_inter_iff.mpr ⟨hc.1, hcδ⟩,
        (hκ.1.of_mem ((hClubs i hi).1.2.1 _ hc.1)).transitive _ hc.2 z hzy⟩
  refine ⟨δ, mem_intersectionWithin.mpr ⟨hδκ, ?_⟩, hxδ⟩
  intro C hC
  obtain ⟨i, hiC⟩ := mem_range_iff.mp hC
  exact value_eq_of_kpair_mem hD hiC ▸ hIn i (mem_of_mem_functions hD hiC).1

theorem club_indexed_intersection {D α κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) (hα : α ∈ κ)
    (hD : D ∈ (℘ κ) ^ α) (hClubs : ∀ i ∈ α, IsClubInOrdinal (D ‘ i) κ) :
    IsClubInOrdinal (intersectionWithin κ (range D)) κ := by
  have hClosed := closedInOrdinal_intersectionWithin hκ.1 (H := range D) (by
    intro C hC
    obtain ⟨i, hiC⟩ := mem_range_iff.mp hC
    exact value_eq_of_kpair_mem hD hiC ▸ (hClubs i (mem_of_mem_functions hD hiC).1).1)
  refine ⟨hClosed, hκ.1, hClosed.2.1, subset_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨δ, hδ, hxδ⟩ := mem_sUnion_iff.mp hx
    exact hκ.1.transitive δ (mem_intersectionWithin.mp hδ).1 x hxδ
  · intro x hx
    obtain ⟨δ, hδ, hxδ⟩ := club_indexed_intersection_above hκ hreg hω hα hD hClubs hx
    exact mem_sUnion_iff.mpr ⟨δ, hδ, hxδ⟩

/-- The set-sized, cardinal-small formulation, including the empty family. All in ZF. -/
theorem club_small_intersection {H κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hH : ∀ C ∈ H, IsClubInOrdinal C κ) (hSmall : H <# κ) :
    IsClubInOrdinal (intersectionWithin κ H) κ := by
  obtain ⟨α, hα, e, he⟩ := exists_small_ordinal_enumeration hκ.1 hSmall
  have hef : e ∈ (℘ κ) ^ α := mem_function_of_mem_function_of_subset he.1
    (fun C hC ↦ mem_power_iff.mpr (hH C hC).1.2.1)
  have hClubs : ∀ i ∈ α, IsClubInOrdinal (e ‘ i) κ := fun i hi ↦
    hH _ (range_subset_of_mem_function he.1 _ (value_mem_range he.1 hi))
  have hh := club_indexed_intersection hκ hreg hω hα hef hClubs
  rw [he.2.2] at hh
  exact hh

end LO.FirstOrder.SetTheory
