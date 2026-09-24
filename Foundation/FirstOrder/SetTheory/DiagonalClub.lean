module

public import Foundation.FirstOrder.SetTheory.DiagonalIntersection

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Removing a bounded initial part does not change a nonzero ordinal limit point. -/
theorem IsOrdinalLimitPoint.of_eventually_subset {A B δ i : V}
    (h : IsOrdinalLimitPoint A δ) (hi : i ∈ δ)
    (hAB : ∀ y ∈ A, y ∈ δ → i ∈ y → y ∈ B) : IsOrdinalLimitPoint B δ := by
  refine ⟨h.1, h.2.1, subset_antisymm ?_ ?_⟩
  · intro z hz
    obtain ⟨y, hy, hzy⟩ := mem_sUnion_iff.mp hz
    exact h.1.transitive y (mem_inter_iff.mp hy).2 z hzy
  · intro z hz
    have hw (t : V) (ht : t ∈ δ) : ∃ y ∈ A, y ∈ δ ∧ t ∈ y := by
      obtain ⟨y, hy, hty⟩ := mem_sUnion_iff.mp (h.2.2.symm ▸ ht)
      exact ⟨y, (mem_inter_iff.mp hy).1, (mem_inter_iff.mp hy).2, hty⟩
    letI := h.1.of_mem hi
    letI := h.1.of_mem hz
    rcases IsOrdinal.subset_or_supset (α := i) (β := z) with hs | hs
    · obtain ⟨y, hy, hyδ, hzy⟩ := hw z hz
      have hiy : i ∈ y := by
        rcases IsOrdinal.subset_iff.mp hs with he | hm
        · exact he.symm ▸ hzy
        · exact (h.1.of_mem hyδ).transitive z hzy i hm
      exact mem_sUnion_iff.mpr ⟨y, mem_inter_iff.mpr ⟨hAB y hy hyδ hiy, hyδ⟩, hzy⟩
    · obtain ⟨y, hy, hyδ, hiy⟩ := hw i hi
      have hzy : z ∈ y := by
        rcases IsOrdinal.subset_iff.mp hs with he | hm
        · exact he.symm ▸ hiy
        · exact (h.1.of_mem hyδ).transitive i hiy z hm
      exact mem_sUnion_iff.mpr ⟨y, mem_inter_iff.mpr ⟨hAB y hy hyδ hiy, hyδ⟩, hzy⟩

theorem diagonalIntersection_closed {D α : V} (hα : IsOrdinal α)
    (hD : ∀ i ∈ α, IsClosedInOrdinal (D ‘ i) α) :
    IsClosedInOrdinal (diagonalIntersection D α) α := by
  refine ⟨hα, fun x hx ↦ (mem_diagonalIntersection.mp hx).1, ?_⟩
  intro δ hδ hlim
  refine mem_diagonalIntersection.mpr ⟨hδ, fun i hi ↦ ?_⟩
  exact (hD i (hα.transitive δ hδ i hi)).2.2 δ hδ
    (hlim.of_eventually_subset hi (fun y hy _ hiy ↦ (mem_diagonalIntersection.mp hy).2 i hiy))

variable [V ⊧ₘ* 𝗭𝗙]

theorem cumulativeIntersection_club {D κ i : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hD : ∀ j ∈ κ, IsClubInOrdinal (D ‘ j) κ) (hi : i ∈ κ) :
    IsClubInOrdinal (cumulativeIntersection D κ i) κ := by
  have hsi := (isLimitOrdinal_of_isCardinal_of_ω_subset hκ (hκ.1.transitive _ hω)).succ_mem hi
  obtain ⟨e, he, heSpec⟩ := graph_exists_mem_function_of_definableFunction (succ i) (℘ κ)
    (fun j ↦ D ‘ j) (by definability)
    (fun j hj ↦ mem_power_iff.mpr (hD j (hκ.1.transitive _ hsi j hj)).1.2.1)
  have heVal (j : V) (hj : j ∈ succ i) : e ‘ j = D ‘ j :=
    value_eq_of_kpair_mem he ((heSpec j hj _).mpr rfl)
  have hClub := club_indexed_intersection hκ hreg hω hsi he (fun j hj ↦
    (heVal j hj).symm ▸ hD j (hκ.1.transitive _ hsi j hj))
  have hEq : intersectionWithin κ (range e) = cumulativeIntersection D κ i := by
    apply mem_ext
    intro x
    constructor
    · intro hx
      obtain ⟨hx, hall⟩ := mem_intersectionWithin.mp hx
      exact mem_cumulativeIntersection.mpr ⟨hx, fun j hj ↦
        heVal j hj ▸ hall _ (value_mem_range he hj)⟩
    · intro hx
      obtain ⟨hx, hall⟩ := mem_cumulativeIntersection.mp hx
      refine mem_intersectionWithin.mpr ⟨hx, fun C hC ↦ ?_⟩
      obtain ⟨j, hjC⟩ := mem_range_iff.mp hC
      have hj := (mem_of_mem_functions he hjC).1
      exact ((heVal j hj).symm.trans (value_eq_of_kpair_mem he hjC)) ▸ hall j hj
  exact hEq ▸ hClub

noncomputable def diagonalClubStep (D κ x : V) : V :=
  nextClubPoint (cumulativeIntersection D κ x) x

instance diagonalClubStep.definable : ℒₛₑₜ-function₃[V] diagonalClubStep := by
  unfold diagonalClubStep
  definability

theorem diagonalIntersection_club_above {D κ x : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hD : ∀ i ∈ κ, IsClubInOrdinal (D ‘ i) κ) (hx : x ∈ κ) :
    ∃ δ ∈ diagonalIntersection D κ, x ∈ δ := by
  have hStep (y : V) (hy : y ∈ κ) := (cumulativeIntersection_club hκ hreg hω hD hy).2.next_spec hy
  have hStepκ (y : V) (hy : y ∈ κ) : diagonalClubStep D κ y ∈ κ :=
    (mem_cumulativeIntersection.mp (hStep y hy).1).1
  obtain ⟨f, hf, hf0, hfs⟩ := exists_bounded_omega_iteration (diagonalClubStep D κ)
    (by definability) hx hStepκ
  let δ := ⋃ˢ range f
  have hδκ : δ ∈ κ := hreg.sup_range_mem hκ (hκ.1.transitive _ hω) hω hf
  have hδord := hκ.1.of_mem hδκ
  have hfn (n : V) (hn : n ∈ (ω : V)) : f ‘ n ∈ κ :=
    range_subset_of_mem_function hf _ (value_mem_range hf hn)
  have hGrow (n : V) (hn : n ∈ (ω : V)) : f ‘ n ∈ f ‘ (succ n) :=
    (hfs n hn).symm ▸ (hStep _ (hfn n hn)).2
  have hfδ (n : V) (hn : n ∈ (ω : V)) : f ‘ n ∈ δ :=
    mem_sUnion_iff.mpr ⟨f ‘ (succ n), value_mem_range hf (ω_succ_closed hn), hGrow n hn⟩
  have hxδ : x ∈ δ := hf0 ▸ hfδ 0 zero_mem_ω
  have hδne : δ ≠ 0 := by
    intro he
    have hh : x ∈ (0 : V) := he ▸ hxδ
    simpa [zero_def] using hh
  have hWitness (t : V) (ht : t ∈ δ) : ∃ n ∈ (ω : V), t ∈ f ‘ n := by
    obtain ⟨y, hy, hty⟩ := mem_sUnion_iff.mp ht
    obtain ⟨n, hny⟩ := mem_range_iff.mp hy
    exact ⟨n, (mem_of_mem_functions hf hny).1, (value_eq_of_kpair_mem hf hny).symm ▸ hty⟩
  refine ⟨δ, mem_diagonalIntersection.mpr ⟨hδκ, fun i hi ↦ ?_⟩, hxδ⟩
  apply (hD i (hκ.1.transitive δ hδκ i hi)).1.2.2 δ hδκ
  refine ⟨hδord, hδne, subset_antisymm ?_ ?_⟩
  · intro z hz
    obtain ⟨y, hy, hzy⟩ := mem_sUnion_iff.mp hz
    exact hδord.transitive y (mem_inter_iff.mp hy).2 z hzy
  · intro z hz
    have hw (t : V) (ht : t ∈ δ) (hit : i ⊆ t) (hzt : z ⊆ t) :
        z ∈ ⋃ˢ ((D ‘ i) ∩ δ) := by
      obtain ⟨n, hn, htn⟩ := hWitness t ht
      have htnord := hκ.1.of_mem (hfn n hn)
      have hin : i ∈ f ‘ n := by
        letI := hδord.of_mem hi
        letI := hδord.of_mem ht
        rcases IsOrdinal.subset_iff.mp hit with he | hm
        · exact he.symm ▸ htn
        · exact htnord.transitive t htn i hm
      have hzn : z ∈ f ‘ n := by
        letI := hδord.of_mem hz
        letI := hδord.of_mem ht
        rcases IsOrdinal.subset_iff.mp hzt with he | hm
        · exact he.symm ▸ htn
        · exact htnord.transitive t htn z hm
      have hMember : f ‘ (succ n) ∈ D ‘ i := by
        rw [hfs n hn]
        exact (mem_cumulativeIntersection.mp (hStep _ (hfn n hn)).1).2 i
          (mem_succ_iff.mpr (Or.inr hin))
      exact mem_sUnion_iff.mpr ⟨f ‘ (succ n), mem_inter_iff.mpr
        ⟨hMember, hfδ _ (ω_succ_closed hn)⟩,
        (hκ.1.of_mem (hfn _ (ω_succ_closed hn))).transitive _ (hGrow n hn) z hzn⟩
    letI := hδord.of_mem hi
    letI := hδord.of_mem hz
    rcases IsOrdinal.subset_or_supset (α := i) (β := z) with hs | hs
    · exact hw z hz hs (subset_refl z)
    · exact hw i hi (subset_refl i) hs

/-- Normality of the club family: diagonal intersections of κ clubs are club, in ZF. -/
theorem diagonalIntersection_club {D κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hD : ∀ i ∈ κ, IsClubInOrdinal (D ‘ i) κ) :
    IsClubInOrdinal (diagonalIntersection D κ) κ := by
  have hClosed := diagonalIntersection_closed hκ.1 (fun i hi ↦ (hD i hi).1)
  refine ⟨hClosed, hκ.1, hClosed.2.1, subset_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨δ, hδ, hxδ⟩ := mem_sUnion_iff.mp hx
    exact hκ.1.transitive δ (hClosed.2.1 δ hδ) x hxδ
  · intro x hx
    obtain ⟨δ, hδ, hxδ⟩ := diagonalIntersection_club_above hκ hreg hω hD hx
    exact mem_sUnion_iff.mpr ⟨δ, hδ, hxδ⟩

end LO.FirstOrder.SetTheory
