module

public import Foundation.FirstOrder.SetTheory.StationaryReflection
public import Foundation.FirstOrder.SetTheory.StationaryCofinalMatrix
public import Foundation.FirstOrder.SetTheory.WellFoundedClassRelation

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- A descending internal omega sequence is impossible once its club witnesses
have been collected. This part of the argument needs no choice. -/
theorem no_stationaryReflects_descent_with_clubs {S D κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hS : S ∈ (℘ κ) ^ (ω : V)) (hD : D ∈ (℘ κ) ^ (ω : V))
    (hs : ∀ n ∈ (ω : V), IsStationaryInOrdinal (S ‘ n) κ)
    (hd : ∀ n ∈ (ω : V), IsClubInOrdinal (D ‘ n) κ)
    (href : ∀ n ∈ (ω : V), ∀ β ∈ (S ‘ n) ∩ (D ‘ n),
      IsLimitOrdinal β ∧ (ω : V) ∈ cofinality β ∧
        IsStationaryInOrdinal ((S ‘ (succ n)) ∩ β) β) : False := by
  let C := intersectionWithin κ (range D)
  have hC : IsClubInOrdinal C κ := club_indexed_intersection hκ hr hω hω hD hd
  let H := (⋃ˢ range S) ∩ ordinalLimitPoints C κ
  have hHne : IsNonempty H := by
    obtain ⟨β, hβ⟩ := (hs 0 zero_mem_ω).2.2 _ (hC.2.limitPoints_club hκ hr hω)
    exact ⟨β, mem_inter_iff.mpr ⟨mem_sUnion_iff.mpr
      ⟨S ‘ 0, value_mem_range hS zero_mem_ω, (mem_inter_iff.mp hβ).1⟩,
      (mem_inter_iff.mp hβ).2⟩⟩
  letI := hHne
  let β := ⋂ˢ H
  have hβH : β ∈ H := IsOrdinal.sInter_mem (fun x hx ↦
    hκ.1.of_mem (mem_ordinalLimitPoints.mp (mem_inter_iff.mp hx).2).1)
  obtain ⟨hβU, hβL⟩ := mem_inter_iff.mp hβH
  obtain ⟨hβκ, hβlim⟩ := mem_ordinalLimitPoints.mp hβL
  obtain ⟨A, hA, hβA⟩ := mem_sUnion_iff.mp hβU
  obtain ⟨n, hnA⟩ := mem_range_iff.mp hA
  have hn := (mem_of_mem_functions hS hnA).1
  have hβS : β ∈ S ‘ n := (value_eq_of_kpair_mem hS hnA).symm ▸ hβA
  have hβC := hC.1.2.2 β hβκ hβlim
  have hβD := (mem_intersectionWithin.mp hβC).2 _ (value_mem_range hD hn)
  obtain ⟨hl, hcf, hstat⟩ := href n hn β (mem_inter_iff.mpr ⟨hβS, hβD⟩)
  have hInitial := hC.1.club_initial_segment hβκ hβlim
  obtain ⟨γ, hγ⟩ := hstat.2.2 _ (hInitial.2.limitPoints_club_of_cofinality hl hcf)
  obtain ⟨hγSβ, hγL⟩ := mem_inter_iff.mp hγ
  obtain ⟨hγS, hγβ⟩ := mem_inter_iff.mp hγSβ
  have hγH : γ ∈ H := mem_inter_iff.mpr ⟨mem_sUnion_iff.mpr
    ⟨S ‘ (succ n), value_mem_range hS (ω_succ_closed hn), hγS⟩,
    mem_ordinalLimitPoints.mpr ⟨hκ.1.transitive β hβκ γ hγβ,
      (mem_ordinalLimitPoints.mp hγL).2.mono (fun x hx ↦ (mem_inter_iff.mp hx).1)⟩⟩
  have hLeast : β ⊆ γ := sInter_subset_of_mem_of_nonempty hγH
  exact mem_irrefl γ (hLeast γ hγβ)

/-- Choice collects the club witnesses for an internal descending sequence. -/
theorem no_stationaryReflects_descent (hAC : HasChoice V) {S κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hS : S ∈ (℘ κ) ^ (ω : V))
    (hdesc : ∀ n ∈ (ω : V), StationaryReflects (S ‘ (succ n)) (S ‘ n) κ) : False := by
  obtain ⟨D, hD, hd⟩ := hAC.select_definable_relation (ω : V) (℘ κ)
    (fun n C ↦ IsClubInOrdinal C κ ∧ ∀ β ∈ (S ‘ n) ∩ C,
      IsLimitOrdinal β ∧ (ω : V) ∈ cofinality β ∧
        IsStationaryInOrdinal ((S ‘ (succ n)) ∩ β) β) (by definability) (by
      intro n hn
      obtain ⟨C, hC, href⟩ := (hdesc n hn).club_witness
      exact ⟨C, mem_power_iff.mpr hC.1.2.1, hC, href⟩)
  exact no_stationaryReflects_descent_with_clubs hκ hr hω hS hD
    (fun n hn ↦ (hdesc n hn).2.1) (fun n hn ↦ (hd n hn).1) (fun n hn ↦ (hd n hn).2)

/-- Internal well-foundedness on the definable class of stationary subsets.
The relation is set-like since all predecessors are subsets of κ. -/
theorem stationaryReflects_isWellFoundedClassRelation (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ) :
    IsWellFoundedClassRelation (fun A ↦ IsStationaryInOrdinal A κ)
      (fun A B ↦ StationaryReflects A B κ) := by
  constructor
  · intro B _
    refine ⟨sep (℘ κ) (fun A ↦ StationaryReflects A B κ) (by definability), ?_⟩
    intro A
    simp only [mem_sep_iff, relationExtension]
    exact ⟨fun h ↦ ⟨h.2.1, h.2⟩,
      fun h ↦ ⟨mem_power_iff.mpr h.1.2.1, h.2⟩⟩
  · intro X hX hne
    by_contra hmin
    have hnext : ∀ A ∈ X, ∃ B ∈ X, StationaryReflects B A κ := by
      intro A hA
      by_contra hn
      apply hmin
      exact ⟨A, hA, fun B hB hBA ↦ hn ⟨B, hB, hBA⟩⟩
    obtain ⟨q, hq, hrel⟩ := hAC.select_definable_relation X X
      (fun A B ↦ StationaryReflects B A κ) (by definability) hnext
    obtain ⟨A, hA⟩ := hne
    obtain ⟨S, hS, _, hstep⟩ := exists_bounded_omega_iteration (fun A ↦ q ‘ A)
      (by definability) hA (fun B hB ↦ range_subset_of_mem_function hq _ (value_mem_range hq hB))
    have hSX (n : V) (hn : n ∈ (ω : V)) : S ‘ n ∈ X :=
      range_subset_of_mem_function hS _ (value_mem_range hS hn)
    have hSP : S ∈ (℘ κ) ^ (ω : V) := mem_function_of_mem_function_of_subset hS
      (fun B hB ↦ mem_power_iff.mpr (hX B hB).2.1)
    apply no_stationaryReflects_descent hAC hκ hr hω hSP
    intro n hn
    rw [hstep n hn]
    exact hrel _ (hSX n hn)

end LO.FirstOrder.SetTheory
