module

public import Foundation.FirstOrder.SetTheory.StationaryBasics

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- Points of S below κ at which the initial segment of S is nonstationary. -/
noncomputable def nonreflectionPoints (S κ : V) : V :=
  sep κ (fun α ↦ α ∈ S ∧ ¬ IsStationaryInOrdinal (S ∩ α) α) (by definability)

@[simp] theorem mem_nonreflectionPoints {S κ α : V} :
    α ∈ nonreflectionPoints S κ ↔ α ∈ κ ∧ α ∈ S ∧ ¬ IsStationaryInOrdinal (S ∩ α) α := mem_sep_iff

instance nonreflectionPoints.definable : ℒₛₑₜ-function₂[V] nonreflectionPoints := by
  have hd : ℒₛₑₜ-relation₃[V] (fun A S κ ↦ ∀ α, α ∈ A ↔
      α ∈ κ ∧ α ∈ S ∧ ¬ IsStationaryInOrdinal (S ∩ α) α) := by definability
  apply hd.of_iff
  intro v
  change v 0 = nonreflectionPoints (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_nonreflectionPoints]

/-- A closed set restricted to one of its limit points is club there. -/
theorem IsClosedInOrdinal.club_initial_segment {C κ α : V}
    (hC : IsClosedInOrdinal C κ) (hακ : α ∈ κ) (hα : IsOrdinalLimitPoint C α) :
    IsClubInOrdinal (C ∩ α) α := by
  have hSub : C ∩ α ⊆ α := fun x hx ↦ (mem_inter_iff.mp hx).2
  refine ⟨⟨hα.1, hSub, ?_⟩, hα.1, hSub, hα.2.2⟩
  intro β hβα hβ
  exact mem_inter_iff.mpr ⟨hC.2.2 β (hC.1.transitive α hακ β hβα)
    (hβ.mono (fun x hx ↦ (mem_inter_iff.mp hx).1)), hβα⟩

variable [V ⊧ₘ* 𝗭𝗙]

/-- A stationary set of ordinals of self-cofinality has stationarily many
points at which it does not reflect. The argument is entirely in ZF. -/
theorem stationary_self_cofinality_nonreflection {S κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hS : IsStationaryInOrdinal S κ) (hcf : ∀ α ∈ S, cofinality α = α) :
    IsStationaryInOrdinal (nonreflectionPoints S κ) κ := by
  refine ⟨hκ.1, fun α hα ↦ (mem_nonreflectionPoints.mp hα).1, fun C hC ↦ ?_⟩
  -- First shrink C to a club avoiding the exceptional initial segment through ω.
  have hBound := bounded_nonstationary hκ hω hω (subset_refl (succ (ω : V)))
  obtain ⟨_, E, hE, hEtail⟩ := mem_clubFilter.mp (mem_nonstationaryIdeal.mp hBound).2
  let D := C ∩ E
  have hD : IsClubInOrdinal D κ := hC.inter hE hκ hreg hω
  let H := S ∩ ordinalLimitPoints D κ
  have hHne : IsNonempty H := hS.2.2 _ (hD.2.limitPoints_club hκ hreg hω)
  letI := hHne
  let α := ⋂ˢ H
  have hαH : α ∈ H := IsOrdinal.sInter_mem (fun x hx ↦
    hκ.1.of_mem (mem_ordinalLimitPoints.mp (mem_inter_iff.mp hx).2).1)
  have hαS : α ∈ S := (mem_inter_iff.mp hαH).1
  have hακ : α ∈ κ := (mem_ordinalLimitPoints.mp (mem_inter_iff.mp hαH).2).1
  have hαlim : IsOrdinalLimitPoint D α := (mem_ordinalLimitPoints.mp (mem_inter_iff.mp hαH).2).2
  have hαD : α ∈ D := hD.1.2.2 α hακ hαlim
  have hαtail := mem_sdiff_iff.mp (hEtail α (mem_inter_iff.mp hαD).2)
  have hωα : (ω : V) ∈ α := by
    letI := hκ.1.of_mem hακ
    rcases IsOrdinal.mem_trichotomy (α := (ω : V)) (β := α) with hm | he | hm
    · exact hm
    · exact (hαtail.2 (mem_succ_iff.mpr (Or.inl he.symm))).elim
    · exact (hαtail.2 (mem_succ_iff.mpr (Or.inr hm))).elim
  have hαcard : IsCardinal α := hcf α hαS ▸ cofinality_isCardinal_of_isLimitOrdinal hαlim.isLimitOrdinal
  have hαreg : IsRegular α := hcf α hαS
  have hInitial := hD.1.club_initial_segment hακ hαlim
  have hL := hInitial.2.limitPoints_club hαcard hαreg hωα
  have hNo : ¬ IsStationaryInOrdinal (S ∩ α) α := by
    intro hStat
    obtain ⟨β, hβ⟩ := hStat.2.2 _ hL
    obtain ⟨hβSα, hβL⟩ := mem_inter_iff.mp hβ
    obtain ⟨hβS, hβα⟩ := mem_inter_iff.mp hβSα
    have hβlim := (mem_ordinalLimitPoints.mp hβL).2
    have hβH : β ∈ H := mem_inter_iff.mpr ⟨hβS, mem_ordinalLimitPoints.mpr
      ⟨hκ.1.transitive α hακ β hβα, hβlim.mono (fun x hx ↦ (mem_inter_iff.mp hx).1)⟩⟩
    have hLeast : α ⊆ β := sInter_subset_of_mem_of_nonempty hβH
    exact mem_irrefl β (hLeast β hβα)
  exact ⟨α, mem_inter_iff.mpr ⟨mem_nonreflectionPoints.mpr ⟨hακ, hαS, hNo⟩,
    (mem_inter_iff.mp hαD).1⟩⟩

end LO.FirstOrder.SetTheory
