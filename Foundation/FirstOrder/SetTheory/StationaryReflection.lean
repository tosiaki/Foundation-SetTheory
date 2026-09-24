module

public import Foundation.FirstOrder.SetTheory.MahloOperation

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭] [V ⊧ₘ* 𝗭𝗙]

/-- Almost every point of B is an uncountable-cofinality reflection point
of A. Stationarity of both arguments is part of the relation. -/
def StationaryReflects (A B κ : V) : Prop :=
  IsStationaryInOrdinal A κ ∧ IsStationaryInOrdinal B κ ∧
    B \ mahloOperation A κ ∈ nonstationaryIdeal κ

instance StationaryReflects.definable : ℒₛₑₜ-relation₃[V] StationaryReflects := by
  unfold StationaryReflects
  definability

noncomputable def uncountableCofinalityPoints (κ : V) : V :=
  sep κ (fun β ↦ IsLimitOrdinal β ∧ (ω : V) ∈ cofinality β) (by definability)

@[simp] theorem mem_uncountableCofinalityPoints {β κ : V} :
    β ∈ uncountableCofinalityPoints κ ↔ β ∈ κ ∧ IsLimitOrdinal β ∧ (ω : V) ∈ cofinality β :=
  mem_sep_iff

/-- Reflection of reflection implies reflection, pointwise. -/
theorem mahloOperation_iterate_subset (A κ : V) :
    mahloOperation (mahloOperation A κ) κ ⊆ mahloOperation A κ := by
  intro β hβ
  obtain ⟨hβκ, hl, hω, hs⟩ := mem_mahloOperation.mp hβ
  refine mem_mahloOperation.mpr ⟨hβκ, hl, hω, hl.1,
    (fun x hx ↦ (mem_inter_iff.mp hx).2), ?_⟩
  intro D hD
  obtain ⟨γ, hγ⟩ := hs.2.2 _ (hD.2.limitPoints_club_of_cofinality hl hω)
  obtain ⟨hγMβ, hγL⟩ := mem_inter_iff.mp hγ
  obtain ⟨hγM, hγβ⟩ := mem_inter_iff.mp hγMβ
  have hγStat := (mem_mahloOperation.mp hγM).2.2.2
  have hInitial := hD.1.club_initial_segment hγβ (mem_ordinalLimitPoints.mp hγL).2
  obtain ⟨x, hx⟩ := hγStat.2.2 _ hInitial
  obtain ⟨hxAγ, hxDγ⟩ := mem_inter_iff.mp hx
  exact ⟨x, mem_inter_iff.mpr ⟨mem_inter_iff.mpr
    ⟨(mem_inter_iff.mp hxAγ).1, hl.1.transitive γ hγβ x (mem_inter_iff.mp hxAγ).2⟩,
    (mem_inter_iff.mp hxDγ).1⟩⟩

/-- The Mahlo operation preserves inclusion modulo the nonstationary ideal. -/
theorem mahloOperation_almost_mono {A B κ : V}
    (hκ : IsLimitOrdinal κ) (hω : (ω : V) ∈ cofinality κ)
    (hAB : A \ B ∈ nonstationaryIdeal κ) :
    mahloOperation A κ \ mahloOperation B κ ∈ nonstationaryIdeal κ :=
  (nonstationaryIdeal_isIdeal_of_cofinality hκ hω).downward _
    (mahloOperation_nonstationary hκ hω hAB) _ (mahloOperation_difference_subset A B κ)

theorem StationaryReflects.club_witness {A B κ : V} (h : StationaryReflects A B κ) :
    ∃ C, IsClubInOrdinal C κ ∧ ∀ β ∈ B ∩ C,
      IsLimitOrdinal β ∧ (ω : V) ∈ cofinality β ∧ IsStationaryInOrdinal (A ∩ β) β := by
  obtain ⟨_, C, hC, hd⟩ := mem_nonstationaryIdeal_iff.mp h.2.2
  refine ⟨C, hC, fun β hβ ↦ ?_⟩
  obtain ⟨hβB, hβC⟩ := mem_inter_iff.mp hβ
  have hβM : β ∈ mahloOperation A κ := by
    by_contra hn
    exact not_mem_empty (hd ▸ mem_inter_iff.mpr ⟨hβC, mem_sdiff_iff.mpr ⟨hβB, hn⟩⟩)
  exact (mem_mahloOperation.mp hβM).2

theorem stationaryReflects_of_club {A B C κ : V}
    (hA : IsStationaryInOrdinal A κ) (hB : IsStationaryInOrdinal B κ)
    (hC : IsClubInOrdinal C κ)
    (hLocal : ∀ β ∈ B ∩ C, IsLimitOrdinal β ∧ (ω : V) ∈ cofinality β ∧
      IsStationaryInOrdinal (A ∩ β) β) : StationaryReflects A B κ := by
  refine ⟨hA, hB, mem_nonstationaryIdeal_iff.mpr
    ⟨fun x hx ↦ hB.2.1 x (mem_sdiff_iff.mp hx).1, C, hC, ?_⟩⟩
  apply mem_ext
  intro β
  simp only [not_mem_empty, iff_false]
  intro hβ
  obtain ⟨hc, hb⟩ := mem_inter_iff.mp hβ
  obtain ⟨hb, hn⟩ := mem_sdiff_iff.mp hb
  exact hn (mem_mahloOperation.mpr ⟨hB.2.1 β hb, hLocal β (mem_inter_iff.mpr ⟨hb, hc⟩)⟩)

theorem StationaryReflects.target_concentrated {A B κ : V}
    (h : StationaryReflects A B κ) (hκ : IsCardinal κ) (hr : IsRegular κ)
    (hω : (ω : V) ∈ κ) : B \ uncountableCofinalityPoints κ ∈ nonstationaryIdeal κ := by
  apply (nonstationaryIdeal_isIdeal hκ hr hω).downward _ h.2.2
  intro β hβ
  obtain ⟨hb, hn⟩ := mem_sdiff_iff.mp hβ
  refine mem_sdiff_iff.mpr ⟨hb, fun hm ↦ ?_⟩
  obtain ⟨hβκ, hl, hcf, _⟩ := mem_mahloOperation.mp hm
  exact hn (mem_uncountableCofinalityPoints.mpr ⟨hβκ, hl, hcf⟩)

/-- The target must be stationary: a stationary set may have empty trace. -/
theorem stationaryReflects_mahlo {A κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hA : IsStationaryInOrdinal A κ) (hM : IsStationaryInOrdinal (mahloOperation A κ) κ) :
    StationaryReflects A (mahloOperation A κ) κ := by
  refine ⟨hA, hM, ?_⟩
  have he : mahloOperation A κ \ mahloOperation A κ = ∅ := by
    ext x
    simp only [mem_sdiff_iff, not_mem_empty]
    tauto
  rw [he]
  exact (nonstationaryIdeal_isIdeal hκ hr hω).empty_mem

theorem StationaryReflects.trans {A B C κ : V}
    (hAB : StationaryReflects A B κ) (hBC : StationaryReflects B C κ)
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ) :
    StationaryReflects A C κ := by
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset hκ (hκ.1.transitive _ hω)
  have hcf : (ω : V) ∈ cofinality κ := hr.symm ▸ hω
  have hI := nonstationaryIdeal_isIdeal hκ hr hω
  have hM := mahloOperation_almost_mono hl hcf hAB.2.2
  have hMA : mahloOperation B κ \ mahloOperation A κ ∈ nonstationaryIdeal κ := by
    apply hI.downward _ hM
    intro x hx
    obtain ⟨hxB, hn⟩ := mem_sdiff_iff.mp hx
    exact mem_sdiff_iff.mpr ⟨hxB, fun hh ↦ hn (mahloOperation_iterate_subset A κ x hh)⟩
  refine ⟨hAB.1, hBC.2.1, hI.downward _ (hI.union_mem _ hBC.2.2 _ hMA) _ ?_⟩
  intro x hx
  obtain ⟨hxC, hn⟩ := mem_sdiff_iff.mp hx
  by_cases hb : x ∈ mahloOperation B κ
  · exact mem_union_iff.mpr (Or.inr (mem_sdiff_iff.mpr ⟨hb, hn⟩))
  · exact mem_union_iff.mpr (Or.inl (mem_sdiff_iff.mpr ⟨hxC, hb⟩))

theorem IsStationaryInOrdinal.of_almost_subset {A B κ : V}
    (hA : IsStationaryInOrdinal A κ) (hB : B ⊆ κ)
    (hAB : A \ B ∈ nonstationaryIdeal κ)
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ) :
    IsStationaryInOrdinal B κ := by
  apply (hA.sdiff_nonstationary hAB hκ hr hω).mono ?_ hB
  intro x hx
  obtain ⟨hxA, hn⟩ := mem_sdiff_iff.mp hx
  by_contra hxB
  exact hn (mem_sdiff_iff.mpr ⟨hxA, hxB⟩)

/-- Both arguments may be replaced by representatives of their
nonstationary-equivalence classes. Stationarity of the new representatives
is a consequence, not an additional hypothesis. -/
theorem StationaryReflects.congr {A B A' B' κ : V}
    (h : StationaryReflects A B κ) (hκ : IsCardinal κ) (hr : IsRegular κ)
    (hω : (ω : V) ∈ κ) (hA' : A' ⊆ κ) (hB' : B' ⊆ κ)
    (heA : (A \ A') ∪ (A' \ A) ∈ nonstationaryIdeal κ)
    (heB : (B \ B') ∪ (B' \ B) ∈ nonstationaryIdeal κ) :
    StationaryReflects A' B' κ := by
  have hI := nonstationaryIdeal_isIdeal hκ hr hω
  have ha := hI.downward _ heA (A \ A') (fun x hx ↦ mem_union_iff.mpr (Or.inl hx))
  have hb := hI.downward _ heB (B \ B') (fun x hx ↦ mem_union_iff.mpr (Or.inl hx))
  have hb' := hI.downward _ heB (B' \ B) (fun x hx ↦ mem_union_iff.mpr (Or.inr hx))
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset hκ (hκ.1.transitive _ hω)
  have hcf : (ω : V) ∈ cofinality κ := hr.symm ▸ hω
  have hm := mahloOperation_almost_mono hl hcf ha
  refine ⟨h.1.of_almost_subset hA' ha hκ hr hω,
    h.2.1.of_almost_subset hB' hb hκ hr hω,
    hI.downward _ (hI.union_mem _ hb' _ (hI.union_mem _ h.2.2 _ hm)) _ ?_⟩
  intro x hx
  obtain ⟨hxB', hn⟩ := mem_sdiff_iff.mp hx
  by_cases hxB : x ∈ B
  · by_cases hxM : x ∈ mahloOperation A κ
    · exact mem_union_iff.mpr (Or.inr (mem_union_iff.mpr
        (Or.inr (mem_sdiff_iff.mpr ⟨hxM, hn⟩))))
    · exact mem_union_iff.mpr (Or.inr (mem_union_iff.mpr
        (Or.inl (mem_sdiff_iff.mpr ⟨hxB, hxM⟩))))
  · exact mem_union_iff.mpr (Or.inl (mem_sdiff_iff.mpr ⟨hxB', hxB⟩))

theorem stationaryReflects_congr_iff {A B A' B' κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hA : A ⊆ κ) (hB : B ⊆ κ) (hA' : A' ⊆ κ) (hB' : B' ⊆ κ)
    (heA : (A \ A') ∪ (A' \ A) ∈ nonstationaryIdeal κ)
    (heB : (B \ B') ∪ (B' \ B) ∈ nonstationaryIdeal κ) :
    StationaryReflects A B κ ↔ StationaryReflects A' B' κ := by
  have hI := nonstationaryIdeal_isIdeal hκ hr hω
  have hs {X Y : V} (he : (X \ Y) ∪ (Y \ X) ∈ nonstationaryIdeal κ) :
      (Y \ X) ∪ (X \ Y) ∈ nonstationaryIdeal κ :=
    hI.union_mem _ (hI.downward _ he _ (fun x hx ↦ mem_union_iff.mpr (Or.inr hx)))
      _ (hI.downward _ he _ (fun x hx ↦ mem_union_iff.mpr (Or.inl hx)))
  exact ⟨fun h ↦ h.congr hκ hr hω hA' hB' heA heB,
    fun h ↦ h.congr hκ hr hω hA hB (hs heA) (hs heB)⟩

end LO.FirstOrder.SetTheory
