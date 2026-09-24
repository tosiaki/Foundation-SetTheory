module

public import Foundation.FirstOrder.SetTheory.ClubFilterCompleteness
public import Foundation.FirstOrder.SetTheory.DiagonalClub

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

/-- The dual ideal consists of relative complements of filter members. -/
noncomputable def dualSetIdeal (F X : V) : V :=
  sep (℘ X) (fun A ↦ X \ A ∈ F) (by definability)

@[simp] theorem mem_dualSetIdeal {A F X : V} :
    A ∈ dualSetIdeal F X ↔ A ⊆ X ∧ X \ A ∈ F := by
  simp only [dualSetIdeal, mem_sep_iff, mem_power_iff]

instance dualSetIdeal.definable : ℒₛₑₜ-function₂[V] dualSetIdeal := by
  have hd : ℒₛₑₜ-relation₃[V] (fun I F X ↦ ∀ A, A ∈ I ↔ A ⊆ X ∧ X \ A ∈ F) := by definability
  apply hd.of_iff
  intro v
  change v 0 = dualSetIdeal (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_dualSetIdeal]

theorem IsFilterOn.dual_isIdeal {F X : V} (hF : IsFilterOn F X) :
    IsIdealOn (dualSetIdeal F X) X := by
  constructor
  · exact fun A hA ↦ (mem_dualSetIdeal.mp hA).1
  · apply mem_dualSetIdeal.mpr
    simpa using And.intro (show (∅ : V) ⊆ X by simp) hF.space_mem
  · intro h
    have hh := (mem_dualSetIdeal.mp h).2
    apply hF.empty_not_mem
    have he : X \ X = ∅ := by
      ext x
      simp only [mem_sdiff_iff, not_mem_empty]
      tauto
    exact he ▸ hh
  · intro A hA B hB
    obtain ⟨hA, hAc⟩ := mem_dualSetIdeal.mp hA
    obtain ⟨hB, hBc⟩ := mem_dualSetIdeal.mp hB
    have he : X \ (A ∪ B) = (X \ A) ∩ (X \ B) := by
      ext x
      simp only [mem_sdiff_iff, mem_union_iff, mem_inter_iff]
      tauto
    refine mem_dualSetIdeal.mpr ⟨?_, he.symm ▸ hF.inter_mem _ hAc _ hBc⟩
    intro x hx
    exact (mem_union_iff.mp hx).elim (hA x) (hB x)
  · intro A hA B hBA
    obtain ⟨hA, hAc⟩ := mem_dualSetIdeal.mp hA
    refine mem_dualSetIdeal.mpr ⟨subset_trans hBA hA, hF.upward _ hAc _ ?_ ?_⟩
    · intro x hx
      obtain ⟨hx, hn⟩ := mem_sdiff_iff.mp hx
      exact mem_sdiff_iff.mpr ⟨hx, fun hb ↦ hn (hBA x hb)⟩
    · exact fun x hx ↦ (mem_sdiff_iff.mp hx).1

noncomputable def nonstationaryIdeal (κ : V) : V := dualSetIdeal (clubFilter κ) κ

instance nonstationaryIdeal.definable : ℒₛₑₜ-function₁[V] nonstationaryIdeal := by
  unfold nonstationaryIdeal
  definability

@[simp] theorem mem_nonstationaryIdeal {A κ : V} :
    A ∈ nonstationaryIdeal κ ↔ A ⊆ κ ∧ κ \ A ∈ clubFilter κ := mem_dualSetIdeal

theorem mem_nonstationaryIdeal_iff {A κ : V} :
    A ∈ nonstationaryIdeal κ ↔ A ⊆ κ ∧ ∃ C, IsClubInOrdinal C κ ∧ C ∩ A = ∅ := by
  rw [mem_nonstationaryIdeal]
  constructor
  · rintro ⟨hA, h⟩
    obtain ⟨_, C, hC, hCA⟩ := mem_clubFilter.mp h
    refine ⟨hA, C, hC, ?_⟩
    ext x
    simp only [not_mem_empty, iff_false]
    intro hx
    exact (mem_sdiff_iff.mp (hCA x (mem_inter_iff.mp hx).1)).2 (mem_inter_iff.mp hx).2
  · rintro ⟨hA, C, hC, hDis⟩
    refine ⟨hA, mem_clubFilter.mpr ⟨fun x hx ↦ (mem_sdiff_iff.mp hx).1, C, hC, ?_⟩⟩
    intro x hx
    refine mem_sdiff_iff.mpr ⟨hC.1.2.1 x hx, fun hxa ↦ ?_⟩
    exact not_mem_empty (hDis ▸ mem_inter_iff.mpr ⟨hx, hxa⟩)

theorem nonstationary_iff_not_stationary {A κ : V} (hκ : IsOrdinal κ) (hA : A ⊆ κ) :
    A ∈ nonstationaryIdeal κ ↔ ¬ IsStationaryInOrdinal A κ := by
  rw [mem_nonstationaryIdeal_iff]
  constructor
  · rintro ⟨_, C, hC, hd⟩ hs
    obtain ⟨x, hx⟩ := hs.2.2 C hC
    exact not_mem_empty (hd ▸ mem_inter_iff.mpr ⟨(mem_inter_iff.mp hx).2, (mem_inter_iff.mp hx).1⟩)
  · intro hn
    have he : ∃ C, IsClubInOrdinal C κ ∧ ¬ IsNonempty (A ∩ C) := by
      by_contra h
      push_neg at h
      exact hn ⟨hκ, hA, h⟩
    obtain ⟨C, hC, he⟩ := he
    refine ⟨hA, C, hC, ?_⟩
    ext x
    simp only [not_mem_empty, iff_false]
    exact fun hx ↦ he ⟨x, mem_inter_iff.mpr ⟨(mem_inter_iff.mp hx).2, (mem_inter_iff.mp hx).1⟩⟩

variable [V ⊧ₘ* 𝗭𝗙]

theorem IsCardinalCompleteFilterOn.dual_isCardinalComplete (hAC : HasChoice V)
    {F X κ : V} (hF : IsCardinalCompleteFilterOn F X κ) :
    IsCardinalCompleteIdealOn (dualSetIdeal F X) X κ := by
  refine ⟨hF.1.dual_isIdeal, fun H hH hSmall ↦ ?_⟩
  obtain ⟨g, hg, hSpec⟩ := graph_exists_mem_function_of_definableFunction H F
    (fun A ↦ X \ A) (by definability) (fun A hA ↦ (mem_dualSetIdeal.mp (hH A hA)).2)
  have hv (A : V) (hA : A ∈ H) : g ‘ A = X \ A :=
    value_eq_of_kpair_mem hg ((hSpec A hA _).mpr rfl)
  have hle := hAC.range_cardLE hg
  have hc := hF.2 (range g) (range_subset_of_mem_function hg)
    ⟨hle.trans hSmall.1, fun hb ↦ hSmall.2 (hb.trans hle)⟩
  have he : X \ ⋃ˢ H = intersectionWithin X (range g) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx, hn⟩ := mem_sdiff_iff.mp hx
      refine mem_intersectionWithin.mpr ⟨hx, fun C hC ↦ ?_⟩
      obtain ⟨A, hAC⟩ := mem_range_iff.mp hC
      have hA := (mem_of_mem_functions hg hAC).1
      have eq := (hv A hA).symm.trans (value_eq_of_kpair_mem hg hAC)
      exact eq ▸ mem_sdiff_iff.mpr ⟨hx, fun ha ↦ hn (mem_sUnion_iff.mpr ⟨A, hA, ha⟩)⟩
    · intro hx
      obtain ⟨hx, hall⟩ := mem_intersectionWithin.mp hx
      refine mem_sdiff_iff.mpr ⟨hx, fun hu ↦ ?_⟩
      obtain ⟨A, hA, hxa⟩ := mem_sUnion_iff.mp hu
      have hh := hall _ (value_mem_range hg hA)
      rw [hv A hA] at hh
      exact (mem_sdiff_iff.mp hh).2 hxa
  refine mem_dualSetIdeal.mpr ⟨?_, he.symm ▸ hc⟩
  intro x hx
  obtain ⟨A, hA, hxa⟩ := mem_sUnion_iff.mp hx
  exact (mem_dualSetIdeal.mp (hH A hA)).1 x hxa

theorem nonstationaryIdeal_isIdeal {κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) :
    IsIdealOn (nonstationaryIdeal κ) κ := (clubFilter_isFilter hκ hreg hω).dual_isIdeal

theorem nonstationaryIdeal_isCardinalComplete (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) :
    IsCardinalCompleteIdealOn (nonstationaryIdeal κ) κ κ :=
  (clubFilter_isCardinalComplete hAC hκ hreg hω).dual_isCardinalComplete hAC

end LO.FirstOrder.SetTheory
