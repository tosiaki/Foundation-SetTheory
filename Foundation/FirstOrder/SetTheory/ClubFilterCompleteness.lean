module

public import Foundation.FirstOrder.SetTheory.ClubSmallIntersection

@[expose] public section
namespace LO.FirstOrder.SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V ⊧ₘ* 𝗭]

noncomputable def clubsWithin (A κ : V) : V :=
  sep (℘ κ) (fun C ↦ IsClubInOrdinal C κ ∧ C ⊆ A) (by definability)

@[simp] theorem mem_clubsWithin {C A κ : V} : C ∈ clubsWithin A κ ↔
    IsClubInOrdinal C κ ∧ C ⊆ A := by
  simp only [clubsWithin, mem_sep_iff, mem_power_iff]
  exact ⟨And.right, fun h ↦ ⟨h.1.1.2.1, h⟩⟩

instance clubsWithin.definable : ℒₛₑₜ-function₂[V] clubsWithin := by
  have hd : ℒₛₑₜ-relation₃[V] (fun H A κ ↦ ∀ C, C ∈ H ↔
      IsClubInOrdinal C κ ∧ C ⊆ A) := by definability
  apply hd.of_iff
  intro v
  change v 0 = clubsWithin (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_clubsWithin]

variable [V ⊧ₘ* 𝗭𝗙]

/-- Choice selects a contained club for each member of the small filter family.
The intersection theorem for the selected clubs itself requires only ZF. -/
theorem clubFilter_isCardinalComplete (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) :
    IsCardinalCompleteFilterOn (clubFilter κ) κ κ := by
  refine ⟨clubFilter_isFilter hκ hreg hω, ?_⟩
  intro H hH hSmall
  obtain ⟨q, hq, hChoose⟩ := hAC.exists_power_choiceFunction (℘ κ)
  have hChosen (A : V) (hA : A ∈ H) :
      IsClubInOrdinal (q ‘ (clubsWithin A κ)) κ ∧ (q ‘ (clubsWithin A κ)) ⊆ A := by
    obtain ⟨_, C, hC, hCA⟩ := mem_clubFilter.mp (hH A hA)
    exact mem_clubsWithin.mp (hChoose _
      (fun D hD ↦ mem_power_iff.mpr (mem_clubsWithin.mp hD).1.1.2.1)
      ⟨C, mem_clubsWithin.mpr ⟨hC, hCA⟩⟩)
  obtain ⟨g, hg, hgSpec⟩ := graph_exists_mem_function_of_definableFunction H (℘ κ)
    (fun A ↦ q ‘ (clubsWithin A κ)) (by definability)
    (fun A hA ↦ mem_power_iff.mpr (hChosen A hA).1.1.2.1)
  have hgVal (A : V) (hA : A ∈ H) : g ‘ A = q ‘ (clubsWithin A κ) :=
    value_eq_of_kpair_mem hg ((hgSpec A hA _).mpr rfl)
  have hClubs : ∀ C ∈ range g, IsClubInOrdinal C κ := by
    intro C hC
    obtain ⟨A, hAC⟩ := mem_range_iff.mp hC
    have hA := (mem_of_mem_functions hg hAC).1
    have he := (value_eq_of_kpair_mem hg hAC).symm.trans (hgVal A hA)
    exact he.symm ▸ (hChosen A hA).1
  have hle : range g ≤# H := hAC.range_cardLE hg
  have hRangeSmall : range g <# κ :=
    ⟨hle.trans hSmall.1, fun hback ↦ hSmall.2 (hback.trans hle)⟩
  have hClub := club_small_intersection hκ hreg hω hClubs hRangeSmall
  refine mem_clubFilter.mpr ⟨fun x hx ↦ (mem_intersectionWithin.mp hx).1,
    intersectionWithin κ (range g), hClub, ?_⟩
  intro x hx
  obtain ⟨hxκ, hxAll⟩ := mem_intersectionWithin.mp hx
  refine mem_intersectionWithin.mpr ⟨hxκ, fun A hA ↦ ?_⟩
  have hxg := hxAll (g ‘ A) (value_mem_range hg hA)
  rw [hgVal A hA] at hxg
  exact (hChosen A hA).2 x hxg

end LO.FirstOrder.SetTheory
